import Mathlib

inductive VegaColor where
  | red | blue | green
  deriving DecidableEq

inductive VegaVertex (i : ℕ) where
  | red : Fin i → VegaVertex i
  | blue : Fin i → VegaVertex i
  | green : Fin (i - 1) → VegaVertex i
  | cycleX : VegaColor → VegaVertex i
  | cycleY : VegaColor → VegaVertex i
  | apexX | apexY
  deriving DecidableEq

def VegaForward {i : ℕ} : VegaVertex i → VegaVertex i → Prop
  | .red j, .blue k => j.val ≤ k.val
  | .blue k, .green l => k.val ≤ l.val
  | .green l, .red j => l.val < j.val
  | .red _, .cycleX c | .red _, .cycleY c => c = .red
  | .blue _, .cycleX c | .blue _, .cycleY c => c = .blue
  | .green _, .cycleX c | .green _, .cycleY c => c = .green
  | .cycleX c, .cycleY d => c ≠ d
  | .apexX, .cycleX _ | .apexY, .cycleY _ | .apexX, .apexY => True
  | _, _ => False

def VegaAllowed {i : ℕ} (deleteY deleteRedZero : Bool) : VegaVertex i → Prop
  | .apexY => deleteY = false
  | .red j => deleteRedZero = false ∨ j.val ≠ 0
  | _ => True

def VegaAdj {i : ℕ} (deleteY deleteRedZero : Bool) (u v : VegaVertex i) : Prop :=
  VegaAllowed deleteY deleteRedZero u ∧ VegaAllowed deleteY deleteRedZero v ∧
    (VegaForward u v ∨ VegaForward v u)

def VegaBlowup {n i : ℕ} (G : SimpleGraph (Fin n))
    (deleteY deleteRedZero : Bool) (f : Fin n → VegaVertex i) : Prop :=
  (∀ u, VegaAllowed deleteY deleteRedZero (f u)) ∧
  (∀ v, VegaAllowed deleteY deleteRedZero v → ∃ u, f u = v) ∧
  ∀ u v, G.Adj u v ↔ VegaAdj deleteY deleteRedZero (f u) (f v)

def OneThirdMinimumDegree {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∀ u, n < 3 * (G.neighborSet u).ncard

noncomputable def VegaClassSize {n i : ℕ} (f : Fin n → VegaVertex i) (v : VegaVertex i) : ℕ :=
  {u | f u = v}.ncard

def VegaBorderColor {i : ℕ} : VegaVertex i → Option VegaColor
  | .red _ => some .red
  | .blue _ => some .blue
  | .green _ => some .green
  | _ => none

noncomputable def VegaBorderSize {n i : ℕ} (f : Fin n → VegaVertex i) (c : VegaColor) : ℕ :=
  {u | VegaBorderColor (f u) = some c}.ncard

def wishpool_target_prop : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (i : ℕ), 2 ≤ i →
    ∀ (dY dR : Bool) (f : Fin n → VegaVertex i), VegaBlowup G dY dR f →
      OneThirdMinimumDegree G →
      ∀ c, (i - 1) * (VegaClassSize f .apexX + VegaClassSize f .apexY) ≤ VegaBorderSize f c
