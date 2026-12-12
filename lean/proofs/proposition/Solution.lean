import Target

private noncomputable def VegaDegree {n i : ℕ} (dY dR : Bool) (f : Fin n → VegaVertex i)
    (v : VegaVertex i) : ℕ :=
  {u | VegaAdj dY dR v (f u)}.ncard

private inductive VegaPart where
  | border : VegaColor → VegaPart
  | cycleX : VegaColor → VegaPart
  | cycleY : VegaColor → VegaPart
  | apexX | apexY
  deriving DecidableEq

private def vegaPart {i : ℕ} : VegaVertex i → VegaPart
  | .red _ => .border .red
  | .blue _ => .border .blue
  | .green _ => .border .green
  | .cycleX c => .cycleX c
  | .cycleY c => .cycleY c
  | .apexX => .apexX
  | .apexY => .apexY

private noncomputable def partSize {n i : ℕ} (f : Fin n → VegaVertex i) (p : VegaPart) : ℕ :=
  {u | vegaPart (f u) = p}.ncard

private theorem part_count {n i : ℕ} (f : Fin n → VegaVertex i)
    (parts : List VegaPart) (distinct : parts.Nodup) :
    {u | vegaPart (f u) ∈ parts}.ncard = (parts.map (partSize f)).sum := by
  induction parts with
  | nil => simp
  | cons part rest ih =>
    obtain ⟨fresh, distinctTail⟩ := List.nodup_cons.mp distinct
    have split : {u | vegaPart (f u) ∈ part :: rest} =
        {u | vegaPart (f u) = part} ∪ {u | vegaPart (f u) ∈ rest} := by
      ext u
      simp
    have disjoint : Disjoint {u | vegaPart (f u) = part} {u | vegaPart (f u) ∈ rest} := by
      refine Set.disjoint_left.mpr ?_
      intro u hu htail
      exact fresh ((show vegaPart (f u) = part from hu) ▸ htail)
    rw [split, Set.ncard_union_eq disjoint, ih distinctTail]
    rfl

private theorem part_border {n i : ℕ} (f : Fin n → VegaVertex i) (c : VegaColor) :
    partSize f (.border c) = VegaBorderSize f c := by
  unfold partSize VegaBorderSize
  congr 1
  ext u
  simp only [Set.mem_ofPred_eq]
  cases f u <;> simp [vegaPart, VegaBorderColor]

private theorem other_colors {a b c : VegaColor}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (x : VegaColor) :
    x ≠ a ↔ x = b ∨ x = c := by
  cases a <;> cases b <;> cases c <;> cases x <;> simp_all

private theorem all_parts {n i : ℕ} (f : Fin n → VegaVertex i) {a b c : VegaColor}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    n = partSize f (.border a) + partSize f (.border b) + partSize f (.border c) +
      partSize f (.cycleX a) + partSize f (.cycleX b) + partSize f (.cycleX c) +
      partSize f (.cycleY a) + partSize f (.cycleY b) + partSize f (.cycleY c) +
      partSize f .apexX + partSize f .apexY := by
  let parts : List VegaPart := [.border a, .border b, .border c,
    .cycleX a, .cycleX b, .cycleX c, .cycleY a, .cycleY b, .cycleY c, .apexX, .apexY]
  have distinct : parts.Nodup := by
    cases a <;> cases b <;> cases c <;> first | contradiction | decide
  have complete : {u | vegaPart (f u) ∈ parts} = Set.univ := by
    apply Set.eq_univ_of_forall
    intro u
    change vegaPart (f u) ∈ parts
    have color_mem (d : VegaColor) : d = a ∨ d = b ∨ d = c := by
      by_cases hd : d = a
      · exact Or.inl hd
      · exact Or.inr ((other_colors hab hac hbc d).mp hd)
    cases f u <;> simp [parts, vegaPart, color_mem]
  have counted := part_count f parts distinct
  rw [complete, Set.ncard_univ, Nat.card_fin] at counted
  simpa [parts, Nat.add_assoc] using counted

private theorem degree_count {n i : ℕ} {dY dR : Bool} {f : Fin n → VegaVertex i}
    (v : VegaVertex i) (parts : List VegaPart) (distinct : parts.Nodup)
    (correct : ∀ u, VegaAdj dY dR v (f u) ↔ vegaPart (f u) ∈ parts) :
    VegaDegree dY dR f v = (parts.map (partSize f)).sum := by
  unfold VegaDegree
  rw [← part_count f parts distinct]
  congr 1
  exact Set.ext correct

private theorem cycleX_degree {n i : ℕ} {dY dR : Bool} {f : Fin n → VegaVertex i}
    (allowed : ∀ u, VegaAllowed dY dR (f u)) {a b c : VegaColor}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    VegaDegree dY dR f (.cycleX a) =
      partSize f (.border a) + partSize f (.cycleY b) + partSize f (.cycleY c) + partSize f .apexX := by
  have others (d : VegaColor) : ¬ a = d ↔ b = d ∨ c = d := by
    simpa only [eq_comm, ne_comm] using other_colors hab hac hbc d
  have pattern := degree_count (.cycleX a) [.border a, .cycleY b, .cycleY c, .apexX]
    (by simp [hbc]) (dY := dY) (dR := dR) (f := f) (by
      intro u
      have hu := allowed u
      cases h : f u <;> simp_all [VegaAdj, VegaAllowed, VegaForward, vegaPart, eq_comm])
  simpa [Nat.add_assoc] using pattern

private theorem cycleY_degree {n i : ℕ} {dY dR : Bool} {f : Fin n → VegaVertex i}
    (allowed : ∀ u, VegaAllowed dY dR (f u)) {a b c : VegaColor}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    VegaDegree dY dR f (.cycleY a) =
      partSize f (.border a) + partSize f (.cycleX b) + partSize f (.cycleX c) + partSize f .apexY := by
  have pattern := degree_count (.cycleY a) [.border a, .cycleX b, .cycleX c, .apexY]
    (by simp [hbc]) (dY := dY) (dR := dR) (f := f) (by
      intro u
      have hu := allowed u
      cases h : f u <;> simp_all [VegaAdj, VegaAllowed, VegaForward, vegaPart,
        other_colors hab hac hbc, Ne.symm, eq_comm])
  simpa [Nat.add_assoc] using pattern

private theorem degree_lower {n i : ℕ} {G : SimpleGraph (Fin n)}
    {dY dR : Bool} {f : Fin n → VegaVertex i} (blowup : VegaBlowup G dY dR f)
    (minDegree : OneThirdMinimumDegree G) (v : VegaVertex i) (hv : VegaAllowed dY dR v) :
    (n : ℚ) / 3 < (VegaDegree dY dR f v : ℚ) := by
  obtain ⟨u, hu⟩ := blowup.2.1 v hv
  have equal : G.neighborSet u = {j | VegaAdj dY dR v (f j)} := by
    ext j
    change G.Adj u j ↔ VegaAdj dY dR v (f j)
    simpa only [hu] using blowup.2.2 u j
  have degree : n < 3 * VegaDegree dY dR f v := by
    have h := minDegree u
    rw [equal] at h
    exact h
  have castDegree : (n : ℚ) < 3 * (VegaDegree dY dR f v : ℚ) := by exact_mod_cast degree
  linarith

private noncomputable def countOne (condition : Prop) : ℕ :=
  @ite ℕ condition (Classical.propDecidable condition) 1 0

private theorem count_eq_sum {n : ℕ} (P : Fin n → Prop) :
    {u | P u}.ncard = Finset.univ.sum (fun u => countOne (P u)) := by
  classical
  have finite : ({u | P u} : Set (Fin n)).Finite := Set.toFinite _
  rw [Set.ncard_eq_toFinset_card _ finite]
  have asFilter : finite.toFinset = Finset.univ.filter P := by
    ext u
    simp
  rw [asFilter, Finset.card_eq_sum_ones, Finset.sum_filter]
  rfl

private def nextRed {i : ℕ} (hi : 2 ≤ i) (k : Fin (i - 1)) : VegaVertex i :=
  .red ⟨k.val + 1, by omega⟩

private def nextBlue {i : ℕ} (hi : 2 ≤ i) (k : Fin (i - 1)) : VegaVertex i :=
  .blue ⟨k.val + 1, by omega⟩

private def priorBlue {i : ℕ} (hi : 2 ≤ i) (k : Fin (i - 1)) : VegaVertex i :=
  .blue ⟨k.val, by omega⟩

private theorem neighbors_triple_red {i : ℕ} (hi : 2 ≤ i) (k : Fin (i - 1))
    {dY dR : Bool} (v : VegaVertex i) (allowed : VegaAllowed dY dR v) :
    countOne (VegaAdj dY dR (nextRed hi k) v) +
      countOne (VegaAdj dY dR (nextBlue hi k) v) +
      countOne (VegaAdj dY dR (.green k) v) =
      countOne (v ≠ .apexX ∧ v ≠ .apexY) + countOne (v = nextRed hi k) := by
  have redAllowed : VegaAllowed dY dR (nextRed hi k) := by simp [nextRed, VegaAllowed]
  simp only [VegaAdj, redAllowed, show VegaAllowed dY dR (nextBlue hi k) from trivial,
    show VegaAllowed dY dR (.green k) from trivial, allowed, true_and]
  cases v <;> simp [nextRed, nextBlue, VegaForward, countOne, Fin.ext_iff]
  all_goals split_ifs <;> simp_all <;> (first | omega | rename_i color hr hb hg; cases color <;> simp_all)

private theorem neighbors_triple_green {i : ℕ} (hi : 2 ≤ i) (k : Fin (i - 1))
    {dY dR : Bool} (v : VegaVertex i) (allowed : VegaAllowed dY dR v) :
    countOne (VegaAdj dY dR (nextRed hi k) v) +
      countOne (VegaAdj dY dR (priorBlue hi k) v) +
      countOne (VegaAdj dY dR (.green k) v) =
      countOne (v ≠ .apexX ∧ v ≠ .apexY) + countOne (v = .green k) := by
  have redAllowed : VegaAllowed dY dR (nextRed hi k) := by simp [nextRed, VegaAllowed]
  simp only [VegaAdj, redAllowed, show VegaAllowed dY dR (priorBlue hi k) from trivial,
    show VegaAllowed dY dR (.green k) from trivial, allowed, true_and]
  cases v <;> simp [nextRed, priorBlue, VegaForward, countOne, Fin.ext_iff]
  all_goals split_ifs <;> simp_all <;> (first | omega | rename_i color hr hb hg; cases color <;> simp_all)

private theorem center_partition {n i : ℕ} (f : Fin n → VegaVertex i) :
    {u | f u ≠ .apexX ∧ f u ≠ .apexY}.ncard +
      VegaClassSize f .apexX + VegaClassSize f .apexY = n := by
  classical
  have pointwise (u : Fin n) :
      countOne (f u ≠ .apexX ∧ f u ≠ .apexY) + countOne (f u = .apexX) +
        countOne (f u = .apexY) = 1 := by
    cases f u <;> simp [countOne]
  have counts := Finset.sum_congr (s₁ := Finset.univ) rfl (fun u _ => pointwise u)
  simp only [Finset.sum_add_distrib, ← count_eq_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one] at counts
  exact counts

private theorem repeated_class_bound {n i : ℕ} {G : SimpleGraph (Fin n)}
    {dY dR : Bool} {f : Fin n → VegaVertex i} (blowup : VegaBlowup G dY dR f)
    (minDegree : OneThirdMinimumDegree G) (r b g repeated : VegaVertex i)
    (hr : VegaAllowed dY dR r) (hb : VegaAllowed dY dR b) (hg : VegaAllowed dY dR g)
    (pointwise : ∀ v, VegaAllowed dY dR v →
      countOne (VegaAdj dY dR r v) + countOne (VegaAdj dY dR b v) +
        countOne (VegaAdj dY dR g v) =
        countOne (v ≠ .apexX ∧ v ≠ .apexY) + countOne (v = repeated)) :
    VegaClassSize f .apexX + VegaClassSize f .apexY ≤ VegaClassSize f repeated := by
  classical
  have counts := Finset.sum_congr (s₁ := Finset.univ) rfl
    (fun u _ => pointwise (f u) (blowup.1 u))
  simp only [Finset.sum_add_distrib, ← count_eq_sum] at counts
  change VegaDegree dY dR f r + VegaDegree dY dR f b + VegaDegree dY dR f g =
    {u | f u ≠ .apexX ∧ f u ≠ .apexY}.ncard + VegaClassSize f repeated at counts
  have rdeg := degree_lower blowup minDegree r hr
  have bdeg := degree_lower blowup minDegree b hb
  have gdeg := degree_lower blowup minDegree g hg
  have degreeSum : n < VegaDegree dY dR f r + VegaDegree dY dR f b + VegaDegree dY dR f g := by
    exact_mod_cast (show (n : ℚ) < (VegaDegree dY dR f r : ℚ) +
      (VegaDegree dY dR f b : ℚ) + (VegaDegree dY dR f g : ℚ) from by linarith)
  have total := center_partition f
  omega

private theorem border_contains_fibers {n i m : ℕ} (f : Fin n → VegaVertex i)
    (color : VegaColor) (label : Fin m → VegaVertex i) (injectiveLabel : Function.Injective label)
    (isBorder : ∀ k, VegaBorderColor (label k) = some color) :
    (Finset.univ.sum fun k => VegaClassSize f (label k)) ≤ VegaBorderSize f color := by
  classical
  let part (k : Fin m) : Finset (Fin n) := Finset.univ.filter fun u => f u = label k
  let border : Finset (Fin n) := Finset.univ.filter fun u => VegaBorderColor (f u) = some color
  have disjoint : (↑(Finset.univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint part := by
    intro j _ k _ different
    refine Finset.disjoint_left.mpr ?_
    intro u hj hk
    have hj' := (Finset.mem_filter.mp hj).2
    have hk' := (Finset.mem_filter.mp hk).2
    exact different (injectiveLabel (hj'.symm.trans hk'))
  have contained : (Finset.univ.biUnion part) ⊆ border := by
    intro u hu
    obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp hu
    have same := (Finset.mem_filter.mp hk).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, same ▸ isBorder k⟩
  have countPart (k : Fin m) : VegaClassSize f (label k) = (part k).card := by
    unfold VegaClassSize
    rw [Set.ncard_eq_toFinset_card]
    congr 1
    ext u
    simp [part]
  have countBorder : VegaBorderSize f color = border.card := by
    unfold VegaBorderSize
    rw [Set.ncard_eq_toFinset_card]
    congr 1
    ext u
    simp [border]
  calc
    _ = Finset.univ.sum (fun k => (part k).card) :=
      Finset.sum_congr rfl (fun k _ => countPart k)
    _ = (Finset.univ.biUnion part).card := (Finset.card_biUnion disjoint).symm
    _ ≤ border.card := Finset.card_le_card contained
    _ = _ := countBorder.symm

private theorem last_blue_degree {n i : ℕ} {dY dR : Bool} {f : Fin n → VegaVertex i}
    (allowed : ∀ u, VegaAllowed dY dR (f u)) (hi : 2 ≤ i) :
    VegaDegree dY dR f (.blue ⟨i - 1, by omega⟩) =
      partSize f (.border .red) + partSize f (.cycleX .blue) + partSize f (.cycleY .blue) := by
  have pattern := degree_count (.blue ⟨i - 1, by omega⟩)
    [.border .red, .cycleX .blue, .cycleY .blue] (by decide)
    (dY := dY) (dR := dR) (f := f) (by
      intro u
      have hu := allowed u
      cases h : f u <;> simp_all [VegaAdj, VegaAllowed, VegaForward, vegaPart] <;> omega)
  simpa [Nat.add_assoc] using pattern

theorem wishpool_solution : wishpool_target_prop := by
  intro n G i hi dY dR f blowup minDegree c
  let C := VegaClassSize f .apexX + VegaClassSize f .apexY
  have redFiber (k : Fin (i - 1)) : C ≤ VegaClassSize f (nextRed hi k) :=
    repeated_class_bound blowup minDegree (nextRed hi k) (nextBlue hi k) (.green k)
      (nextRed hi k) (by simp [nextRed, VegaAllowed]) trivial trivial (neighbors_triple_red hi k)
  have greenFiber (k : Fin (i - 1)) : C ≤ VegaClassSize f (.green k) :=
    repeated_class_bound blowup minDegree (nextRed hi k) (priorBlue hi k) (.green k)
      (.green k) (by simp [nextRed, VegaAllowed]) trivial trivial (neighbors_triple_green hi k)
  have redSum := Finset.sum_le_sum (s := Finset.univ) (fun k _ => redFiber k)
  have greenSum := Finset.sum_le_sum (s := Finset.univ) (fun k _ => greenFiber k)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at redSum greenSum
  have redBound : (i - 1) * C ≤ VegaBorderSize f .red := by
    apply redSum.trans (border_contains_fibers f .red (nextRed hi) ?_ (fun _ => rfl))
    intro a b equal
    have values := VegaVertex.red.inj equal
    apply Fin.ext
    have projected := congrArg Fin.val values
    change a.val + 1 = b.val + 1 at projected
    omega
  have greenBound : (i - 1) * C ≤ VegaBorderSize f .green :=
    greenSum.trans (border_contains_fibers f .green VegaVertex.green (fun _ _ equal => VegaVertex.green.inj equal) (fun _ => rfl))
  have hbr : VegaColor.blue ≠ .red := by decide
  have hbg : VegaColor.blue ≠ .green := by decide
  have hrg : VegaColor.red ≠ .green := by decide
  have dx := congrArg (fun z : ℕ => (z : ℚ)) (cycleX_degree blowup.1 hbr hbg hrg)
  have dy := congrArg (fun z : ℕ => (z : ℚ)) (cycleY_degree blowup.1 hbr hbg hrg)
  have db := congrArg (fun z : ℕ => (z : ℚ)) (last_blue_degree blowup.1 hi)
  have total := congrArg (fun z : ℕ => (z : ℚ)) (all_parts f hbr hbg hrg)
  push_cast at dx dy db total
  have px := degree_lower blowup minDegree (.cycleX .blue) trivial
  have py := degree_lower blowup minDegree (.cycleY .blue) trivial
  have pb := degree_lower blowup minDegree (.blue ⟨i - 1, by omega⟩) trivial
  have blueDominates : VegaBorderSize f .green ≤ VegaBorderSize f .blue := by
    have rationalBound : (partSize f (.border .green) : ℚ) ≤ partSize f (.border .blue) := by
      linarith only [dx, dy, db, total, px, py, pb]
    rw [← part_border f .green, ← part_border f .blue]
    exact_mod_cast rationalBound
  cases c with
  | red => exact redBound
  | blue => exact greenBound.trans blueDominates
  | green => exact greenBound
