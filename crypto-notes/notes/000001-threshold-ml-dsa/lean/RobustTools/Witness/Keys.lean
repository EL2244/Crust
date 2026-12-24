import RobustTools.Proof.Verdict
import RobustTools.Witness.Certificates
/-! # Witnesses for keys as wires, values that fit and the verdict

Four holders have the points 1 to 4 modulo 5, and `f = 1`. The premises of the claims can be met, and each control drops one of them. -/
noncomputable section
namespace RobustTools.Witness
open Finset Function Classical Common Polynomial Signed
open SeedEngine (Points Sets)

/-- **Hidden families exist,** with all sets that hold the corrupt holder 3, and a set of `f + 2` honest holders has room for a hidden key. -/
theorem keysMet : Hides ({3} : Finset (Fin 4)) (holding 1 {3}) ∧ Disjoint ({0, 1, 2} : Finset (Fin 4)) {3} ∧
    #({0, 1, 2} : Finset (Fin 4)) + 1 ≤ Fintype.card (Fin 4) :=
  ⟨(Proof.allHide (Fin 4) 1 {3} (by simp) (by simp)).1, by decide, by decide⟩

/-- **A set that leaves out fewer than `f` holders has the key zero,** since no set of `f` holders misses it. -/
theorem wideKeyZero {H K : Type} [Fintype H] [AddCommMonoid K] {f : ℕ} (B : Finset H) (h : Fintype.card H < #B + f) (p : Sets H f → K) :
    key B p = 0 := sum_eq_zero fun U hU => by
  have h1 := card_union_of_disjoint (mem_missing.1 hU)
  have h2 := card_le_univ (U.1 ∪ B)
  have := U.2
  omega

/-- **So such a key is not hidden:** with nobody corrupt, the key of all four holders is not uniform. -/
theorem wideKeyShows : (unif (Unit → Sets (Fin 4) 1 → ZMod 5)).map (fun hid i => key (univ : Finset (Fin 4)) (hid i)) ≠ unif (Unit → ZMod 5) := by
  intro h
  have : (fun _ => 1 : Unit → ZMod 5) ∈ (unif (Unit → ZMod 5)).support := by simp
  rw [← h, PMF.mem_support_map_iff] at this
  obtain ⟨p, -, e⟩ := this
  have := congrFun e ()
  rw [wideKeyZero _ (by simp)] at this
  exact absurd this (by decide)

/-- **A key with a corrupt member is not hidden:** the key of holders 0 and 3 takes one value on all hidden pieces. -/
theorem sharedKeyShows (known hid hid' : Sets (Fin 4) 1 → ZMod 5) :
    key ({0, 3} : Finset (Fin 4)) (fun U => if {3} ⊆ U.1 then hid U else known U) =
      key ({0, 3} : Finset (Fin 4)) fun U => if {3} ⊆ U.1 then hid' U else known U :=
  (Proof.keyKnown (Fin 4) (ZMod 5) fourPoints 1 0 {3} {0, 3} _ _ (by decide) fun U hU => by rw [if_neg hU, if_neg hU]).1

/-- **Two values do not fix the polynomial.** The line `3X + 4` meets zero at the honest holder 1 and is free at the corrupt holder 3, so
`2f` values fit it, and it is not zero. -/
theorem twoValuesFit : (∀ l ∈ ({1, 3} : Finset (Fin 4)), l ≠ 3 → (C 3 * X + C 4 : (ZMod 5)[X]).eval (fourPoints.x l) = 0) ∧
    (C 3 * X + C 4 : (ZMod 5)[X]).natDegree ≤ 1 ∧ (C 3 * X + C 4 : (ZMod 5)[X]).eval (fourPoints.x 0) ≠ 0 := by
  simp only [eval_add, eval_mul, eval_C, eval_X]
  exact ⟨by decide, by compute_degree, by decide⟩

/-- **The verdict can be reached.** The points of `2 + X` share 2 at the slot 0, holder 3 sends a false value, and the three honest values
fit. -/
theorem verdictMet : ∃ y z : Fin 4 → ZMod 5, fourPoints.Shares 0 Set.univ 1 y 2 ∧ (∀ l, l ≠ 3 → z l = y l) ∧ z 3 ≠ y 3 ∧
    ∀ l ∈ ({0, 1, 2} : Finset (Fin 4)), (C 2 + X : (ZMod 5)[X]).eval (fourPoints.x l) = z l := by
  refine ⟨fun l => 2 + fourPoints.x l, fun l => if l = 3 then 0 else 2 + fourPoints.x l,
    ⟨C 2 + X, by compute_degree, by simp, fun _ _ => by simp⟩, fun l h => if_neg h, by decide, ?_⟩
  simp only [eval_add, eval_C, eval_X]
  decide

/-- **Holders that disagree on pieces can lose degree `f`.** On some copies of the pieces, the points of holders 0, 1 and 2 lie on no line. -/
theorem splitSeedsMiss : ∃ p : Fin 4 → Sets (Fin 4) 1 → ZMod 5,
    ¬ Lies fourPoints ↑({0, 1, 2} : Finset (Fin 4)) 1 fun l => 0 + fourPoints.point 0 (p l) l := by
  let U : Sets (Fin 4) 1 := ⟨{2}, rfl⟩
  refine ⟨fun l => if l = 0 then Pi.single U 1 else 0, fun ⟨g, h1, h2⟩ => ?_⟩
  have z (l : Fin 4) (hl : l ∈ ({1, 2} : Finset (Fin 4))) : g.eval (fourPoints.x l) = (0 : (ZMod 5)[X]).eval (fourPoints.x l) := by
    have ne : l ≠ 0 := by revert l; decide
    rw [h2 l (by revert l; decide), eval_zero]
    simp only [if_neg ne, point_zero, add_zero]
  obtain rfl := SeedEngine.Interp.ext fourPoints.x {1, 2} (fourPoints.apart_on _) g 0 (h1.trans_lt (by decide)) (by simp) z
  have := h2 0 (by decide)
  simp only [eval_zero, if_true, zero_add, Points.point_eq_sum] at this
  rw [sum_eq_single U (fun V _ ne => by rw [Pi.single_eq_of_ne ne, zero_mul]) (by simp), Pi.single_eq_same, one_mul] at this
  have slot : fourPoints.Slot 0 := fun l => IsUnit.mk0 _ (by revert l; decide)
  exact (Points.isUnit_phi slot (U := U.1) (j := 0) (by decide)).ne_zero this.symm

end RobustTools.Witness
