import Seed.Proof.DealingVec.Squares
/-! # A witness and a control for the claims on extracted sharings -/
noncomputable section
namespace Seed.Dealing
open Classical Finset Polynomial
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {f : ℕ} {D W : Finset F}
set_option linter.unusedSectionVars false

theorem share_pos {α : Type} [Fintype α] {P : α → Prop} {a : α} (h : P a) : 0 < share P :=
  have : Nonempty α := ⟨a⟩
  div_pos (Nat.cast_pos.2 (card_pos.2 ⟨a, mem_filter.2 ⟨mem_univ _, h⟩⟩)) (Nat.cast_pos.2 Fintype.card_pos)

theorem share_zero {α : Type} [Fintype α] {P : α → Prop} (h : ∀ a, ¬ P a) : share P = 0 := by
  rw [share, filter_eq_empty_iff.2 fun a _ => h a]; simp

/-- For at most f members, none at 0, a gain that vanishes on them takes any value at 0. -/
theorem gain_exists (hW : #W ≤ f) (h0 : (0 : F) ∉ W) (c : F) :
    ∃ u : F[X], u.natDegree ≤ f ∧ (∀ w ∈ W, u.eval w = 0) ∧ u.eval 0 = c :=
  ⟨C c * lam W, (natDegree_C_mul_le _ _).trans ((lam_natDegree W).trans hW),
    fun w hw => by simp [lam_eval_mem h0 hw], by simp [lam_eval_zero]⟩

/-- With more than f members in W and no corrupt dealer, the points alone tell the sign of an extracted value. -/
theorem squares_need_f (hW : f < #W) (Ac : Rushing F D) (i : Fin (#D - f)) {x : F} (hx : x ≠ -x) :
    ∃ E : (D → F → F × F) → Prop,
      0 < share (fun z : SqDraws F f D => E (seen W z) ∧ (outA ∅ W Ac z i).eval 0 = x) ∧
      share (fun z : SqDraws F f D => E (seen W z) ∧ (outA ∅ W Ac z i).eval 0 = -x) = 0 := by
  refine ⟨fun t => ∃ z : SqDraws F f D, seen W z = t ∧ (outA ∅ W Ac z i).eval 0 = x, ?_, ?_⟩
  · have hm : #D - f ≤ #(D \ ∅) := by simp
    let u : Fin (#D - f) → F[X] := fun _ => C (x - (outA ∅ ∅ Ac (0 : SqDraws F f D) i).eval 0)
    have h := (move_all hm (W := ∅) (uA := u) (uZ := 0) (fun l => ⟨by simp [u], by simp⟩) (fun l => by simp) Ac Ac 0).2.1
    have e : ∀ z : SqDraws F f D, outA ∅ W Ac z i = outA ∅ ∅ Ac z i := fun z => by simp [outA]
    have hz : (outA ∅ W Ac (move hm u 0 0) i).eval 0 = x := by rw [e, h]; simp [u]
    exact share_pos (a := move hm u 0 0) ⟨⟨_, rfl, hz⟩, hz⟩
  · refine share_zero fun z ⟨⟨z', hs, h1⟩, h2⟩ => hx ?_
    have hp : ∀ j, poly (z' j).1.1 (z' j).1.2 = poly (z j).1.1 (z j).1.2 := fun j => by
      refine eq_of_degrees_lt_of_eval_finset_eq W ?_ ?_ fun w hw => ?_
      · exact (degree_le_of_natDegree_le (poly_natDegree _ _)).trans_lt (by exact_mod_cast hW)
      · exact (degree_le_of_natDegree_le (poly_natDegree _ _)).trans_lt (by exact_mod_cast hW)
      · simpa [seen, hw] using congrArg Prod.fst (congrFun (congrFun hs j) w)
    exact h1.symm.trans ((show (outA ∅ W Ac z' i).eval 0 = (outA ∅ W Ac z i).eval 0 by simp [outA, hp]).trans h2)
end Seed.Dealing
