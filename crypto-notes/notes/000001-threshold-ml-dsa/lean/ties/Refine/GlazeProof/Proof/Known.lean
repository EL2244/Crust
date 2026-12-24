import Refine.GlazeProof.Statement
import Refine.GlazeProof.Proof.Field
/-! # The two sets of parameters -/
noncomputable section
namespace Refine.Glaze.Argument
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_proof Classical

theorem params_eq (a b : params.Params) : params.Params.Insts.CoreCmpPartialEqParams.eq a b = ok (decide (a = b)) := by
  have step (p q : Prop) [Decidable p] (x : Result Bool) (h : x ⦃ r => r = true ↔ q ⦄) :
      (if p then x else ok false) ⦃ r => r = true ↔ p ∧ q ⦄ := by
    split_ifs with c
    · exact spec_mono h fun r e => by simp [e, c]
    · simp [c]
  have : params.Params.Insts.CoreCmpPartialEqParams.eq a b ⦃ r => r = true ↔ a = b ⦄ := by
    unfold params.Params.Insts.CoreCmpPartialEqParams.eq
    refine spec_mono (step _ _ _ (step _ _ _ (step _ _ _ (step _ _ _ (step _ _ _ (step _ _ _ (step _ _ _ (step _ _ _ (step _ _ _
      (step _ _ _ (step _ _ _ (step _ _ _ ((spec_ok _).2 decide_eq_true_iff))))))))))))) fun r e => e.trans ?_
    cases a; cases b
    simp only [params.Params.mk.injEq]
    tauto
  obtain ⟨r, e, h⟩ := spec_imp_exists this
  rw [e, Bool.eq_iff_iff.2 (h.trans decide_eq_true_iff.symm)]
theorem params_is {π x : params.Params} {L} (hx : ParamsIs x L) : ParamsIs π L ↔ π = x := ⟨fun h => by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13⟩ := h
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13⟩ := hx
  cases π; cases x
  simp only [params.Params.mk.injEq, UScalar.eq_equiv] at *
  omega, fun e => e ▸ hx⟩
theorem known_spec (π : params.Params) : params.Params.known π ⦃ b => b = true ↔ ∃ L ∈ levels, ParamsIs π L ⦄ := by
  unfold params.Params.known params.Params.level228 params.Params.level192
  simp only [bind_tc_ok, params_eq, decide_eq_true_eq, levels, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
    exists_eq_left]
  rw [params_is (L := level192) (x := ⟨192#u32, 48#usize, 24#usize, 16#usize, 6#usize, 5#usize, 16#usize, 4#usize, 13#u32, 27#usize,
      20#usize, 12#u32, 3#usize⟩) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    params_is (L := level228) (x := ⟨228#u32, 64#usize, 32#usize, 16#usize, 7#usize, 6#usize, 16#usize, 4#usize, 13#u32, 32#usize,
      22#usize, 12#u32, 3#usize⟩) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩]
  split_ifs with c
  · simp [c]
  · simp [c]
theorem refuses : Refuses := fun p h st pr => by
  obtain ⟨b, e, hb⟩ := spec_imp_exists (known_spec p)
  have : b = false := Bool.eq_false_iff.2 fun c => let ⟨L, l, i⟩ := hb.1 c; h L l i
  simp [proof.verify, e, this]

end Refine.Glaze.Argument
