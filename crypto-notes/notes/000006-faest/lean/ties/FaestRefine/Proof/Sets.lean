import FaestRefine.Proof.Tables
/-! Each of the four parameter sets is an `Env`. -/
namespace FaestRefine
open Aeneas Aeneas.Std Aeneas.Std.WP Result Faest Faest.Ctx TfCore faest tf_core tf_core.bits

attribute [local simp] params.FAEST_128S params.FAEST_128F params.EM_128S params.EM_128F in
theorem exists_env {s p} (h : Set s p) (b : Bool) : ∃ E : Env, E.p = p ∧ E.C = Faest.faest s s.regenTables b := by
  cases h
  · obtain ⟨t, e, h⟩ := spec_imp_exists (small_spec (p := params.FAEST_128S) (by simp))
    exact ⟨⟨false, 960, 11, 7, 102, ParamSet.f128s.regenTables, b, _, t, by simp, by simp, by simp, by simp, by simp, by simp,
      rfl, by simp, by simp, e, h.moduli, h.w_crt, h.w_tree, h.w_gate, h.g, h.w_mask, h.f, by decide⟩, rfl, rfl⟩
  · obtain ⟨t, e, h⟩ := spec_imp_exists (fast_spec (p := params.FAEST_128F) (by simp))
    exact ⟨⟨false, 960, 17, 8, 108, ParamSet.f128f.regenTables, b, _, t, by simp, by simp, by simp, by simp, by simp, by simp,
      rfl, by simp, by simp, e, h.moduli, h.w_crt, h.w_tree, h.w_gate, h.g, h.w_mask, h.f, by decide⟩, rfl, rfl⟩
  · obtain ⟨t, e, h⟩ := spec_imp_exists (small_spec (p := params.EM_128S) (by simp))
    exact ⟨⟨true, 640, 11, 7, 103, ParamSet.em128s.regenTables, b, _, t, by simp, by simp, by simp, by simp, by simp, by simp,
      rfl, by simp, by simp, e, h.moduli, h.w_crt, h.w_tree, h.w_gate, h.g, h.w_mask, h.f, by decide⟩, rfl, rfl⟩
  · obtain ⟨t, e, h⟩ := spec_imp_exists (fast_spec (p := params.EM_128F) (by simp))
    exact ⟨⟨true, 640, 17, 8, 105, ParamSet.em128f.regenTables, b, _, t, by simp, by simp, by simp, by simp, by simp, by simp,
      rfl, by simp, by simp, e, h.moduli, h.w_crt, h.w_tree, h.w_gate, h.g, h.w_mask, h.f, by decide⟩, rfl, rfl⟩

end FaestRefine
