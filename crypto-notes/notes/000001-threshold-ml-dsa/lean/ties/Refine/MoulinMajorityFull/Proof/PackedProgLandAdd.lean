import Refine.MoulinMajorityFull.Proof.CheckBase
import Refine.MoulinMajorityFull.Proof.FieldFp
import Refine.MoulinMajorityFull.Proof.ProgramBase
import Rust.MoulinMajorityFull.Funs.PackedProgram
open moulin_majority_full moulin_majority_full.packed.program
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Aeneas.Std.WP Result Classical MoulinMajority

theorem land_add_spec (to_s : Slice field.Fp) (at' : Usize) (out : secret.Secret (alloc.vec.Vec field.Fp))
    (hok : ∀ x ∈ out.val, FpOk x) (hto : ∀ x ∈ to_s.val, FpOk x) (hb : out.val.length ≠ 0 → at'.val + out.val.length ≤ to_s.val.length) :
    Packed.receive_loop2_loop0 { start := 0#usize, «end» := alloc.vec.Vec.len out } to_s at' out ⦃ r =>
      r.val.length = out.val.length ∧ (∀ x ∈ r.val, FpOk x) ∧
      r.val.map fpOf = (List.range out.val.length).map fun i => fpOf (out.val.getD i 0#u64) + fpOf (to_s.val.getD (at'.val + i) 0#u64) ⦄ := by
  have hmax : to_s.val.length ≤ Usize.max := by scalar_tac
  unfold Packed.receive_loop2_loop0
  refine Loop.range_loop _ out.val.length (fun j (o : secret.Secret (alloc.vec.Vec field.Fp)) =>
      o.val.length = out.val.length ∧ (∀ x ∈ o.val, FpOk x) ∧
      ∀ i < out.val.length, fpOf (o.val.getD i 0#u64) =
        if i < j then fpOf (out.val.getD i 0#u64) + fpOf (to_s.val.getD (at'.val + i) 0#u64) else fpOf (out.val.getD i 0#u64))
    _ _ _ (by simp) (Nat.zero_le _) ⟨rfl, hok, fun i hi => by simp⟩ ?_ ?_
  · rintro ix it it' o hi e ⟨hl, hko, hI⟩
    dsimp only
    simp only [Packed.receive_loop2_loop0.body, e, bind_tc_ok]
    step*
    · subst v1_post; rw [f_post]; exact hko _ (List.getElem_mem _)
    · rw [f1_post]; exact hto _ (List.getElem_mem _)
    · subst v1_post v2_post
      have hset : (deref_mut_back (index_mut_back f2)).val = v2.val.set ix.val f2 := by
        simp [deref_mut_back_post, index_mut_back_post]
      refine ⟨_, rfl, ?_, ?_, fun idx hidx => ?_⟩
      · rw [hset, List.length_set, hl]
      · intro x hx
        rw [hset] at hx
        rcases List.mem_or_eq_of_mem_set hx with hx | hx
        · exact hko x hx
        · rw [hx]; exact f2_post
      · rw [hset]
        by_cases he : idx = ix.val
        · subst he
          rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hl]; exact hi), List.getElem_set_self, f2_post1, f_post, f1_post]
          have h0 := hI ix.val hi
          rw [if_neg (by omega)] at h0
          rw [if_pos (by omega), ← List.getD_eq_getElem _ 0#u64, h0, ← List.getD_eq_getElem _ 0#u64, i_post]
        · rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm he), ← List.getD_eq_getElem?_getD, hI idx hidx]
          by_cases hlt : idx < ix.val
          · rw [if_pos hlt, if_pos (by omega)]
          · rw [if_neg hlt, if_neg (by omega)]
  · rintro it o e ⟨hl, hko, hI⟩
    dsimp only
    simp only [Packed.receive_loop2_loop0.body, e, bind_tc_ok]
    refine ⟨o, rfl, hl, hko, ?_⟩
    refine List.ext_getElem (by simp [hl]) fun i h1 h2 => ?_
    simp only [List.getElem_map, List.getElem_range]
    have := hI i (by simpa [hl] using h1)
    rw [if_pos (by simpa [hl] using h1)] at this
    rw [← this, List.getD_eq_getElem _ _ (by simpa using h1)]
end Refine.MoulinMajorityFull.Packed
