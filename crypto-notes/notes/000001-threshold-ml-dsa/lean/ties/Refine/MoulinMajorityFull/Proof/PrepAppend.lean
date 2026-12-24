import Refine.MoulinMajorityFull.Proof.CodeLoop
import Rust.MoulinMajorityFull.Funs.Prep
import Rust.Std.DefaultsSpec
noncomputable section
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full

theorem append_spec (all data : alloc.vec.Vec (alloc.vec.Vec U8)) (h : all.val.length + data.val.length ≤ Usize.max) :
    prep.append all data ⦃ r => r.val = all.val ++ data.val ⦄ := by
  unfold prep.append prep.append_loop
  refine Turns.span_loop _ (fun k (s : alloc.vec.Vec (alloc.vec.Vec U8) × alloc.vec.Vec (alloc.vec.Vec U8)) =>
      s.1.val = all.val ++ data.val.take k ∧ s.2.val.length = data.val.length ∧
      ∀ j, k ≤ j → j < data.val.length → s.2.val[j]! = data.val[j]!) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' ⟨a, d⟩ hi hn ⟨h1, h2, h3⟩
    unfold prep.append_loop.body
    simp only [hn, bind_tc_ok]
    simp only at h1 h2 h3
    have hid : i.val < d.val.length := by rw [h2]; simpa using hi
    step as ⟨v, back, hv, hb⟩
    simp only [core.mem.take, alloc.vec.Vec.Insts.CoreDefaultDefault.default, bind_tc_ok]
    have hlen : a.val.length < Usize.max := by
      rw [h1, List.length_append, List.length_take]; have : i.val < data.val.length := by simpa using hi
      omega
    refine spec_bind (alloc.vec.Vec.push_spec a v (by scalar_tac)) fun a1 ha1 => ?_
    refine (spec_ok _).2 ⟨(a1, back _), rfl, ?_, ?_, ?_⟩
    · have hi' : i.val < data.val.length := by simpa using hi
      show a1.val = _
      rw [ha1, h1, hv, ← getElem!_pos d.val i.val hid, h3 i.val le_rfl hi', List.take_succ, List.append_assoc,
        List.getElem?_eq_getElem hi', getElem!_pos data.val i.val hi']
      rfl
    · simp [hb, h2]
    · intro j hj1 hj2
      simp only [hb]
      rw [← h3 j (by omega) hj2]
      simp only [alloc.vec.Vec.set_val_eq]
      rw [getElem!_pos _ _ (by simp; omega), getElem!_pos _ _ (by omega), List.getElem_set_ne (by omega)]
  · rintro it it' ⟨a, d⟩ e ⟨h1, h2, h3⟩
    unfold prep.append_loop.body
    simp only [e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [h1, List.take_of_length_le (by simp)]

end Refine.MoulinMajorityFull
