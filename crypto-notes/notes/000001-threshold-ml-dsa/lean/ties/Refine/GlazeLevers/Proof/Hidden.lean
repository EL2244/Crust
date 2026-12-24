import Refine.GlazeLevers.Statement.Hidden
import Refine.GlazeLevers.Proof.Session.Meaning
import Refine.GlazeLevers.Proof.Check
import Refine.GlazeSamples.Proof.Hidden
/-! # Verdicts stay hidden, marks are exact, and messages are short -/
noncomputable section
namespace Refine.GlazeLevers.Guard
open Rust Classical
open GlazeLasting (need due)
open GlazeSamples.Guard (owed_gate marks_iff true_mem due_ok all_due range_at span_le hand_length packed_length counters_length)
open GlazeSamples.Session (go_inv)

variable [glaze_lasting_levers.Ext]
theorem hidden : Hidden := fun σ L h => by
  have p (b) : σ.passed L b = .error (if σ.load = L.load then .Unwritten else .Task) := by
    unfold Sess.passed Sess.admitted; rw [owed_gate h]; split_ifs <;> simp_all
  refine ⟨fun t => by unfold Check.accept; rw [p]; rfl, fun s => ?_⟩
  have t : σ.turn 6 = .ok () := by simp [Sess.turn, need, s]
  unfold Session.multiply; rw [p, t]; rfl
theorem early : Session.Exact := fun σ l dg y i x σ' h => by
  unfold Session.testEarly at h
  obtain ⟨_, -, h⟩ := go_inv h; obtain ⟨_, -, h⟩ := go_inv h; obtain ⟨m, hm, h⟩ := go_inv h
  obtain ⟨w, hw, h⟩ := go_inv h; obtain ⟨T, hT, h⟩ := go_inv h
  have lm : m.length = σ.partners.length := by simp [(Session.read_shape hm).1, Sess.partners]
  cases h
  refine ⟨m, w, T, hm, due_ok hw, all_due hT, ?_, fun j => ?_, by simp [Session.Balanced], rfl, by simp [Sess.erase], fun j e he => ?_⟩
  · refine decide_eq_true_iff.trans ((true_mem _).trans ?_)
    rw [List.length_map, List.length_range, lm]
    exact exists_congr fun k => and_congr_right fun hk => by rw [range_at _ hk]; exact decide_eq_true_iff
  · rw [marks_iff _ _ _ (by simp [lm]), lm]
    exact or_congr_right (exists_congr fun k => and_congr_right fun hk => and_congr_right fun _ => by rw [range_at _ hk]; exact decide_eq_true_iff)
  · have r : (σ.plan.pads * j + e) % σ.plan.pads = e := by rw [Nat.mul_add_mod]; exact Nat.mod_eq_of_lt (by unfold Plan.pads; omega)
    simp only [Sess.erase]
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_mapIdx]
    cases σ.pads[σ.plan.pads * j + e]? <;> simp [r, he]
    rfl
omit [glaze_lasting_levers.Ext] in
theorem tested : Check.Exact := fun σ L r more y h j => by
  obtain ⟨-, h⟩ := Check.after_gate h
  obtain ⟨len, h⟩ := Check.after_gate h
  have len := GlazeLasting.need_ok.1 len
  cases h
  rw [marks_iff _ _ _ (by simp [len])]
  refine or_congr_right (exists_congr fun k => and_congr_right fun hk => and_congr_right fun _ => ?_)
  simp [show k < more.length by omega]
theorem framed : Session.Framed := fun σ l V key cx listed k f => by
  refine ⟨_, rfl, ?_⟩
  have hh : σ.plan.handed ≤ 648 := by have := f.2.2.2.1; unfold Plan.handed; omega
  have hr : σ.plan.rows ≤ 99 := by unfold Plan.rows; cases σ.plan.cls <;> decide
  rw [hand_length, List.length_append, packed_length, counters_length, GlazeSamples.Session.committed, List.length_map, List.length_range]
  generalize e : GlazeSamples.Packed.span _ = s
  have : s ≤ 256 * (20 * ((σ.plan.rows + σ.plan.handed + 27) / 28)) := e ▸ span_le ..
  omega
theorem guarded : Guarded := ⟨hidden, early, tested, framed⟩

end Refine.GlazeLevers.Guard
