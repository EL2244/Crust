import Refine.GlazeSamples.Statement.Proved
import Refine.GlazeSamples.Witness.Values
import Refine.GlazeSamples.Proof.Extension
import Refine.MoulinUnaided.Proof.Ring.Int192
/-! # Some value is read as a proof, and a trial can be kept or dropped -/
noncomputable section
namespace Refine.GlazeSamples.Prover.Chosen
open Aeneas Aeneas.Std Aeneas.Std.WP Rust glaze_lasting_samples Score
def many {T : Type} (x : T) (n : ℕ) (h : n ≤ 2 ^ 20) : alloc.vec.Vec T := .from (.replicate n x) (by rw [List.length_replicate]; have := usize_big; omega)
theorem many_val {T : Type} (x : T) (n h) : (many x n h).val = .replicate n x := alloc.vec.Vec.from_val ..
def sl {T : Type} (x : T) (n : ℕ) (h : n ≤ 2 ^ 20) : Slice T := .from (.replicate n x) (by rw [List.length_replicate]; have := usize_big; omega)
theorem sl_val {T : Type} (x : T) (n h) : (sl x n h).val = .replicate n x := Slice.from_val ..
theorem zeros64 : GlazeJoined.Padded (Array.repeat 64#usize 0#u8) (.replicate 48 0) := by unfold GlazeJoined.Padded; decide +kernel
set_option maxRecDepth 8000 in
/-- **Some value of the code reads as a proof that was read.** It is chosen, and no claim says that read gives it. -/
theorem met [Ext] [Q : Quintic.Laws] [V : Values] [W : Weigh] : ∃ r x, ReadIs r x := by
  obtain ⟨⟨s, ok, fm, sh, -⟩, -⟩ := Score.Formed.met
  obtain ⟨c, -, hc, h1, h2⟩ := (spec_imp_exists (V.count s.numbers fm.2.2.2.1))
  set n := count s.numbers.slack.val with hn
  have z : IsE field.K.ZERO 0 := by unfold IsE; rw [Kq.coords_zero]; exact Q.zero
  obtain ⟨w, -, hw⟩ := spec_imp_exists (W.new s (many field.K.ZERO (n - 385) (by omega)) (sl 0#i16 (59 * 391) (by norm_num)) (sl 0#i64 59 (by norm_num)) (.replicate (n - 385) 0) ok fm
    (by rw [many_val]; exact List.forall₂_of_length_eq_of_get (by simp) fun i _ _ => by simpa only [List.get_eq_getElem, List.getElem_replicate] using z)
    List.length_replicate (by show (sl _ _ _).val.length = _; rw [sl_val, List.length_replicate])
    (fun a m => by rw [sl_val] at m; rw [List.eq_of_mem_replicate m]; simp) (by show (sl _ _ _).val.length = _; rw [sl_val, List.length_replicate]))
  obtain ⟨G, zz, chi, hw⟩ : ∃ G zz chi, Weighs w (input s) G zz chi := ⟨_, _, _, hw⟩
  let z64 := Array.repeat 64#usize 0#u8
  have l48 : (List.replicate 48 (0 : Fin 256)).length = 48 := List.length_replicate
  refine ⟨⟨z64, z64, s, ⟨z64, z64, 0#usize, 0#usize, 39#usize⟩, z64, w, many moulin_mpc.ring.int192.I192.ZERO (n + 20) (by omega), many 0#u8 (20 * ((n + 47) / 28)) (by omega), many 0#u64 20 (by norm_num), many 0#u8 322 (by norm_num)⟩,
    ⟨input s, _, .replicate 48 0, _, _, _, G, zz, .replicate (n + 20) 0, chi, .replicate (20 * ((n + 47) / 28)) 0, .replicate 20 0⟩,
    ⟨rfl, ok, fm, sh⟩, ⟨rfl, rfl⟩, ⟨⟨zeros64, l48⟩, rfl, rfl, rfl⟩, ?_, hw, ⟨?_, List.length_replicate, fun y m => ?_⟩, ⟨?_, List.length_replicate⟩, ⟨?_, List.length_replicate⟩⟩
  · simp only [Glaze.text, bytes_length, many_val, List.length_replicate]; norm_num
  · simp only [Bigs, many_val, List.map_replicate, MoulinUnaided.Ring.big_zero]
  · rw [List.eq_of_mem_replicate m]; norm_num
  · simp only [nats]; rw [show _ = List.replicate _ _ from many_val ..]; simp only [List.map_replicate]; rfl
  · simp only [MoulinUnaided.Wire.Holding, nats, many_val, List.map_replicate]; rfl
/-- **A trial is kept on a stream of zeros and dropped on a stream of 255.** Both streams are chosen. -/
theorem kept : Keeps (.replicate 59 1000000) (.replicate 59 200000) (fun _ => 0) 0 ∧ ¬ Keeps (.replicate 59 1000000) (.replicate 59 200000) (fun _ => 255) 0 := by
  unfold Keeps; decide +kernel

end Refine.GlazeSamples.Prover.Chosen

