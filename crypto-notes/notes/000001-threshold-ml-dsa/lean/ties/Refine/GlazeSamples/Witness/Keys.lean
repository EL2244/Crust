import Refine.GlazeSamples.Proof.Setup.Keys
import Refine.GlazeSamples.Witness.Tie
/-! # The premises of step 6 can be met -/
noncomputable section
namespace Refine.GlazeSamples.Keys
open Aeneas Aeneas.Std Aeneas.Std.WP Rust glaze_lasting_samples
open GlazeLasting (AreZ DrawsIs)
open _root_.Refine.GlazeSamples.Tie (filled filled_val holds_filled rel_filled)

/-- On the laws of step 6, some shape, key of draws and list of 8,207 values meet the premises. For each sid and prover whose vectors have a value, the code then gives
an own secret that reads as the text's, with 151,830 listed bytes, and its call toward verifier 1 ends on some strings of 220 transfers. -/
theorem met [Ext] [GlazeLasting.Arith.Laws] {K} [L : Laws K] : ∃ s a d key x v, ShapeIs s a ∧ DrawsIs d key ∧ AreZ (alloc.vec.Vec.val x) v ∧ v.length = 8207 ∧
    ∀ sid (j : Usize), ∀ y ∈ K.own (bytes sid.val) j.val key v, ∃ o listed, setup.keys.Own.new s sid j d x = .ok (o, listed) ∧ OwnIs o y.1 ∧ listed.val.length = 151830 ∧
      ∃ (strings : Slice U8) (r : _), strings.length = 64 * 220 ∧ o.commit s sid d (Array.make 2#usize [j, 1#usize]) strings (alloc.vec.Vec.new U8) = .ok r := by
  obtain ⟨n, hn⟩ : ∃ n, n = 8207 := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ n, n = 64 * 220 := ⟨_, rfl⟩
  have hs : ShapeIs ⟨params.Form.SAMPLES, 2#usize, 4#usize⟩ ⟨[], 2, 4⟩ := ⟨rfl, rfl, rfl, by simp [GlazeLasting.Setup.Ask.Fits]⟩
  have hd : DrawsIs (filled 64 (by norm_num) 3#u8) (Glaze.text (filled 64 (by norm_num) 3#u8)) := ⟨rfl, by rw [Glaze.text, bytes_length, filled_val, List.length_replicate]⟩
  have hx : AreZ (filled n (by omega) glaze_lasting.zq.Zq.ONE).val (.replicate n 1) := rel_filled _ _ GlazeLasting.isZ_one
  refine ⟨_, _, _, _, _, _, hs, hd, hx, List.length_replicate.trans hn, fun sid j y hy => ?_⟩
  have run := L.own sid j _ hs hd hx (List.length_replicate.trans hn)
  rw [show K.own _ _ _ _ = some y from hy] at run
  obtain ⟨⟨o, listed⟩, e, h1, h2, h3⟩ := spec_imp_exists run
  have ls : (filled m (by omega) 5#u8).deref.length = 64 * 220 := by rw [Slice.length, deref_val, filled_val, List.length_replicate, hm]
  obtain ⟨r, e', -⟩ := spec_imp_exists (L.commit sid (Array.make 2#usize [j, 1#usize]) _ (alloc.vec.Vec.new U8) hs h1 hd (by simp [Array.make]) ls (by simp))
  exact ⟨o, listed, e, h1, by rw [← h3, ← h2, Glaze.text, bytes_length], _, r, ls, e'⟩
/-- Some value holds keys with the numbers -32 of the missing leaves, the digits -1,024 and long entries at the lower end of their range. -/
theorem held [GlazeLasting.Arith.Laws] : ∃ h x, HeldIs h x ∧ x.missing 0 = -32 ∧ x.digits 0 = -1024 ∧ x.keys.long 0 = -2 ^ 23 := by
  obtain ⟨a, ha⟩ : ∃ n, n = 40 * 9984 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ n, n = 199680 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ n, n = 20 * 8207 := ⟨_, rfl⟩
  refine ⟨⟨filled 40 (by omega) (-32)#i32, filled 20 (by omega) (-1024)#i32, filled a (by omega) 1#i32, filled 160 (by omega) moulin_mpc.ring.int192.I192.ZERO,
      filled b (by omega) (-8388608)#i32, ⟨8207#usize, filled c (by omega) glaze_lasting.zq.Zq.ONE⟩⟩,
    ⟨fun _ => -32, fun _ => -1024, fun _ => 1, fun _ => 0, fun _ => -2 ^ 23, fun _ => 1⟩,
    ⟨⟨⟨⟨by rw [← ha]; exact holds_filled a (by omega) (by simp), fun _ _ => by norm_num⟩,
      ⟨holds_filled 160 (by omega) MoulinUnaided.Ring.big_zero, fun _ _ => ⟨le_rfl, Own.q2_pos.1⟩⟩, by rw [filled_val, List.length_replicate, hb],
      by simp, by rw [← hc]; exact holds_filled c (by omega) GlazeLasting.isZ_one⟩, by rw [← hb]; exact holds_filled b (by omega) (by simp), fun _ _ => by norm_num⟩,
    ⟨holds_filled 40 (by omega) (by simp), fun _ _ => by norm_num⟩, holds_filled 20 (by omega) (by simp), fun _ _ => by norm_num⟩, rfl, rfl, rfl⟩

end Refine.GlazeSamples.Keys
