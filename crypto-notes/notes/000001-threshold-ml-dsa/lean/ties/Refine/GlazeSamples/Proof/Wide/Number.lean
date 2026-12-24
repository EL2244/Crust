import Refine.GlazeSamples.Statement.Wide
import Refine.GlazeLasting.Proof.Arith.Draws
import Refine.MoulinUnaided.Proof.Ring.Int192
/-! # The number in 22 bytes -/
noncomputable section
namespace Refine.GlazeSamples.Wide.Own
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting_samples Classical
open Common (Bytes)
open MoulinUnaided.Ring (big three lt64 big_three less_spec Mask)
open GlazeLasting.Arith.Own (number_append number_drop number_take le_add le_congr u128_to_le draws_cons firstKept_skip firstKept_from)
open moulin_mpc.ring.int192 (I192)

theorem Q2_lt : Q2 < 2 ^ 176 := by norm_num [Q2, GlazeLasting.Q, Moulin.P]
theorem bytes_val : wide.BYTES.val = 22 := by simp [wide.BYTES]
theorem number_spec (b : Slice U8) (h : 22 ≤ b.length) : wide.number b ⦃ r => big r = number ((bytes b.val).take 22) ⦄ := by
  have hB := bytes_val
  unfold wide.number
  step as ⟨a1, back, e1, e2⟩
  step as ⟨s, sb, f1, f2⟩
  step as ⟨s1, g1, g2⟩
  step as ⟨s2, h2⟩
  step as ⟨a3, back1, e3, e4⟩
  step as ⟨s3, sb1, f3, f4⟩
  step as ⟨s4, g3, g4⟩
  step as ⟨s5, h5⟩
  step as ⟨a5, back2, e5, e6⟩
  step as ⟨s6, back3, k1, k2, k3⟩
  step as ⟨s7, g5, g6⟩
  step as ⟨s8, h8⟩
  step as ⟨a7, p7⟩
  step as ⟨i, hi⟩
  step as ⟨a8, p8⟩
  step as ⟨i1, hi1⟩
  step as ⟨a9, p9⟩
  step as ⟨i2, hi2⟩
  have l : 22 ≤ b.val.length := h
  have v1 : s1.val = b.val.take 8 := by simp [g1, List.slice]
  have v4 : s4.val = (b.val.drop 8).take 8 := by simp [g3, List.slice]
  have v7 : s7.val = (b.val.drop 16).take 6 := by simp [g5, hB, List.slice]
  subst h2 h5 h8 f2 f4 e2 e4 e6
  have z5 : a5.val = List.replicate 8 0#u8 := by rw [e5]; simp [Array.set, Array.repeat]
  have q7 : a7.val = b.val.take 8 := by rw [p7]; simp [Array.set, Array.repeat, Array.from_slice, v1, show min 8 b.val.length = 8 by omega]
  have q8 : a8.val = (b.val.drop 8).take 8 := by rw [p8]; simp [Array.set, Array.repeat, Array.from_slice, v4, show min 8 (b.val.length - 8) = 8 by omega]
  have q9 : a9.val = (b.val.drop 16).take 6 ++ List.replicate 2 0#u8 := by
    rw [p9]; simp [Array.set, Array.repeat, k3, z5, v7, List.setSlice!, show min 6 (b.val.length - 16) = 6 by omega]
  have w (x : U64) (a : Std.Array U8 8#usize) (e : x.bv = BitVec.cast (by simp) (BitVec.fromLEBytes (List.map U8.bv a.val))) : x.val = number (bytes a.val) := by
    rw [← fromLE_toNat]; show x.bv.toNat = _; rw [e, BitVec.toNat_cast]
  have j0 := w _ _ hi; have j1 := w _ _ hi1; have j2 := w _ _ hi2
  rw [q7, bytes_take, number_take] at j0
  rw [q8, bytes_take, bytes_drop, number_take, number_drop] at j1
  rw [q9, bytes_append, show bytes (List.replicate 2 0#u8) = List.replicate 2 0 from rfl, number_zeros, bytes_take, bytes_drop, number_take, number_drop] at j2
  rw [big_three, number_take]
  generalize number (bytes b.val) = n at *
  clear * - j0 j1 j2
  split <;> omega
theorem number_lt22 (b : Bytes) : number (b.take 22) < 2 ^ 176 := by
  rw [number_take]; exact (Nat.mod_lt _ (by positivity)).trans_eq (by norm_num)

end Refine.GlazeSamples.Wide.Own
