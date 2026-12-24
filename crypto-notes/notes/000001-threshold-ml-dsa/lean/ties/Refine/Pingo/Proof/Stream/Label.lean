import Refine.Pingo.Proof.Stream.Bytes
import Refine.Mldsa.Proof.Wipe
/-! # A label, and an input on it -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Fips204.Keccak (State keccakP readByte xorByte xorBlock spongeP)
open Mldsa.Sponge (xorAt taken taken_run taken_run_end taken_nil xorAt_snoc)
open Mldsa (cshakeHead st)
namespace Four

theorem back_val {T : Type} {N : Usize} (a : Std.Array T N) (s : Slice T) (h : s.val.length = N.val) : (a.from_slice s).val = s.val := by
  simp only [Array.from_slice]
  rw [dif_pos h]
  simp
theorem setSlice_fit {α : Type} (s t : List α) (i : ℕ) (h : i + t.length ≤ s.length) :
    s.setSlice! i t = s.take i ++ t ++ s.drop (i + t.length) := by
  simp only [List.setSlice!]
  rw [min_eq_left (by omega), List.take_length]
theorem word_spec (b : Slice U8) (i : Usize) (h : 8 * i.val + 8 ≤ b.length) :
    stream.word b i ⦃ r => r.val = number (((bytes b.val).drop (8 * i.val)).take 8) ⦄ := by
  unfold stream.word
  have := b.property
  step as ⟨s, back, hs, hb⟩
  step as ⟨i1, h1⟩
  step as ⟨i2, h2⟩
  step as ⟨i3, h3⟩
  step as ⟨s1, e1, e2⟩
  step as ⟨s2, e3⟩
  rw [u64_from_le, hb, back_val _ _ (by rw [e3]; simp at e2 ⊢; omega), e3, e1, ← bytes_drop, ← bytes_take, h1]
  congr 2
  simp [List.slice]; omega

/-- The label's block is absorbed. -/
def Labels (a : stream.Label) (l : String) : Prop := st a = taken 136 24 (cshakeHead [] (label l))

theorem new_loop (block : Std.Array U8 136#usize) (n : Usize) (hn : n.val = 136) :
    stream.Label.new_loop ⟨0#usize, n⟩ block (Array.repeat 25#usize 0#u64) ⦃ r => st r = xorAt (Vector.replicate 25 0) 0 (bytes block.val) ⦄ := by
  unfold stream.Label.new_loop
  refine index_loop _ (fun k s => st s = xorAt (Vector.replicate 25 0) 0 ((bytes block.val).take k)) _ _ _ _ (by simp)
    Mldsa.Sponge.st_zero ?_ ?_
  · intro i it it' s hi e h
    simp only [stream.Label.new_loop.body, e, bind_tc_ok]
    have hi' : i.val < 136 := by omega
    step*
    refine ⟨_, rfl, ?_⟩
    have hl : (bytes block.val).length = 136 := by simp
    rw [List.take_succ_eq_append_getElem (by omega), xorAt_snoc, ← h, a_post, Mldsa.Sponge.st_set, xorByte, List.length_take,
      Nat.zero_add, min_eq_left (by omega), i6_post]
    congr 1
    have h7 : i7.bv = Fips204.Keccak.lane (st s) (i.val / 8) := i6_post ▸ Mldsa.Sponge.lane_of i7_post
    have h5 : i5.bv = BitVec.ofNat 64 ((bytes block.val)[i.val]'(by omega)).val <<< (8 * (i.val % 8)) := by
      refine i5_post1.trans ?_
      rw [i2_post, i1_post, i4_post, i3_post]
      congr 1
      apply BitVec.eq_of_toNat_eq
      simp [bytes]
    refine i8_post1.trans (Eq.trans (congrArg₂ (· ||| ·) h7 h5) ?_)
    refine BitVec.eq_of_getLsbD_eq fun j hj => ?_
    rw [BitVec.getLsbD_or, BitVec.getLsbD_xor]
    by_cases f : j < 8 * (i.val % 8)
    · simp [f]
    · rw [h, xor_at _ _ _ _ (by omega) j hj, byteAt, if_pos (Nat.zero_le _), List.getD_eq_default _ _ (by simp; omega)]
      simp [Fips204.Keccak.lane, show i.val / 8 < 25 by omega]
  · intro it it' s e h
    simp only [stream.Label.new_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨s, rfl, by rwa [List.take_of_length_le (by simp; omega)] at h⟩

theorem new_spec {t l} (h : Named t l) : stream.Label.new t ⦃ a => Labels a l ⦄ := by
  obtain ⟨h1, h2, h3⟩ := h
  unfold stream.Label.new
  generalize hs : (show Slice U8 from t) = s at h1
  have hl : s.val.length = (label l).length := by rw [← h1, bytes_length]
  have h0 : 0 < s.val.length := hl ▸ List.length_pos_iff.2 h2
  have w : stream.WORDS.val = 17 := by simp [stream.WORDS]
  refine head (x := s) rfl ?_
  step as ⟨b, hb⟩
  step
  step
  step as ⟨s1, back, e1, e2, e3⟩
  step as ⟨i2, hi2⟩
  step as ⟨i3, hi3⟩
  step as ⟨s2, hs2⟩
  step as ⟨s3, hs3⟩
  step as ⟨i5, hi5⟩
  step as ⟨s4, back1, f1, f2, f3⟩
  step as ⟨s5, hs5⟩
  step as ⟨i6, hi6⟩
  step with new_loop _ i6 (by omega) as ⟨r, hr⟩
  step as ⟨r2, hr2⟩
  have v3 : byte i3 = Fin.ofNat 256 (8 * (label l).length) := by
    apply Fin.ext
    rw [byte_val, hi3, hi2, UScalar.cast_val_eq, Slice.len_val, Slice.length, hl]
    simp; omega
  have b1 : (back s3).val = [1#u8, 136#u8, 1#u8, 0#u8, 1#u8, i3] ++ List.replicate 130 0#u8 := by
    rw [e3, hs3, hs2, setSlice_fit _ _ _ (by simp)]; simp [Array.repeat_val]
  have b2 : bytes (back1 s5).val = cshakeHead [] (label l) := by
    rw [f3, hs5, b1, setSlice_fit _ _ _ (by simp; omega), head_eq _ h2 h3, bytes_append, bytes_append, h1, ← v3,
      List.take_left' (by simp), List.drop_append, List.drop_of_length_le (by simp), List.drop_replicate, hl]
    simp [bytes]; exact ⟨rfl, rfl, rfl, rfl, rfl, .inr rfl⟩
  have := taken_run_end (r := 136) (by norm_num) 24 [] _ (by simpa using head_length _ h2 h3)
  rw [Labels, hr2, hr, b2, ← List.nil_append (cshakeHead _ _), this, taken_nil]; rfl

theorem on_loop (tail : Std.Array U8 96#usize) (a : Std.Array U64 25#usize) (n : Usize) (hn : n.val = 12) :
    stream.Label.on_loop ⟨0#usize, n⟩ tail a ⦃ r => st r = xorAt (st a) 40 (bytes tail.val) ⦄ := by
  unfold stream.Label.on_loop
  refine index_loop _ (fun k s => st s = xorAt (st a) 40 ((bytes tail.val).take (8 * k))) _ _ _ _ (by simp) rfl ?_ ?_
  · intro i it it' s hi e h
    simp only [stream.Label.on_loop.body, e, bind_tc_ok, lift]
    have hl : (bytes tail.val).length = 96 := by simp
    step with word_spec tail.to_slice i (by simp; omega) as ⟨w, hw⟩
    step as ⟨j, hj⟩
    step as ⟨x, hx⟩
    step as ⟨s', hs'⟩
    refine ⟨_, rfl, ?_⟩
    rw [hs', Mldsa.Sponge.st_set, bv_xor, Mldsa.Sponge.lane_of hx, xor_word _ _ _ (by simp; omega) w hw, h, to_slice_val,
      Nat.mul_succ, List.take_add, xorAt_append, List.length_take, min_eq_left (by omega), show 8 * j.val = 40 + 8 * i.val by omega]
  · intro it it' s e h
    simp only [stream.Label.on_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨s, rfl, by rwa [List.take_of_length_le (by simp; omega)] at h⟩

theorem on_spec (a : stream.Label) (x : Slice U8) (hx : x.length ≤ 95) : stream.Label.on a x ⦃ r =>
    st r = xorByte (xorByte (xorAt (st a) 40 (bytes x.val)) (40 + x.length) 4) 135 0x80 ⦄ := by
  unfold stream.Label.on
  have w : stream.WORDS.val = 17 := by simp [stream.WORDS]
  have w2 : stream.INPUT.val = 95 := by simp [stream.INPUT]
  step
  step as ⟨s1, back, e1, e2, e3⟩
  step as ⟨s2, hs2⟩
  step as ⟨t2, ht2⟩
  step as ⟨i3, hi3⟩
  step as ⟨i4, hi4⟩
  step as ⟨t3, ht3⟩
  step as ⟨i5, hi5⟩
  step with on_loop t3 a i5 (by omega) as ⟨r, hr⟩
  obtain ⟨z, hz⟩ := Mldsa.array_zeroize_returns (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes) (fun _ => ⟨_, rfl⟩) t3
  refine head hz ((spec_ok _).2 ?_)
  have hx' : x.val.length ≤ 95 := hx
  have g : ∀ n < 96, ((back s2).val[n]!).val = ((bytes x.val).getD n 0).val := fun n hn => by
    rw [e3, hs2, setSlice_fit _ _ _ (by simp; omega)]
    by_cases c : n < x.val.length
    · rw [bytes_getD c, getElem!_pos _ _ (by simp; omega)]; simp [List.getElem_append_left, c]
    · rw [List.getD_eq_default _ _ (by simp; omega), getElem!_pos _ _ (by simp; omega)]
      simp [List.getElem_append_right, not_lt.1 c, Array.repeat_val, -List.reduceReplicate]
  have g2 : ∀ n < 96, (t2.val[n]!).val = ((bytes x.val).getD n 0).val ^^^ if n = x.val.length then 4 else 0 := fun n hn => by
    rw [ht2, get_set _ _ _ _ (by simp; omega), Slice.len_val]
    by_cases c : n = x.val.length
    · rw [if_pos c, if_pos c, List.getD_eq_default _ _ (by simp; omega)]; rfl
    · rw [if_neg c, if_neg c, g n hn, Nat.xor_zero]
  have g3 : ∀ n < 96, ((bytes t3.val).getD n 0).val =
      (((bytes x.val).getD n 0).val ^^^ if n = x.val.length then 4 else 0) ^^^ if n = 95 then 128 else 0 := fun n hn => by
    rw [bytes_getD (by simpa using hn), ← getElem!_pos t3.val n, ht3, get_set _ _ _ _ (by simp; omega), w2]
    split_ifs with c d d
    all_goals first | (rw [g2 n hn]; simp [*]; done) | skip
    all_goals
      rw [hi4, UScalar.val_or, hi3, ← getElem!_pos t2.val _, w2, g2 95 (by omega), List.getD_eq_default _ _ (by simp; omega),
        List.getD_eq_default _ _ (by simp; omega)]
      simp [← c, d]
  rw [hr]
  refine (xor_at _ _ _).unique (((xor_at _ _ _).trans (xor_byte _ _ _)).trans (xor_byte _ _ _)) fun n _ => ?_
  unfold byteAt
  by_cases c : 40 ≤ n
  · simp only [c, if_true]
    by_cases d : n - 40 < 96
    · rw [g3 _ d]
      have : x.length = x.val.length := rfl
      simp only [show n - 40 = x.val.length ↔ n = 40 + x.length by omega, show n - 40 = 95 ↔ n = 135 by omega]
      rfl
    · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega), if_neg (by simp only [Slice.length]; omega),
        if_neg (by omega)]; rfl
  · rw [if_neg c, if_neg c, if_neg (by omega), if_neg (by omega)]; rfl

end Four
end Refine.Pingo
