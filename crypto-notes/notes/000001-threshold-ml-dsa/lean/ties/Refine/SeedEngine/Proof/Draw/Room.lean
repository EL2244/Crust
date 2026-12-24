import Refine.SeedEngine.Proof.Draw.Base
/-! # Rooms, words of a stream and the reduction -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Draw
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical Refine.SeedEngine.Proof
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Refine.Mldsa (read)

/-- The outside call that places a buffer returns some number. -/
theorem to_line_spec [X : Ext] {aes} (_ : Aes X aes) [L : Fact (Aligns X)] (s : Slice U64) : ext.to_line s ⦃ _ => True ⦄ := L.out s
theorem room_new_spec (W : Words64) [X : Ext] {aes} (A : Aes X aes) [Fact (Aligns X)] (len : Usize) (h : len.val < 2 ^ 60) :
    draw.Room.new len ⦃ r => RoomOk r len.val ∧ ∀ w < len.val, roomAt r w = 0#u64 ⦄ := by
  have := umax W
  unfold draw.Room.new
  step as ⟨i, hi⟩
  step with fromElem_spec core.clone.CloneU64 0#u64 rfl i as ⟨v, hv⟩
  step with to_line_spec A as ⟨j⟩
  step as ⟨f, hf⟩
  have : f.val < 8 := by omega
  refine ⟨⟨this, by simp [hv, hi]⟩, fun w hw => ?_⟩
  simp only [roomAt, hv]
  rw [getElem!_pos (List.replicate _ _) _ (by simp; omega), List.getElem_replicate]
theorem room_part_spec (W : Words64) (r : draw.Room) {len : ℕ} (h : RoomOk r len) (a n : Usize) (hn : a.val + n.val ≤ len) :
    draw.Room.part r a n ⦃ s back => s.val.length = n.val ∧ (∀ t < n.val, s.val[t]! = roomAt r (a.val + t)) ∧
      ∀ s' : Slice U64, s'.val.length = n.val → RoomOk (back s') len ∧
        ∀ w < len, roomAt (back s') w = if a.val ≤ w ∧ w < a.val + n.val then s'.val[w - a.val]! else roomAt r w ⦄ := by
  obtain ⟨h1, h2⟩ := h
  have := r.words.property
  unfold draw.Room.part
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  step as ⟨s, back, g1, g2, g3⟩
  have g2 : s.val.length = _ := g2
  refine ⟨by omega, fun t ht => ?_, fun s' hs => ?_⟩
  · rw [g1, List.getElem!_slice _ _ _ _ (by omega), roomAt, hi, Nat.add_assoc]
  · have e : (back s').val = r.words.val.setSlice! i.val s'.val := by rw [g3]; simp [alloc.vec.Vec.setSlice!]; rfl
    refine ⟨⟨h1, by show (back s').val.length = _; rw [e, List.length_setSlice!, h2]⟩, fun w hw => ?_⟩
    simp only [roomAt, e]
    split
    · rw [List.getElem!_setSlice!_middle _ _ _ _ (by omega)]; congr 1; omega
    · by_cases c : w < a.val
      · rw [List.getElem!_setSlice!_prefix _ _ _ _ (by omega)]
      · rw [List.getElem!_setSlice!_suffix _ _ _ _ (by omega)]
theorem reduce_spec (x : U64) : draw.reduce x ⦃ r => r.val = x.val % q ⦄ := by
  unfold draw.reduce
  have hx : x.val < 2 ^ 64 := x.hBounds
  step as ⟨i, hi⟩
  rw [Nat.shiftRight_eq_div_pow] at hi
  step with Refine.Mldsa.reduce_spec i (by omega) as ⟨i1, h1⟩
  rw [Refine.Mldsa.q_val] at h1
  step as ⟨i2, h2⟩
  step as ⟨i3, h3⟩
  step as ⟨i4, h4⟩
  step as ⟨i5, h5⟩
  step as ⟨i6, h6⟩
  have h2 : i2.val = i1.val := by rw [h2]; scalar_tac
  have h3 : i3.val = i1.val * 4193792 := by
    rw [h3, core.num.U64.wrapping_mul_val_eq, Refine.Mldsa.size64, h2]
    exact Nat.mod_eq_of_lt (by show _ * 4193792 < _; omega)
  have h4 : i4.val = x.val % 2 ^ 32 := by rw [h4]; scalar_tac
  have h5 : i5.val = i4.val := by rw [h5]; scalar_tac
  have h6 : i6.val = i1.val * 4193792 + x.val % 2 ^ 32 := by
    rw [h6, core.num.U64.wrapping_add_val_eq, Refine.Mldsa.size64, h3, h5, h4]; omega
  refine spec_mono (Refine.Mldsa.reduce_spec _ (by omega)) fun r hr => ?_
  rw [hr, h6, h1, hi, Refine.Mldsa.q_val]; show _ = _ % 8380417; omega
theorem run_end_spec (W : Words64) (chunk : Usize) (G : Region) (a blocks : Usize) (h0 : 0 < chunk.val) (hc : chunk.val < 2 ^ 32)
    (hb : G.start.val + blocks.val < 2 ^ 56) (ha : a.val < blocks.val) :
    draw.run_end chunk G a blocks ⦃ b => a.val < b.val ∧ b.val ≤ blocks.val ∧ b.val - a.val ≤ chunk.val ⦄ := by
  have := umax W
  unfold draw.run_end
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  have : i2.val < chunk.val := hi2 ▸ Nat.mod_lt _ h0
  step as ⟨e, he⟩
  split
  · rename_i c; have c : e.val < blocks.val := c
    exact (spec_ok _).2 (by omega)
  · rename_i c; have c : ¬ e.val < blocks.val := c
    exact (spec_ok _).2 (by omega)
theorem wordAt_lt (t : Tape) (W : ℕ) : wordAt t W < 2 ^ 64 := by
  have := number_lt (read t (8 * W) 8)
  rwa [read_length] at this
/-- Word w of bytes that hold n words of a stream from word p on. -/
theorem word_spec (b : Slice U8) {t : Tape} {p n : ℕ} (h : bytes b.val = read t (8 * p) (8 * n)) (w : Usize) (hw : w.val < n) :
    lanes.word b w ⦃ v => v.val = wordAt t (p + w.val) ⦄ := by
  have hl : b.val.length = 8 * n := by simpa using congrArg List.length h
  refine spec_mono (word_bv b w (by omega)) fun v hv => ?_
  rw [h, read_slice _ _ _ _ _ (by omega), ← Nat.mul_add] at hv
  have := congrArg BitVec.toNat hv
  rw [BitVec.toNat_ofNat] at this
  exact this.trans (Nat.mod_eq_of_lt (wordAt_lt t _))
theorem number_append (a b : Bytes) : number (a ++ b) = number a + 256 ^ a.length * number b := by
  simp [number, Nat.ofDigits_append]
theorem word_halves (t : Tape) (W : ℕ) : wordAt t W = number (read t (4 * (2 * W)) 4) + 2 ^ 32 * number (read t (4 * (2 * W + 1)) 4) := by
  rw [wordAt, read_add t _ 4 4, number_append, read_length, show 4 * (2 * W) = 8 * W by omega, show 4 * (2 * W + 1) = 8 * W + 4 by omega]
  rfl
/-- The two strings of a word. -/
theorem string_low (t : Tape) (W : ℕ) : string t (2 * W) = wordAt t W % 2 ^ 23 := by
  rw [word_halves, string]; omega
theorem string_high (t : Tape) (W : ℕ) : string t (2 * W + 1) = wordAt t W / 2 ^ 32 % 2 ^ 23 := by
  have := number_lt (read t (4 * (2 * W)) 4)
  rw [read_length] at this
  rw [word_halves, string]; omega
theorem spare_lt (aes form κ s) : spare aes form κ false s < q := by
  unfold spare
  cases h : firstGood false (spares aes form κ false s) with
  | none => decide
  | some x => simpa using List.find?_some h
theorem residueAt_lt (aes form κ s) : residueAt aes form κ s < q := by
  unfold residueAt
  split
  · assumption
  · exact spare_lt ..

end Refine.SeedEngine.Batch.Proof.Draw
