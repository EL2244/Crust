import Refine.SeedEngine.Statement.Long
import Refine.Mldsa.Proof.Keccak
/-! # Sponges whose input fills whole blocks, and writes of bytes -/
noncomputable section
namespace Refine.SeedEngine.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine
open Common (Bytes)
open Fips204.Keccak (State keccakF absorb xorBlock xorByte readByte kmacXof256)
open Refine.Mldsa (st read cshakeHead)
open Refine.Mldsa.Sponge
open Fips204.Keccak (absorb_eq_absorbP keccakF_eq_keccakP pad bytepad encodeString leftEncode rightEncode cshake256 cshake256N sponge)

theorem text_toStr {s : String} (h : (text s).length < 32) : bytes (toStr s).val = text s :=
  toStr_bytes s (by simp only [text, List.length_map] at h; omega)
theorem toStr_short {s : String} (h : (text s).length < 32) : (toStr s).val.length < 32 := by
  rw [← bytes_length, text_toStr h]; exact h
/-- The name KMAC. -/
abbrev kmacName : Bytes := [0x4b, 0x4d, 0x41, 0x43]
theorem text_kmac : bytes (Rust.toStr "KMAC").val = kmacName := (text_toStr (by decide +kernel)).trans (by decide +kernel)
/-- KMAC's block for a key of 32 bytes. -/
def keyBlock (key : Bytes) : Bytes := [1, 136, 2, 1, 0] ++ key ++ List.replicate 99 0
/-- The state of KMAC after the label and the key. -/
def keyed (label key : Bytes) : State := keccakF (xorBlock (absorb 136 (cshakeHead kmacName label)) (keyBlock key))

theorem absorb_block (H B : Bytes) (hH : H.length % 136 = 0) (hB : B.length = 136) :
    absorb 136 (H ++ B) = keccakF (xorBlock (absorb 136 H) B) := by
  rw [absorb_eq_absorbP, absorb_eq_absorbP, keccakF_eq_keccakP, ← taken_whole _ _ (by rw [List.length_append]; omega),
    taken_run_end (by decide) _ _ _ (by omega), hH, taken_whole _ _ hH]
  rfl
theorem head_length (N S : Bytes) : (cshakeHead N S).length % 136 = 0 := Refine.Mldsa.Encode.bytepad_length _
theorem keyBlock_eq (key : Bytes) (hk : key.length = 32) : bytepad (encodeString key) 136 = keyBlock key := by
  simp only [bytepad, encodeString, hk, show leftEncode 136 = [1, 136] by rewrite [Fips204.Keccak.leftEncode_fun]; decide +kernel,
    show leftEncode (8 * 32) = [2, 1, 0] by rewrite [Fips204.Keccak.leftEncode_fun]; decide +kernel, List.length_append, keyBlock]
  rfl
theorem kmac_last (key label x tail : Bytes) (hk : key.length = 32) (hx : (x ++ tail).length = 136)
    (hp : ∀ H : Bytes, H.length % 136 = 0 → pad 136 0x04 (H ++ (x ++ [0, 1])) = H ++ (x ++ tail)) (j : ℕ) : kmacXof256 key x label j =
    readByte (keccakF^[j / 136 + 1] (xorBlock (keyed label key) (x ++ tail))) (j % 136) := by
  have h1 := head_length kmacName label
  have h2 : (keyBlock key).length = 136 := by simp [keyBlock, hk]
  have h3 : (cshakeHead kmacName label ++ keyBlock key).length % 136 = 0 := by rw [List.length_append]; omega
  rw [kmacXof256, cshake256N, if_neg (by simp), keyBlock_eq key hk, show rightEncode 0 = [0, 1] by rewrite [Fips204.Keccak.rightEncode_fun]; decide +kernel, sponge,
    Function.iterate_succ_apply, keyed, ← absorb_block _ _ h1 h2, ← absorb_block _ _ h3 hx, ← hp _ h3]
  simp only [cshakeHead, List.append_assoc]
/-- KMACXOF256 on 132 bytes of input. -/
theorem kmac_132 (key label x : Bytes) (hk : key.length = 32) (hx : x.length = 132) (j : ℕ) : kmacXof256 key x label j =
    readByte (keccakF^[j / 136 + 1] (xorBlock (keyed label key) (x ++ [0, 1, 0x04, 0x80]))) (j % 136) :=
  kmac_last key label x _ hk (by simp [hx]) (fun H hH => by
    have : (H ++ (x ++ [0, 1])).length % 136 = 134 := by simp only [List.length_append, hx, List.length_cons, List.length_nil]; omega
    simp only [pad, this]; simp) j
/-- KMACXOF256 on 133 bytes of input. -/
theorem kmac_133 (key label x : Bytes) (hk : key.length = 32) (hx : x.length = 133) (j : ℕ) : kmacXof256 key x label j =
    readByte (keccakF^[j / 136 + 1] (xorBlock (keyed label key) (x ++ [0, 1, 0x84]))) (j % 136) :=
  kmac_last key label x _ hk (by simp [hx]) (fun H hH => by
    have : (H ++ (x ++ [0, 1])).length % 136 = 135 := by simp only [List.length_append, hx, List.length_cons, List.length_nil]; omega
    simp only [pad, this]; simp) j
theorem xorByte_comm (A : State) (i j : ℕ) (a b : Fin 256) : xorByte (xorByte A i a) j b = xorByte (xorByte A j b) i a :=
  lane_ext fun l hl => by
    simp only [xorByte, lane_set]
    by_cases h1 : i / 8 = l <;> by_cases h2 : j / 8 = l <;> by_cases h3 : i / 8 = j / 8 <;>
      simp_all [BitVec.xor_assoc, BitVec.xor_comm (BitVec.ofNat 64 a <<< _), eq_comm]
theorem xorBlock_xorByte (A : State) (i : ℕ) (a : Fin 256) (x : Bytes) : xorBlock (xorByte A i a) x = xorByte (xorBlock A x) i a := by
  induction x using List.reverseRecOn with
  | nil => rfl
  | append_singleton x b ih => rw [xorBlock_snoc, xorBlock_snoc, ih, xorByte_comm]
/-- A page of a long stream: the padding may come before the 80 bytes of input. -/
theorem page_eq (x : Bytes) (hx : x.length = 80) (j : ℕ) : oracle "seed-engine/long" x j = readByte (keccakF^[j / 136 + 1]
    (xorBlock (xorByte (xorByte (absorb 136 (cshakeHead [] (text "seed-engine/long"))) 80 0x04) 135 0x80) x)) (j % 136) := by
  have h1 := head_length [] (text "seed-engine/long")
  rw [oracle, cshake256, cshake256N, if_neg (fun h => absurd h.2 (by decide +kernel)), sponge, Function.iterate_succ_apply,
    xorBlock_xorByte, xorBlock_xorByte, absorb_eq_absorbP, absorb_eq_absorbP, absorbP_pad (by decide) _ _ (by decide),
    ← cshakeHead, taken_run (by decide) _ _ _ (by omega), taken_whole _ _ h1, h1,
    show (cshakeHead [] (text "seed-engine/long") ++ x).length % 136 = 80 by rw [List.length_append]; omega, ← keccakF_eq_keccakP]
  rfl
theorem number_testBit (w : Bytes) (j : ℕ) : (number w).testBit j = (w.getD (j / 8) 0).val.testBit (j % 8) := by
  induction w generalizing j with
  | nil => simp [number]
  | cons a w ih =>
    rw [number_cons, Nat.add_comm, show 256 * number w = 2 ^ 8 * number w from rfl,
      Nat.testBit_two_pow_mul_add _ (show a.val < 2 ^ 8 from a.isLt)]
    split_ifs with h
    · rw [show j / 8 = 0 by omega, Nat.mod_eq_of_lt h]; rfl
    · rw [ih, show j / 8 = (j - 8) / 8 + 1 by omega, show (j - 8) % 8 = j % 8 by omega]; rfl
theorem xorBlock_append (A : State) (x y : Bytes) : xorBlock A (x ++ y) = xorAt (xorBlock A x) x.length y := by
  simp [xorBlock, xorAt, List.zipIdx_append]
/-- A block of whole words changes the state word by word. -/
theorem lane_xorBlock (A : State) (b : Bytes) (n : ℕ) (hb : b.length = 8 * n) (w : ℕ) (hw : w < 25) :
    Fips204.Keccak.lane (xorBlock A b) w =
      if w < n then Fips204.Keccak.lane A w ^^^ BitVec.ofNat 64 (number ((b.drop (8 * w)).take 8)) else Fips204.Keccak.lane A w := by
  induction n generalizing b w with
  | zero => rw [List.length_eq_zero_iff.1 hb]; rfl
  | succ n ih =>
    have l1 : (b.take (8 * n)).length = 8 * n := by rw [List.length_take]; omega
    have l2 : (b.drop (8 * n)).length = 8 := by rw [List.length_drop]; omega
    conv_lhs => rw [← List.take_append_drop (8 * n) b]
    rw [xorBlock_append, l1, xorAt_word _ _ _ l2 (by omega) (BitVec.ofNat 64 (number (b.drop (8 * n))))
      (fun j hj => by rw [BitVec.getLsbD_ofNat, number_testBit]; simp [hj]), lane_set, show 8 * n / 8 = n by omega]
    by_cases c : n = w
    · subst c
      rw [if_pos ⟨rfl, hw⟩, if_pos (by omega), ih _ l1 _ hw, if_neg (by omega), List.take_of_length_le l2.le]
    · rw [if_neg (fun h => c h.1), ih _ l1 _ hw]
      by_cases d : w < n
      · rw [if_pos d, if_pos (by omega), List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
      · rw [if_neg d, if_neg (by omega)]
/-- The eight bytes of a word of a state. -/
theorem le_lane (A : State) (w : ℕ) : le 8 (Fips204.Keccak.lane A w).toNat = read (readByte A) (8 * w) 8 := by
  apply List.ext_getElem (by simp [Refine.Mldsa.read])
  intro i h _
  have hi : i < 8 := by simpa using h
  simp only [le, Refine.Mldsa.read, List.getElem_map, List.getElem_range, List.getElem_ofFn, readByte]
  rw [show (8 * w + i) / 8 = w by omega, show (8 * w + i) % 8 = i by omega, BitVec.toNat_ushiftRight, Refine.Mldsa.Encode.shift_eq]
theorem lane_side (s : lanes.States) (l w : ℕ) (hw : w < 25) :
    Fips204.Keccak.lane (side s l) w = ((s.words.val[w]!).val[l]!).bv := by simp [Fips204.Keccak.lane, side, hw]
/-- The bytes of word w of state l. -/
theorem side_bytes (s : lanes.States) (l w : ℕ) (hw : w < 25) :
    bytes (core.num.U64.to_le_bytes ((s.words.val[w]!).val[l]!)).val = read (readByte (side s l)) (8 * w) 8 := by
  rw [u64_to_le, ← le_lane, lane_side s l w hw]; rfl
@[simp] theorem read_length (t : Tape) (i n : ℕ) : (read t i n).length = n := by simp [Refine.Mldsa.read]
theorem read_get (t : Tape) (i n k : ℕ) (h : k < (read t i n).length) : (read t i n)[k] = t (i + k) := by simp [Refine.Mldsa.read]
theorem read_add (t : Tape) (i m n : ℕ) : read t i (m + n) = read t i m ++ read t (i + m) n := by
  apply List.ext_getElem (by simp)
  intro k h _
  rw [read_get, List.getElem_append]
  split
  · rw [read_get]
  · rw [read_get]; congr 1; simp only [read_length] at *; omega
theorem read_congr {t u : Tape} {i j n : ℕ} (h : ∀ k < n, t (i + k) = u (j + k)) : read t i n = read u j n := by
  apply List.ext_getElem (by simp)
  intro k h1 _
  rw [read_get, read_get, h k (by simpa using h1)]
theorem read_slice (t : Tape) (i n a m : ℕ) (h : a + m ≤ n) : ((read t i n).drop a).take m = read t (i + a) m := by
  apply List.ext_getElem (by simp; omega)
  intro k h1 _
  rw [List.getElem_take, List.getElem_drop, read_get, read_get, Nat.add_assoc]
/-- word needs no premise on the width of words. -/
theorem word_bv (b : Slice U8) (i : Usize) (h : 8 * i.val + 8 ≤ b.val.length) :
    lanes.word b i ⦃ r => r.bv = BitVec.ofNat 64 (number (((bytes b.val).drop (8 * i.val)).take 8)) ⦄ := by
  unfold lanes.word
  step as ⟨s, back, hs, hback⟩
  step as ⟨i0, h0⟩
  step as ⟨i1, h1⟩
  step as ⟨i2, h2⟩
  step as ⟨s1, e1, e2⟩
  step as ⟨s2, e3⟩
  have e : (back s2).val = (b.val.drop (8 * i.val)).take 8 := by
    rw [hback, e3, Array.from_slice_val _ _ (by simpa using e2.trans (by omega)), e1, h0, h2, h1, List.slice]; simp
  rw [← bytes_drop, ← bytes_take, ← e, ← u64_from_le]
  simp

/-! ## Writes into a list -/
theorem setSlice_mid {α : Type} (x y z w : List α) (i : ℕ) (hi : x.length = i) (h : y.length = w.length) :
    (x ++ y ++ z).setSlice! i w = x ++ w ++ z := by
  subst hi
  simp only [List.setSlice!, List.length_append]
  rw [Nat.min_eq_left (by omega), List.take_length, List.append_assoc x y, List.take_left, ← h, ← List.length_append,
    ← List.append_assoc x y, List.drop_left]

end Refine.SeedEngine.Proof
