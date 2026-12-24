import Rust.Proof.Math.Division

/-! The lemmas of the Verus module frodo::math::bits. -/

set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace FrodoAsm.Verus.Kem

variable [Unspecified]

theorem lemma_sum_ext (n : Nat) (f g : Int → Int)
    (h1 : ∀ (k : Int), 0 ≤ k ∧ k < (n : Int) → f k = g k) :
    sum n f = sum n g := by
  by_cases h2 : n > 0
  · have h3 := lemma_sum_ext (asNat ((n : Int) - 1)) f g (by grind)
    grind [vd, vr]
  · grind [vd, vr]
termination_by n
decreasing_by all_goals vdec

theorem lemma_sum_of_bits (x : Int) (n : Nat) (f : Int → Int)
    (h1 : ∀ (k : Int), 0 ≤ k ∧ k < (n : Int) → f k = bit x k * (pow2 (asNat k) : Int)) :
    sum n f = mod x (pow2 n : Int) := by
  by_cases h2 : n = 0
  · have h3 := pow2_values
    grind [vd, vr]
  · let m : Nat := asNat ((n : Int) - 1)
    have h4 := lemma_sum_of_bits x m f (by grind)
    have h5 := pow2_pos m
    have h6 : pow2 n = 2 * pow2 (asNat ((n : Int) - 1)) := by rw [← pow2_succ]; congr 1; grind
    let d : Int := (pow2 m : Int)
    have h7 : f (m : Int) = bit x (m : Int) * d := by grind
    let a : Int := div x d
    let r : Int := mod x d
    have h8 := Div.mul_div_add_mod x d (by omega)
    have h9 := Div.mod_range x d (by omega)
    let h : Int := a / 2
    let b : Int := a % 2
    have h10 : (x = h * (2 * d) + (b * d + r) ∧ 0 ≤ b * d + r ∧ b * d + r < 2 * d) := by
      have h11 : x = d * a + r := h8.symm
      have h12 : a = 2 * h + b := by omega
      have h13 : 0 ≤ b ∧ b < 2 := by omega
      have h14 : 0 ≤ r ∧ r < d := by assumption
      (refine ⟨?_, ?_, ?_⟩ <;> nlinarith)
    have h15 := Div.div_mod_unique x (2 * d) h (b * d + r) (by grind) (by omega) (by omega)
    have hm : (m : Int) = n - 1 := asNat_cast _ (by omega)
    have hb : bit x (m : Int) = b := by simp only [bit, asNat_natCast, b, a, d]
    rw [sum_pos _ _ (by omega), ← hm, asNat_natCast, h4, h7, hb, h6]
    change r + b * d = mod x ((2 * pow2 m : Nat) : Int)
    push_cast; rw [h15.2]; omega
termination_by n
decreasing_by all_goals vdec

theorem lemma_bit_add_multiple (x y : Int) (m : Nat) (k : Int)
    (h1 : 0 ≤ k ∧ k < (m : Int)) :
    bit (x + (pow2 m : Int) * y) k = bit x k := by
  let rest : Nat := asNat ((m : Int) - k - 1)
  have h2 := pow2_add (asNat k) (rest + 1)
  have h3 := pow2_succ rest
  have h4 := pow2_pos (asNat k)
  let d : Nat := pow2 (asNat k)
  let e : Int := (pow2 rest : Int)
  let j : Int := 2 * (e * y)
  have h5 : (pow2 m : Int) * y = j * (d : Int) := by
    have h6 : (pow2 m : Int) = (d : Int) * (2 * e) := by
      have hk : (asNat k : Int) = k := asNat_cast _ (by omega)
      have hr : (rest : Int) = m - k - 1 := asNat_cast _ (by omega)
      rw [show asNat k + (rest + 1) = m by omega] at h2
      rw [h2, h3]; push_cast; rfl
    have h7 : j = 2 * (e * y) := by omega
    grind
  have h8 := Div.add_mul_div_right x j (d : Int) (by omega)
  grind [vd]

theorem lemma_bit_of_quotient (x : Int) (m : Nat) (k : Int)
    (h1 : 0 ≤ x)
    (h2 : 0 ≤ k) :
    bit x ((m : Int) + k) = bit (div x (pow2 m : Int)) k := by
  have h3 := pow2_add m (asNat k)
  have h4 := pow2_pos m
  have h5 := pow2_pos (asNat k)
  have h6 := Div.div_div_of_nonneg x (pow2 m : Int) (pow2 (asNat k) : Int) (by omega) (by omega)
  grind [vd]

theorem lemma_bit_of_word (o : Seq u8) (i k : Int)
    (h1 : 0 ≤ k ∧ k < 8) :
    bit (word o i) k = bit ((Seq.index o (2 * i)).toNat : Int) k ∧
    bit (word o i) (8 + k) = bit ((Seq.index o (2 * i + 1)).toNat : Int) k := by
  have h2 := pow2_values
  let low : Int := ((Seq.index o (2 * i)).toNat : Int)
  let high : Int := ((Seq.index o (2 * i + 1)).toNat : Int)
  have h3 := lemma_bit_add_multiple low high 8 k (by assumption)
  have h4 : (pow2 8 : Int) * high = 256 * high := by grind
  have h5 := lemma_bit_of_quotient (word o i) 8 k (by grind [vd]) (by omega)
  have h6 : (low + 256 * high) / 256 = high := by omega
  refine ⟨?_, ?_⟩
  · grind [vd]
  · grind [vd]

theorem lemma_strings_of_words (o : Seq u8) (i : Int)
    (h1 : 0 ≤ i)
    (h2 : 2 * i + 2 ≤ (Seq.len o : Int)) :
    Seq.len (strings16 (bits o)) = Seq.len o / 2 ∧
    Seq.index (strings16 (bits o)) i = string16 (word o i) := by
  let r : Seq Int := Seq.index (strings16 (bits o)) i
  have h4 : ∀ (k : Int), 0 ≤ k ∧ k < 16 → Seq.index r k = Seq.index (string16 (word o i)) k := by
    intro k h3
    let t : Int := 16 * i + k
    have h5 : Seq.index r k = bit ((Seq.index o (t / 8)).toNat : Int) (t % 8) := by grind [strings16, bits]
    by_cases h6 : k < 8
    · have h7 := lemma_bit_of_word o i k (by omega)
      have h8 : t / 8 = 2 * i ∧ t % 8 = k := by omega
      grind [vd, strings16, bits]
    · have h9 := lemma_bit_of_word o i (k - 8) (by omega)
      have h10 : t / 8 = 2 * i + 1 ∧ t % 8 = k - 8 := by omega
      grind [vd, strings16, bits]
  have h11 : r = string16 (word o i) := by
    have hl : Seq.len r = 16 := by grind [vd, strings16, bits]
    exact Seq.ext (by rw [hl, string16, Seq.len_new]) fun k a b => h4 k (by omega)
  refine ⟨?_, ?_⟩
  · grind [strings16, bits]
  · assumption

theorem lemma_strings_len (o : Seq u8) :
    Seq.len (strings16 (bits o)) = Seq.len o / 2 := by
  grind [strings16, bits]

theorem lemma_unsigned (b : Seq Int) (x : Int)
    (h1 : ∀ (k : Int), 0 ≤ k ∧ k < (Seq.len b : Int) → Seq.index b k = bit x k) :
    unsigned b = mod x (pow2 (Seq.len b) : Int) := by
  have h2 := lemma_sum_of_bits x (Seq.len b) (fun (k : Int) => Seq.index b k * (pow2 (asNat k) : Int)) (by grind)
  assumption

theorem lemma_string16_value (w : Int)
    (h1 : 0 ≤ w ∧ w < 65536) :
    unsigned (string16 w) = w ∧
    signed (string16 w) = (if w < 32768 then w else w - 65536 : Int) := by
  have h2 := pow2_values
  let b : Seq Int := string16 w
  have h3 := lemma_unsigned b w (by grind [vd])
  have h4 : pow2 (Seq.len b) = 65536 := by grind [vd]
  have h5 := Div.mod_eq_of_lt ((asNat w : Nat) : Int) (65536 : Int) (by omega) (by exact_mod_cast (by grind : (asNat w) < 65536))
  have h6 := lemma_unsigned (drop_last b) w (by grind [vd])
  let top : Int := w / 32768 % 2
  have h7 : Seq.last b = top := by grind [vd]
  have h8 : signed b = (0 - top) * 32768 + w % 32768 := by grind [vd]
  refine ⟨?_, ?_⟩
  · grind
  · grind

theorem lemma_byte_of_bits (b : Seq Int) (j v : Int)
    (h1 : 0 ≤ j ∧ j < ((Seq.len b / 8 : Nat) : Int))
    (h2 : 0 ≤ v ∧ v < 256)
    (h3 : ∀ (k : Int), 0 ≤ k ∧ k < 8 → Seq.index b (8 * j + k) = bit v k) :
    Seq.len (bytes b) = Seq.len b / 8 ∧
    ((Seq.index (bytes b) j).toNat : Int) = v := by
  have h4 := pow2_values
  let f : Int → Int := fun (k : Int) => Seq.index b (8 * j + k) * (pow2 (asNat k) : Int)
  have h6 : ∀ (k : Int), 0 ≤ k ∧ k < 8 → f k = bit v k * (pow2 (asNat k) : Int) := by
    intro k h5
    have h7 : Seq.index b (8 * j + k) = bit v k := by grind [bytes]
    grind [bytes]
  have h8 := lemma_sum_of_bits v 8 f (by assumption)
  have h9 : Seq.index (bytes b) j = asU 8 (sum 8 f) := by grind [bytes]
  refine ⟨?_, ?_⟩
  · grind [bytes]
  · grind [bytes]

theorem lemma_bytes_of_string16 (x : Int)
    (h1 : 0 ≤ x ∧ x < 65536) :
    bytes (string16 x) = [asU 8 (x % 256), asU 8 (x / 256)] := by
  let o : Seq u8 := [asU 8 (x % 256), asU 8 (x / 256)]
  let b : Seq Int := string16 x
  have h2 : word o 0 = x := by grind [vd]
  have h4 : ∀ (k : Int), 0 ≤ k ∧ k < 8 → Seq.index b ((((8 : Nat) * 0 : Nat) : Int) + k) = bit ((Seq.index o 0).toNat : Int) k := by
    intro k h3
    have h5 := lemma_bit_of_word o 0 k (by assumption)
    grind [vd]
  have h7 : ∀ (k : Int), 0 ≤ k ∧ k < 8 → Seq.index b ((((8 : Nat) * 1 : Nat) : Int) + k) = bit ((Seq.index o 1).toNat : Int) k := by
    intro k h6
    have h8 := lemma_bit_of_word o 0 k (by assumption)
    grind [vd]
  have h9 := lemma_byte_of_bits b 0 ((Seq.index o 0).toNat : Int) (by grind [vd]) (by omega) (by assumption)
  have h10 := lemma_byte_of_bits b 1 ((Seq.index o 1).toNat : Int) (by grind [vd]) (by omega) (by assumption)
  have h11 : bytes b = o := by
    have hb : Seq.len b = 16 := by simp only [b, string16, Seq.len_new]
    have hl : Seq.len (bytes b) = 2 := by rw [h9.1, hb]
    refine Seq.ext hl fun i h0 h1 => ?_
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact BitVec.eq_of_toNat_eq (by omega)
    · exact BitVec.eq_of_toNat_eq (by omega)
  assumption

end FrodoAsm.Verus.Kem
