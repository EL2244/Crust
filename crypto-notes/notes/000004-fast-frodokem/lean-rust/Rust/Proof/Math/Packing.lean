import Rust.Proof.Math.Bits
import Rust.Proof.Math.BitLemmas
import Rust.Proof.Math.Division

/-! The lemmas of the Verus module frodo::math::packing. -/

set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace FrodoAsm.Verus.Kem

variable [Unspecified]

theorem lemma_sum_is_binary (g f : Int → Int) (n m : Nat)
    (h1 : m ≤ n)
    (h2 : ∀ (k : Int), 0 ≤ k ∧ k < (n : Int) → f k = g k * (pow2 (asNat ((n : Int) - 1 - k)) : Int)) :
    sum m f = binary g m * (pow2 (asNat ((n : Int) - (m : Int))) : Int) := by
  by_cases h3 : m > 0
  · let l : Nat := asNat ((m : Int) - 1)
    have h4 := lemma_sum_is_binary g f n l (by grind) (by assumption)
    let w : Int := (pow2 (asNat ((n : Int) - (m : Int))) : Int)
    have h5 : pow2 (asNat ((n : Int) - (l : Int))) = 2 * pow2 (asNat (((asNat ((n : Int) - (l : Int))) : Int) - 1)) := by rw [← pow2_succ]; congr 1; grind
    have h6 : f (l : Int) = g (l : Int) * w := by grind
    let a : Int := binary g l
    let b : Int := g (l : Int)
    have h7 : a * (2 * w) + b * w = (2 * a + b) * w := by
      grind
    have hl : (l : Int) = m - 1 := asNat_cast _ (by omega)
    have e : asNat ((asNat ((n : Int) - l) : Int) - 1) = asNat ((n : Int) - m) := by
      rw [asNat_cast _ (by omega)]; congr 1; omega
    rw [sum_pos _ _ h3, binary, if_neg (by omega), ← hl, asNat_natCast, h4, h6, h5, e]
    push_cast; exact h7
  · grind [vd, vr]
termination_by m
decreasing_by all_goals vdec

theorem lemma_bit_of_double (a b j : Int)
    (h1 : 0 ≤ a)
    (h2 : 0 ≤ b ∧ b < 2)
    (h3 : 0 ≤ j) :
    bit (2 * a + b) j = (if j = 0 then b else bit a (j - 1) : Int) := by
  by_cases h4 : j = 0
  · have h5 := pow2_values
    have h6 : (2 * a + b) / 1 = 2 * a + b := by omega
    grind [vd]
  · have h7 : pow2 (asNat j) = 2 * pow2 (asNat (((asNat j) : Int) - 1)) := by rw [← pow2_succ]; congr 1; grind
    have h8 := pow2_pos (asNat (j - 1))
    have h9 := Div.div_div_of_nonneg (2 * a + b) 2 (pow2 (asNat (j - 1)) : Int) (by omega) (by omega)
    have h10 : (2 * a + b) / 2 = a := by omega
    grind [vd]

theorem lemma_binary_bits (g : Int → Int) (n : Nat)
    (h1 : ∀ (k : Int), 0 ≤ k ∧ k < (n : Int) → 0 ≤ g k ∧ g k < 2) :
    (0 ≤ binary g n ∧ binary g n < (pow2 n : Int)) ∧
    (∀ (j : Int), 0 ≤ j ∧ j < (n : Int) → bit (binary g n) j = g ((n : Int) - 1 - j)) := by
  by_cases h2 : n = 0
  · have h3 := pow2_values
    refine ⟨?_, ?_⟩
    · grind [vd, vr]
    · omega
  · let l : Nat := asNat ((n : Int) - 1)
    have h4 := lemma_binary_bits g l (by grind)
    have h5 : pow2 n = 2 * pow2 (asNat ((n : Int) - 1)) := by rw [← pow2_succ]; congr 1; grind
    have h7 : ∀ (j : Int), 0 ≤ j ∧ j < (n : Int) → bit (binary g n) j = g ((n : Int) - 1 - j) := by
      intro j h6
      have h8 := lemma_bit_of_double (binary g l) (g (l : Int)) j (by omega) (by grind) (by omega)
      by_cases h9 : j > 0
      · have h10 : bit (binary g l) (j - 1) = g ((l : Int) - 1 - (j - 1)) := by grind
        grind [vd, vr]
      · grind [vd, vr]
    refine ⟨?_, ?_⟩
    · have hl : (l : Int) = n - 1 := asNat_cast _ (by omega)
      have := h1 l (by omega)
      rw [binary, if_neg h2, ← hl, asNat_natCast, h5]; change _ ∧ _ < ((2 * pow2 l : Nat) : Int); omega
    · assumption
termination_by n
decreasing_by all_goals vdec

theorem lemma_falling_sum (g f : Int → Int) (n : Nat)
    (h1 : ∀ (k : Int), 0 ≤ k ∧ k < (n : Int) → 0 ≤ g k ∧ g k < 2)
    (h2 : ∀ (k : Int), 0 ≤ k ∧ k < (n : Int) → f k = g k * (pow2 (asNat ((n : Int) - 1 - k)) : Int)) :
    (0 ≤ sum n f ∧ sum n f < (pow2 n : Int)) ∧
    (∀ (k : Int), 0 ≤ k ∧ k < (n : Int) → bit (sum n f) ((n : Int) - 1 - k) = g k) := by
  have h3 := lemma_sum_is_binary g f n n (by omega) (by assumption)
  have h4 := lemma_binary_bits g n (by assumption)
  have h5 := pow2_values
  let x : Int := binary g n
  let w : Int := (pow2 (asNat ((n : Int) - (n : Int))) : Int)
  have h6 : x * w = x := by
    have h7 : w = 1 := by simp [w, pow2_eq, asNat]
    grind
  have h8 : sum n f = x := by grind
  have h10 : ∀ (k : Int), 0 ≤ k ∧ k < (n : Int) → bit (sum n f) ((n : Int) - 1 - k) = g k := by
    intro k h9
    have h11 : bit (binary g n) ((n : Int) - 1 - k) = g ((n : Int) - 1 - ((n : Int) - 1 - k)) := by grind
    grind
  refine ⟨?_, ?_⟩
  · omega
  · assumption

theorem lemma_same_bits (x y : Int) (n : Nat)
    (h1 : 0 ≤ x ∧ x < (pow2 n : Int))
    (h2 : 0 ≤ y ∧ y < (pow2 n : Int))
    (h3 : ∀ (j : Int), 0 ≤ j ∧ j < (n : Int) → bit x j = bit y j) :
    x = y := by
  let f : Int → Int := fun (k : Int) => bit x k * (pow2 (asNat k) : Int)
  have h4 := lemma_sum_of_bits x n f (by grind)
  have h5 := lemma_sum_of_bits y n f (by grind)
  have h6 := Div.mod_eq_of_lt ((asNat x : Nat) : Int) ((pow2 n : Nat) : Int) (by omega) (by exact_mod_cast (by grind : (asNat x) < (pow2 n)))
  have h7 := Div.mod_eq_of_lt ((asNat y : Nat) : Int) ((pow2 n : Nat) : Int) (by omega) (by exact_mod_cast (by grind : (asNat y) < (pow2 n)))
  grind

theorem lemma_field_bits (d : Nat) (o : Seq u8) (e : Int) :
    (0 ≤ field d o e ∧ field d o e < (pow2 d : Int)) ∧
    (∀ (k : Int), 0 ≤ k ∧ k < (d : Int) → bit (field d o e) ((d : Int) - 1 - k) = packed_bit o (e * (d : Int) + k)) := by
  let g : Int → Int := fun (k : Int) => packed_bit o (e * (d : Int) + k)
  let f : Int → Int := fun (k : Int) => packed_bit o (e * (d : Int) + k) * (pow2 (asNat ((d : Int) - 1 - k)) : Int)
  have h1 := lemma_falling_sum g f d (by grind [vd, field]) (by grind [field])
  have h3 : ∀ (k : Int), 0 ≤ k ∧ k < (d : Int) → bit (field d o e) ((d : Int) - 1 - k) = packed_bit o (e * (d : Int) + k) := by
    intro k h2
    have h4 : g k = packed_bit o (e * (d : Int) + k) := by grind [field]
    grind [field]
  refine ⟨?_, ?_⟩
  · grind [field]
  · assumption

theorem lemma_field_is (d : Nat) (o : Seq u8) (e v : Int)
    (h1 : 0 ≤ v ∧ v < (pow2 d : Int))
    (h2 : ∀ (k : Int), 0 ≤ k ∧ k < (d : Int) → bit v ((d : Int) - 1 - k) = packed_bit o (e * (d : Int) + k)) :
    field d o e = v := by
  have h3 := lemma_field_bits d o e
  have h5 : ∀ (j : Int), 0 ≤ j ∧ j < (d : Int) → bit v j = bit (field d o e) j := by
    intro j h4
    let k : Int := (d : Int) - 1 - j
    have h6 : bit v ((d : Int) - 1 - k) = packed_bit o (e * (d : Int) + k) := by exact h2 k (by omega)
    have h7 := h3.2 k (by omega)
    rw [show (d : Int) - 1 - k = j by omega] at h6 h7
    rw [h6, h7]
  have h7 := lemma_same_bits v (field d o e) d (by assumption) (by omega) (by assumption)
  omega

theorem packing_lemma_index (a k d count : Int)
    (h1 : 0 ≤ a ∧ a < count)
    (h2 : 0 ≤ k ∧ k < d) :
    (0 ≤ a * d + k ∧ a * d + k < count * d) ∧
    div (a * d + k) d = a ∧
    mod (a * d + k) d = k := by
  have h3 : (0 ≤ a * d + k ∧ a * d + k < count * d) := by
    have h4 : 0 ≤ a ∧ a < count := by assumption
    have h5 : 0 ≤ k ∧ k < d := by assumption
    (refine ⟨?_, ?_⟩ <;> nlinarith)
  have h6 := Div.div_mod_unique (a * d + k) d a k (by grind) (by omega) (by omega)
  refine ⟨?_, ?_, ?_⟩
  · assumption
  · omega
  · omega

theorem lemma_split (t d count : Int)
    (h1 : 0 ≤ t ∧ t < count * d)
    (h2 : 0 ≤ count)
    (h3 : 0 ≤ d) :
    0 < d ∧
    (0 ≤ div t d ∧ div t d < count) ∧
    (0 ≤ mod t d ∧ mod t d < d) ∧
    t = div t d * d + mod t d := by
  have h4 : 0 < d := by
    have h5 : 0 ≤ t ∧ t < count * d := by assumption
    have h6 : 0 ≤ d := by assumption
    grind
  have h7 := Div.mul_div_add_mod t d (by omega)
  have h8 := Div.mod_range t d (by assumption)
  let a : Int := div t d
  let k : Int := mod t d
  have h9 : (0 ≤ a ∧ a < count ∧ t = a * d + k) := by
    have h10 : t = d * a + k := Eq.symm (by assumption)
    have h11 : 0 ≤ k ∧ k < d := by assumption
    have h12 : 0 ≤ t ∧ t < count * d := by assumption
    (refine ⟨?_, ?_, ?_⟩ <;> nlinarith)
  refine ⟨?_, ?_, ?_, ?_⟩
  · assumption
  · omega
  · assumption
  · grind

theorem lemma_unpack_fields (p : Params) (o : Seq u8) (n1 n2 : Nat)
    (h1 : 8 * Seq.len o = p.log_q * (n1 * n2)) :
    unpack p o n1 n2 = matrix n1 n2 (fun (i j : Int) => field p.log_q o (i * (n2 : Int) + j)) := by
  let d : Nat := p.log_q
  let x : Seq (Seq Int) := unpack p o n1 n2
  let y : Seq (Seq Int) := matrix n1 n2 (fun (i j : Int) => field d o (i * (n2 : Int) + j))
  let b : Seq Int := pack_bits o
  have h3 : ∀ (i : Int), 0 ≤ i ∧ i < (n1 : Int) → Seq.index x i = Seq.index y i := by
    intro i h2
    have h5 : ∀ (j : Int), 0 ≤ j ∧ j < (n2 : Int) → Seq.index (Seq.index x i) j = Seq.index (Seq.index y i) j := by
      intro j h4
      let e : Int := i * (n2 : Int) + j
      have h6 := packing_lemma_index i j (n2 : Int) (n1 : Int) (by assumption) (by assumption)
      let f : Int → Int := fun (k : Int) => Seq.index b ((i * (n2 : Int) + j) * (d : Int) + k) * (pow2 (asNat ((d : Int) - 1 - k)) : Int)
      let g : Int → Int := fun (k : Int) => packed_bit o (e * (d : Int) + k) * (pow2 (asNat ((d : Int) - 1 - k)) : Int)
      have h8 : ∀ (k : Int), 0 ≤ k ∧ k < (d : Int) → f k = g k := by
        intro k h7
        have h9 := packing_lemma_index e k (d : Int) ((n1 * n2 : Nat) : Int) (by omega) (by assumption)
        have h10 : n1 * n2 * d = d * (n1 * n2) := by
          grind
        grind [vd, unpack, field]
      have h11 := lemma_sum_ext d f g (by assumption)
      grind [vd, unpack, field]
    have h12 : Seq.index x i = Seq.index y i := by (apply Seq.ext <;> grind [vd, unpack, field])
    assumption
  have h13 : x = y := by (apply Seq.ext <;> grind [vd, unpack, field])
  assumption

theorem lemma_byte_bits (b : Seq Int) (t : Int)
    (h1 : Seq.len b % 8 = 0)
    (h2 : 0 ≤ t ∧ t < (Seq.len b : Int))
    (h3 : ∀ (s : Int), 0 ≤ s ∧ s < (Seq.len b : Int) → 0 ≤ Seq.index b s ∧ Seq.index b s < 2) :
    packed_bit (pack_bytes b) t = Seq.index b t := by
  let j : Int := t / 8
  let r : Int := t % 8
  let g : Int → Int := fun (k : Int) => Seq.index b (8 * j + k)
  let f : Int → Int := fun (k : Int) => Seq.index b (8 * j + k) * (pow2 (asNat (7 - k)) : Int)
  have h4 := lemma_falling_sum g f 8 (by grind) (by grind)
  have h5 := pow2_values
  have h6 : Seq.index (pack_bytes b) j = asU 8 (sum 8 f) := by rw [pack_bytes, Seq.index_new _ _ (by omega) (by omega)]
  have h7 : bit (sum 8 f) ((8 : Int) - 1 - r) = g r := by grind
  grind [vd]

theorem lemma_pack_bits (p : Params) (c : Seq (Seq Int)) (n1 n2 : Nat)
    (h1 : p.log_q * n1 * n2 % 8 = 0) :
    Seq.len (pack p c n1 n2) = p.log_q * n1 * n2 / 8 ∧
    (∀ (t : Int), 0 ≤ t ∧ t < ((p.log_q * n1 * n2 : Nat) : Int) → packed_bit (pack p c n1 n2) t = bit (Seq.index (Seq.index c (div (div t (p.log_q : Int)) (n2 : Int))) (mod (div t (p.log_q : Int)) (n2 : Int))) ((p.log_q : Int) - 1 - mod t (p.log_q : Int))) := by
  let d : Nat := p.log_q
  let b : Seq Int := Seq.new (p.log_q * n1 * n2) (fun (t : Int) =>
        let entry : Int := div t (p.log_q : Int)
        let k : Int := mod t (p.log_q : Int)
        let i : Int := div entry (n2 : Int)
        let j : Int := mod entry (n2 : Int)
        bit (Seq.index (Seq.index c i) j) ((p.log_q : Int) - 1 - k))
  let o : Seq u8 := pack p c n1 n2
  have h2 : o = pack_bytes b := by grind [pack]
  have h4 : ∀ (t : Int), 0 ≤ t ∧ t < (Seq.len b : Int) → packed_bit o t = Seq.index b t := by
    intro t h3
    have h5 := lemma_byte_bits b t (by grind [pack]) (by assumption) (by grind [vd, pack])
    assumption
  refine ⟨?_, ?_⟩
  · grind [vd, pack]
  · grind [pack]

theorem lemma_same_bytes (x y : Seq u8)
    (h1 : Seq.len x = Seq.len y)
    (h2 : ∀ (t : Int), 0 ≤ t ∧ t < ((8 * Seq.len x : Nat) : Int) → packed_bit x t = packed_bit y t) :
    x = y := by
  have h4 : ∀ (j : Int), 0 ≤ j ∧ j < (Seq.len x : Int) → Seq.index x j = Seq.index y j := by
    intro j h3
    have h6 : ∀ (k : Int), 0 ≤ k ∧ k < 8 → bit ((Seq.index x j).toNat : Int) k = bit ((Seq.index y j).toNat : Int) k := by
      intro k h5
      let t : Int := 8 * j + 7 - k
      have h7 : packed_bit x t = packed_bit y t := by grind
      have h8 : t / 8 = j ∧ 7 - t % 8 = k := by omega
      grind [vd]
    have h9 := pow2_values
    have h10 := lemma_same_bits ((Seq.index x j).toNat : Int) ((Seq.index y j).toNat : Int) 8 (by omega) (by omega) (by assumption)
    exact BitVec.eq_of_toNat_eq (by omega)
  have h11 : x = y := by (apply Seq.ext <;> grind [vd])
  assumption

theorem lemma_pack_of_unpack (p : Params) (o : Seq u8) (n1 n2 : Nat)
    (h1 : 8 * Seq.len o = p.log_q * n1 * n2) :
    over_zq p (unpack p o n1 n2) n1 n2 ∧
    pack p (unpack p o n1 n2) n1 n2 = o := by
  let d : Nat := p.log_q
  have h2 : (d * n1 * n2 = d * (n1 * n2) ∧ d * n1 * n2 = n1 * n2 * d) := by
    grind
  have h3 := lemma_unpack_fields p o n1 n2 (by grind)
  let c : Seq (Seq Int) := unpack p o n1 n2
  have h5 : ∀ (i j : Int), 0 ≤ i ∧ i < (n1 : Int) ∧ 0 ≤ j ∧ j < (n2 : Int) → 0 ≤ Seq.index (Seq.index c i) j ∧ Seq.index (Seq.index c i) j < q p := by
    intro i j h4
    have h6 := lemma_field_bits d o (i * (n2 : Int) + j)
    grind [vd]
  have h7 := lemma_pack_bits p c n1 n2 (by omega)
  let again : Seq u8 := pack p c n1 n2
  have h9 : ∀ (t : Int), 0 ≤ t ∧ t < ((8 * Seq.len again : Nat) : Int) → packed_bit again t = packed_bit o t := by
    intro t h8
    have h10 := lemma_split t (d : Int) ((n1 * n2 : Nat) : Int) (by grind) (by omega) (by omega)
    let e : Int := div t (d : Int)
    let k : Int := mod t (d : Int)
    have h11 := lemma_split e (n2 : Int) (n1 : Int) (by omega) (by omega) (by omega)
    have h12 : Seq.index (Seq.index c (div e (n2 : Int))) (mod e (n2 : Int)) = field d o e := by 
      simp only [c, h3, matrix]
      rw [Seq.index_new _ _ (by grind) (by grind), Seq.index_new _ _ (by grind) (by grind)]
      congr 1; grind
    have h13 := lemma_field_bits d o e
    have h14 : bit (field d o e) ((d : Int) - 1 - k) = packed_bit o (e * (d : Int) + k) := by grind
    grind
  have h15 := lemma_same_bytes again o (by grind) (by assumption)
  refine ⟨?_, ?_⟩
  · (simp only [vdef] at *; grind)
  · assumption

theorem lemma_unpack_of_pack (p : Params) (c : Seq (Seq Int)) (n1 n2 : Nat)
    (h1 : over_zq p c n1 n2)
    (h2 : n1 * n2 % 8 = 0) :
    Seq.len (pack p c n1 n2) = p.log_q * n1 * n2 / 8 ∧
    unpack p (pack p c n1 n2) n1 n2 = c := by
  let d : Nat := p.log_q
  let h : Nat := n1 * n2 / 8
  have h3 : (d * n1 * n2 = d * (n1 * n2) ∧ d * n1 * n2 = n1 * n2 * d ∧ d * n1 * n2 = 8 * (d * h)) := by
    have h4 : n1 * n2 = 8 * h := by omega
    grind
  have h5 := lemma_pack_bits p c n1 n2 (by grind)
  let o : Seq u8 := pack p c n1 n2
  have h6 := lemma_unpack_fields p o n1 n2 (by grind)
  let x : Seq (Seq Int) := unpack p o n1 n2
  have h8 : ∀ (i : Int), 0 ≤ i ∧ i < (n1 : Int) → Seq.index x i = Seq.index c i := by
    intro i h7
    have h10 : ∀ (j : Int), 0 ≤ j ∧ j < (n2 : Int) → Seq.index (Seq.index x i) j = Seq.index (Seq.index c i) j := by
      intro j h9
      let e : Int := i * (n2 : Int) + j
      have h11 := packing_lemma_index i j (n2 : Int) (n1 : Int) (by assumption) (by assumption)
      have h13 : ∀ (k : Int), 0 ≤ k ∧ k < (d : Int) → bit (Seq.index (Seq.index c i) j) ((d : Int) - 1 - k) = packed_bit o (e * (d : Int) + k) := by
        intro k h12
        have h14 := packing_lemma_index e k (d : Int) ((n1 * n2 : Nat) : Int) (by omega) (by assumption)
        grind
      have h15 := lemma_field_is d o e (Seq.index (Seq.index c i) j) (by grind [vd]) (by assumption)
      simp only [x, h6, matrix]
      rw [Seq.index_new _ _ h7.1 h7.2, Seq.index_new _ _ h9.1 h9.2]; exact h15
    have h16 : Seq.index x i = Seq.index c i := by 
      have : Seq.len (Seq.index x i) = n2 := by
        simp only [x, h6, matrix]; rw [Seq.index_new _ _ h7.1 h7.2, Seq.len_new]
      exact Seq.ext (by rw [this, h1.2.1 i h7]) fun j a b => h10 j ⟨a, by omega⟩
    assumption
  have h17 : x = c := by (apply Seq.ext <;> grind [vd])
  refine ⟨?_, ?_⟩
  · omega
  · assumption

theorem lemma_holds_fields (p : Params) (words o : Seq u8) (n1 n2 : Nat)
    (h1 : 8 * Seq.len o = p.log_q * (n1 * n2))
    (h2 : holds_fields p words o ((n1 * n2 : Nat) : Int)) :
    mat p words n1 n2 = unpack p o n1 n2 ∧
    o = pack p (mat p words n1 n2) n1 n2 := by
  have h3 := lemma_unpack_fields p o n1 n2 (by assumption)
  let x : Seq (Seq Int) := mat p words n1 n2
  let y : Seq (Seq Int) := unpack p o n1 n2
  have h5 : ∀ (i : Int), 0 ≤ i ∧ i < (n1 : Int) → Seq.index x i = Seq.index y i := by
    intro i h4
    have h7 : ∀ (j : Int), 0 ≤ j ∧ j < (n2 : Int) → Seq.index (Seq.index x i) j = Seq.index (Seq.index y i) j := by
      intro j h6
      have h8 := packing_lemma_index i j (n2 : Int) (n1 : Int) (by assumption) (by assumption)
      grind [vd, mat]
    have h9 : Seq.index x i = Seq.index y i := by (apply Seq.ext <;> grind [vd, mat])
    assumption
  have h10 : x = y := by (apply Seq.ext <;> grind [vd, mat])
  let d : Nat := p.log_q
  have h11 : d * n1 * n2 = d * (n1 * n2) := by
    grind
  have h12 := lemma_pack_of_unpack p o n1 n2 (by grind [mat])
  refine ⟨?_, ?_⟩
  · assumption
  · grind [mat]

theorem lemma_field_bound (d : Nat) (o : Seq u8) (e : Int) :
    (0 ≤ field d o e ∧ field d o e < (pow2 d : Int)) := by
  have h1 := lemma_field_bits d o e
  omega

theorem lemma_holds_transposed (p : Params) (bt o : Seq u8) (n : Nat)
    (h1 : n > 0)
    (h2 : 8 * Seq.len o = p.log_q * (n * 8))
    (h3 : ∀ (k i : Int), 0 ≤ k ∧ k < 8 ∧ 0 ≤ i ∧ i < (n : Int) → word bt (k * (n : Int) + i) = field p.log_q o (8 * i + k)) :
    mat p bt 8 n = transpose (unpack p o n 8) ∧
    (n = p.n → all_reduced p bt) := by
  have h4 : n = p.n → all_reduced p bt := by
    have h6 : ∀ (k i : Int), 0 ≤ k ∧ k < 8 ∧ 0 ≤ i ∧ i < (n : Int) → word bt (k * (n : Int) + i) < q p := by
      intro k i h5
      have h7 := lemma_field_bound p.log_q o (8 * i + k)
      grind [vd, all_reduced]
    grind [all_reduced]
  have h8 := lemma_unpack_fields p o n 8 (by assumption)
  let x : Seq (Seq Int) := mat p bt 8 n
  let y : Seq (Seq Int) := transpose (unpack p o n 8)
  have h10 : ∀ (k : Int), 0 ≤ k ∧ k < 8 → Seq.index x k = Seq.index y k := by
    intro k h9
    have h12 : ∀ (i : Int), 0 ≤ i ∧ i < (n : Int) → Seq.index (Seq.index x k) i = Seq.index (Seq.index y k) i := by
      intro i h11
      have h13 := lemma_field_bits p.log_q o (8 * i + k)
      have h14 := Div.mod_eq_of_lt ((asNat (field p.log_q o (8 * i + k)) : Nat) : Int) ((pow2 p.log_q : Nat) : Int) (by omega) (by exact_mod_cast (by grind [mat, transpose] : (asNat (field p.log_q o (8 * i + k))) < (pow2 p.log_q)))
      have h15 : word bt (k * (n : Int) + i) = field p.log_q o (8 * i + k) := by grind [mat, transpose]
      have h16 : i * 8 + k = 8 * i + k := by omega
      have hb : 0 ≤ field p.log_q o (8 * i + k) := h13.1.1
      rw [asNat_cast _ hb] at h14
      have hc : cols (unpack p o n 8) = 8 ∧ rows (unpack p o n 8) = n := by
        rw [h8]; simp only [cols, rows, matrix, Seq.len_new]
        rw [Seq.index_new _ _ (by omega) (by omega), Seq.len_new]; simp
      simp only [x, y, mat, transpose, hc.1, hc.2, matrix]
      rw [Seq.index_new _ _ (by omega) (by omega), Seq.index_new _ _ (by omega) (by omega),
        Seq.index_new _ _ (by omega) (by omega), Seq.index_new _ _ (by omega) (by omega), h8, matrix,
        Seq.index_new _ _ (by omega) (by omega), Seq.index_new _ _ (by omega) (by omega), h15]
      rw [show i * ((8 : Nat) : Int) + k = 8 * i + k by omega]; exact h14
    have h17 : Seq.index x k = Seq.index y k := by (apply Seq.ext <;> grind [vd, mat, transpose])
    assumption
  have h18 : x = y := by (apply Seq.ext <;> grind [vd, mat, transpose])
  refine ⟨?_, ?_⟩
  · assumption
  · assumption

theorem lemma_bit_u64 (x k : u64)
    (h1 : k.toNat < 64) :
    bit (x.toNat : Int) (k.toNat : Int) = ((x >>> k.toNat &&& 1#64).toNat : Int) := by
  have h2 := shiftRight_eq_div _ x k.toNat
  let y : u64 := x >>> k.toNat
  have h3 : (y &&& 1#64).toNat = y.toNat % 2 := by
    exact and1_64 y
  grind [vd]

theorem lemma_field16 (o : Seq u8) (e : Int) :
    field 16 o e = 256 * ((Seq.index o (2 * e)).toNat : Int) + ((Seq.index o (2 * e + 1)).toNat : Int) := by
  have ha := (Seq.index o (2 * e)).isLt
  have hb := (Seq.index o (2 * e + 1)).isLt
  refine lemma_field_is 16 o e _ (by rw [pow2_eq]; omega) fun k hk => ?_
  rw [packed_bit, bit_eq _ _ (by omega), bit_eq _ _ (by omega)]
  obtain ⟨h0, h1⟩ : 0 ≤ k ∧ k < 16 := by omega
  by_cases h : k < 8
  · rw [show (e * (16 : Nat) + k) / 8 = 2 * e by omega, show (e * (16 : Nat) + k) % 8 = k by omega]
    interval_cases k <;> simp <;> omega
  · rw [show (e * (16 : Nat) + k) / 8 = 2 * e + 1 by omega, show (e * (16 : Nat) + k) % 8 = k - 8 by omega]
    interval_cases k <;> simp <;> omega

theorem lemma_be64_bit (o : Seq u8) (a : Int) (s : u64)
    (h1 : s.toNat < 64) :
    packed_bit o (8 * a + (s.toNat : Int)) = ((be64_at o a >>> (asU 64 (63 - (s.toNat : Int))).toNat &&& 1#64).toNat : Int) := by
  obtain ⟨c, r, hc, hr, hs⟩ : ∃ c r : Nat, c < 8 ∧ r < 8 ∧ s.toNat = 8 * c + r :=
    ⟨s.toNat / 8, s.toNat % 8, by omega, by omega, by omega⟩
  rw [and1_64, shr_toNat, asU64_toNat' _ (63 - (8 * c + r)) (by omega) (by omega), be64_toNat, packed_bit,
    bit_eq _ _ (by omega), show (8 * a + s.toNat) / 8 = a + c by omega, show (8 * a + s.toNat) % 8 = r by omega]
  have := (Seq.index o a).isLt; have := (Seq.index o (a + 1)).isLt; have := (Seq.index o (a + 2)).isLt
  have := (Seq.index o (a + 3)).isLt; have := (Seq.index o (a + 4)).isLt; have := (Seq.index o (a + 5)).isLt
  have := (Seq.index o (a + 6)).isLt; have := (Seq.index o (a + 7)).isLt
  clear hs h1
  interval_cases c <;> interval_cases r <;> simp <;> omega

theorem lemma_field15 (o : Seq u8) (e a : Int) (shift : u64)
    (h1 : shift.toNat ≤ 49)
    (h2 : 15 * e = 8 * a + 49 - (shift.toNat : Int)) :
    field 15 o e = ((be64_at o a >>> shift.toNat &&& 0x7fff#64).toNat : Int) := by
  let w : u64 := be64_at o a
  let v : u64 := w >>> shift.toNat &&& 0x7fff#64
  have h3 := pow2_values
  have h4 : v.toNat < 32768 := by
    have h5 : v = w >>> shift.toNat &&& 0x7fff#64 := by grind
    rw [h5, and15_64]; omega
  have h7 : ∀ (k : Int), 0 ≤ k ∧ k < 15 → bit (v.toNat : Int) ((15 : Int) - 1 - k) = packed_bit o (e * 15 + k) := by
    intro k h6
    let j : u64 := asU 64 (14 - k)
    let s : u64 := asU 64 (49 - (shift.toNat : Int) + k)
    let t : u64 := asU 64 (63 - (s.toNat : Int))
    have h8 := lemma_bit_u64 v j (by grind)
    have h9 := lemma_be64_bit o a s (by grind)
    have h10 : e * 15 + k = 8 * a + (s.toNat : Int) := by grind
    have h11 : v >>> j.toNat &&& 1#64 = w >>> t.toNat &&& 1#64 := by
      have h12 : v = w >>> shift.toNat &&& 0x7fff#64 := by grind
      have h13 : j.toNat < 15 := by grind
      have h14 : shift.toNat ≤ 49 := by assumption
      have h15 : (t.toNat : Int) = (shift.toNat : Int) + (j.toNat : Int) := by grind
      apply shr_and1_eq
      rw [h12, BitVec.getLsbD_and, mask_bit 0x7fff#64 15 rfl, BitVec.getLsbD_ushiftRight, show t.toNat = shift.toNat + j.toNat by omega]
      simp [h13]
    grind
  have h16 := lemma_field_is 15 o e (v.toNat : Int) (by omega) (by assumption)
  assumption

theorem lemma_group15 (o : Seq u8) (g : Int) (high low : u64)
    (h1 : high = be64_at o (15 * g) >>> 4)
    (h2 : low = be64_at o (15 * g + 7) &&& 0xfffffffffffffff#64) :
    (∀ (l : Int), 0 ≤ l ∧ l < 4 → ((part15 high l).toNat : Int) = field 15 o (8 * g + l)) ∧
    (∀ (l : Int), 0 ≤ l ∧ l < 4 → ((part15 low l).toNat : Int) = field 15 o (8 * g + 4 + l)) := by
  let x : u64 := be64_at o (15 * g)
  let y : u64 := be64_at o (15 * g + 7)
  have h4 : ∀ (l : Int), 0 ≤ l ∧ l < 4 → ((part15 high l).toNat : Int) = field 15 o (8 * g + l) := by
    intro l h3
    let s : u64 := asU 64 (45 - 15 * l)
    let t : u64 := asU 64 (49 - 15 * l)
    have h5 := lemma_field15 o (8 * g + l) (15 * g) t (by grind) (by grind)
    have h6 : high >>> s.toNat &&& 0x7fff#64 = x >>> t.toNat &&& 0x7fff#64 := by
      have h7 : high = x >>> 4 := by assumption
      have h8 : s.toNat ≤ 45 := by grind
      have h9 : (t.toNat : Int) = (s.toNat : Int) + 4 := by grind
      rw [h7, show t.toNat = 4 + s.toNat by omega, BitVec.shiftRight_add]
    grind [vd]
  have h11 : ∀ (l : Int), 0 ≤ l ∧ l < 4 → ((part15 low l).toNat : Int) = field 15 o (8 * g + 4 + l) := by
    intro l h10
    let s : u64 := asU 64 (45 - 15 * l)
    have h12 := lemma_field15 o (8 * g + 4 + l) (15 * g + 7) s (by grind) (by grind)
    have h13 : low >>> s.toNat &&& 0x7fff#64 = y >>> s.toNat &&& 0x7fff#64 := by
      have h14 : low = y &&& 0xfffffffffffffff#64 := by assumption
      have h15 : s.toNat ≤ 45 := by grind
      refine and_mask_eq _ 15 rfl fun i hi => ?_
      rw [h14, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_and, mask_bit 0xfffffffffffffff#64 60 rfl]
      simp [show s.toNat + i < 60 by omega]
    grind [vd]
  refine ⟨?_, ?_⟩
  · assumption
  · assumption

theorem lemma_earlier_groups15 (before after : Seq u8) (g : Int)
    (h1 : ∀ (j : Int), 0 ≤ j ∧ j < 15 * g → Seq.index after j = Seq.index before j) :
    (∀ (e : Int), 0 ≤ e ∧ e < 8 * g → field 15 after e = field 15 before e) := by
  have h3 : ∀ (e : Int), 0 ≤ e ∧ e < 8 * g → field 15 after e = field 15 before e := by
    intro e h2
    let h : Int := e / 8
    let l : Int := e % 8
    let x : u64 := be64_at before (15 * h) >>> 4
    let y : u64 := be64_at before (15 * h + 7) &&& 0xfffffffffffffff#64
    have h4 : be64_at after (15 * h) = be64_at before (15 * h) := by grind [vd]
    have h5 : be64_at after (15 * h + 7) = be64_at before (15 * h + 7) := by grind [vd]
    have h6 := lemma_group15 before h x y (by grind) (by grind)
    have h7 := lemma_group15 after h x y (by grind) (by grind)
    by_cases h8 : l < 4
    · have h9 : ((part15 x l).toNat : Int) = field 15 before (8 * h + l) := by grind
      grind
    · have h10 : ((part15 y (l - 4)).toNat : Int) = field 15 before (8 * h + 4 + (l - 4)) := by grind
      grind
  assumption

theorem lemma_swapped (p : Params) (words o : Seq u8) (count : Int)
    (h1 : p.log_q = 16)
    (h2 : ∀ (i : Int), 0 ≤ i ∧ i < count → word words i = 256 * ((Seq.index o (2 * i)).toNat : Int) + ((Seq.index o (2 * i + 1)).toNat : Int)) :
    holds_fields p words o count := by
  have h3 := pow2_values
  have h5 : ∀ (e : Int), 0 ≤ e ∧ e < count → mod (word words e) (q p) = field p.log_q o e := by
    intro e h4
    have h6 := lemma_field16 o e
    have h7 : q p = 65536 ∧ 0 ≤ word words e ∧ word words e < 65536 := by 
      have := (Seq.index words (2 * e)).isLt; have := (Seq.index words (2 * e + 1)).isLt
      refine ⟨by rw [q, h1, pow2_eq]; rfl, ?_, ?_⟩ <;> (unfold word; omega)
    grind
  assumption

theorem lemma_quarters (m : Seq u8) (i : Int) :
    (∀ (l : Int), 0 ≤ l ∧ l < 4 → ((quarter (le64_at m (2 * i)) l).toNat : Int) = word m (i + l)) := by
  intro l hl
  have h := le64_toNat m (2 * i)
  have := (Seq.index m (2 * i)).isLt; have := (Seq.index m (2 * i + 1)).isLt; have := (Seq.index m (2 * i + 2)).isLt
  have := (Seq.index m (2 * i + 3)).isLt; have := (Seq.index m (2 * i + 4)).isLt; have := (Seq.index m (2 * i + 5)).isLt
  have := (Seq.index m (2 * i + 6)).isLt; have := (Seq.index m (2 * i + 7)).isLt
  rw [quarter, and16_64, shr_toNat, asU64_toNat' _ (16 * l.toNat) (by omega) (by omega), word]
  obtain rfl | rfl | rfl | rfl : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by omega
  · rw [show 2 * (i + 0) = 2 * i by omega]; simp only [Int.reduceToNat]; omega
  · rw [show 2 * (i + 1) + 1 = 2 * i + 3 by omega, show 2 * (i + 1) = 2 * i + 2 by omega]; simp only [Int.reduceToNat]; omega
  · rw [show 2 * (i + 2) + 1 = 2 * i + 5 by omega, show 2 * (i + 2) = 2 * i + 4 by omega]; simp only [Int.reduceToNat]; omega
  · rw [show 2 * (i + 3) + 1 = 2 * i + 7 by omega, show 2 * (i + 3) = 2 * i + 6 by omega]; simp only [Int.reduceToNat]; omega

theorem lemma_group16 (o : Seq u8) (e : Int) (x r : u64)
    (h1 : x = le64_at o (2 * e))
    (h2 : ∀ (l : Int), 0 ≤ l ∧ l < 4 → ((quarter r l).toNat : Int) = 256 * (((quarter x l).toNat % 256 : Nat) : Int) + (((quarter x l).toNat / 256 : Nat) : Int)) :
    (∀ (l : Int), 0 ≤ l ∧ l < 4 → ((quarter r l).toNat : Int) = field 16 o (e + l)) := by
  have h3 := lemma_quarters o e
  have h5 : ∀ (l : Int), 0 ≤ l ∧ l < 4 → ((quarter r l).toNat : Int) = field 16 o (e + l) := by
    intro l h4
    have h6 := lemma_field16 o (e + l)
    let a : Int := ((Seq.index o (2 * (e + l))).toNat : Int)
    let b : Int := ((Seq.index o (2 * (e + l) + 1)).toNat : Int)
    have h7 : ((quarter x l).toNat : Int) = word o (e + l) := by grind
    have h8 := Div.div_mod_unique (a + 256 * b) 256 b a (by grind) (by omega) (by omega)
    grind [vd]
  assumption

theorem lemma_stored (before after : Seq u8) (i : Int) (v : u64)
    (h1 : 0 ≤ i)
    (h2 : 2 * i + 8 ≤ (Seq.len before : Int))
    (h3 : Seq.len after = Seq.len before)
    (h4 : ∀ (j : Int), 2 * i ≤ j ∧ j < 2 * i + 8 → Seq.index after j = asU 8 ((v >>> (asU 64 (8 * (j - 2 * i))).toNat &&& 0xff#64).toNat : Int))
    (h5 : ∀ (j : Int), 0 ≤ j ∧ j < (Seq.len before : Int) ∧ ¬(2 * i ≤ j ∧ j < 2 * i + 8) → Seq.index after j = Seq.index before j) :
    (∀ (e : Int), i ≤ e ∧ e < i + 4 → word after e = ((quarter v (e - i)).toNat : Int)) ∧
    (∀ (e : Int), 0 ≤ e ∧ 2 * e + 2 ≤ (Seq.len before : Int) ∧ ¬(i ≤ e ∧ e < i + 4) → word after e = word before e) := by
  have h7 : ∀ (e : Int), i ≤ e ∧ e < i + 4 → word after e = ((quarter v (e - i)).toNat : Int) := by
    intro e h6
    let s : u64 := asU 64 (16 * (e - i))
    let t : u64 := asU 64 ((s.toNat : Int) + 8)
    let x : u64 := v >>> s.toNat &&& 0xff#64
    let y : u64 := v >>> t.toNat &&& 0xff#64
    have h8 : (x.toNat < 256 ∧ y.toNat < 256 ∧ ((v >>> s.toNat &&& 0xffff#64).toNat : Int) = (x.toNat : Int) + 256 * (y.toNat : Int)) := by
      have h9 : s.toNat ≤ 48 := by grind
      have h10 : (t.toNat : Int) = (s.toNat : Int) + 8 := by grind
      have h11 : x = v >>> s.toNat &&& 0xff#64 := by grind
      have h12 : y = v >>> t.toNat &&& 0xff#64 := by grind
      rw [h11, h12, and8_64, and8_64, and16_64, shr_toNat, shr_toNat, show t.toNat = s.toNat + 8 by omega, Nat.pow_add,
        ← Nat.div_div_eq_div_mul]
      omega
    have h13 : Seq.index after (2 * e) = asU 8 (x.toNat : Int) ∧ Seq.index after (2 * e + 1) = asU 8 (y.toNat : Int) := by grind
    grind [vd]
  refine ⟨?_, ?_⟩
  · assumption
  · grind [vd]

theorem lemma_width (set : ParamSet) (count : Nat) :
    (params set).log_q * count = (if set.level = .N640 then 15 * count else 16 * count : Nat) := by
  let d : Nat := (params set).log_q
  have h1 : ((d = 15 → d * count = 15 * count) ∧ (d = 16 → d * count = 16 * count)) := by
    grind
  (simp only [vdef] at *; grind)

theorem lemma_transpose4 (a b c d t0 t1 t2 t3 : u64)
    (h1 : t0 = a &&& 0xffff0000ffff#64 ||| (b &&& 0xffff0000ffff#64) <<< 16)
    (h2 : t1 = a >>> 16 &&& 0xffff0000ffff#64 ||| b &&& ~~~0xffff0000ffff#64)
    (h3 : t2 = c &&& 0xffff0000ffff#64 ||| (d &&& 0xffff0000ffff#64) <<< 16)
    (h4 : t3 = c >>> 16 &&& 0xffff0000ffff#64 ||| d &&& ~~~0xffff0000ffff#64) :
    is_column (t0 &&& 0xffffffff#64 ||| t2 <<< 32) a b c d 0 ∧
    is_column (t1 &&& 0xffffffff#64 ||| t3 <<< 32) a b c d 1 ∧
    is_column (t0 >>> 32 ||| t2 &&& 0xffffffff00000000#64) a b c d 2 ∧
    is_column (t1 >>> 32 ||| t3 &&& 0xffffffff00000000#64) a b c d 3 := by
  let r0 : u64 := t0 &&& 0xffffffff#64 ||| t2 <<< 32
  have h5 : (r0 >>> 0 &&& 0xffff#64 = a >>> 0 &&& 0xffff#64 ∧ r0 >>> 16 &&& 0xffff#64 = b >>> 0 &&& 0xffff#64 ∧ r0 >>> 32 &&& 0xffff#64 = c >>> 0 &&& 0xffff#64 ∧ r0 >>> 48 &&& 0xffff#64 = d >>> 0 &&& 0xffff#64) := by
    have h6 : t0 = a &&& 0xffff0000ffff#64 ||| (b &&& 0xffff0000ffff#64) <<< 16 := by assumption
    have h7 : t2 = c &&& 0xffff0000ffff#64 ||| (d &&& 0xffff0000ffff#64) <<< 16 := by assumption
    have h8 : r0 = t0 &&& 0xffffffff#64 ||| t2 <<< 32 := by grind
    rw [h8, h6, h7]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> low_bits 16
  let r1 : u64 := t1 &&& 0xffffffff#64 ||| t3 <<< 32
  have h9 : (r1 >>> 0 &&& 0xffff#64 = a >>> 16 &&& 0xffff#64 ∧ r1 >>> 16 &&& 0xffff#64 = b >>> 16 &&& 0xffff#64 ∧ r1 >>> 32 &&& 0xffff#64 = c >>> 16 &&& 0xffff#64 ∧ r1 >>> 48 &&& 0xffff#64 = d >>> 16 &&& 0xffff#64) := by
    have h10 : t1 = a >>> 16 &&& 0xffff0000ffff#64 ||| b &&& ~~~0xffff0000ffff#64 := by assumption
    have h11 : t3 = c >>> 16 &&& 0xffff0000ffff#64 ||| d &&& ~~~0xffff0000ffff#64 := by assumption
    have h12 : r1 = t1 &&& 0xffffffff#64 ||| t3 <<< 32 := by grind
    rw [h12, h10, h11]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> low_bits 16
  let r2 : u64 := t0 >>> 32 ||| t2 &&& 0xffffffff00000000#64
  have h13 : (r2 >>> 0 &&& 0xffff#64 = a >>> 32 &&& 0xffff#64 ∧ r2 >>> 16 &&& 0xffff#64 = b >>> 32 &&& 0xffff#64 ∧ r2 >>> 32 &&& 0xffff#64 = c >>> 32 &&& 0xffff#64 ∧ r2 >>> 48 &&& 0xffff#64 = d >>> 32 &&& 0xffff#64) := by
    have h14 : t0 = a &&& 0xffff0000ffff#64 ||| (b &&& 0xffff0000ffff#64) <<< 16 := by assumption
    have h15 : t2 = c &&& 0xffff0000ffff#64 ||| (d &&& 0xffff0000ffff#64) <<< 16 := by assumption
    have h16 : r2 = t0 >>> 32 ||| t2 &&& 0xffffffff00000000#64 := by grind
    rw [h16, h14, h15]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> low_bits 16
  let r3 : u64 := t1 >>> 32 ||| t3 &&& 0xffffffff00000000#64
  have h17 : (r3 >>> 0 &&& 0xffff#64 = a >>> 48 &&& 0xffff#64 ∧ r3 >>> 16 &&& 0xffff#64 = b >>> 48 &&& 0xffff#64 ∧ r3 >>> 32 &&& 0xffff#64 = c >>> 48 &&& 0xffff#64 ∧ r3 >>> 48 &&& 0xffff#64 = d >>> 48 &&& 0xffff#64) := by
    have h18 : t1 = a >>> 16 &&& 0xffff0000ffff#64 ||| b &&& ~~~0xffff0000ffff#64 := by assumption
    have h19 : t3 = c >>> 16 &&& 0xffff0000ffff#64 ||| d &&& ~~~0xffff0000ffff#64 := by assumption
    have h20 : r3 = t1 >>> 32 ||| t3 &&& 0xffffffff00000000#64 := by grind
    rw [h20, h18, h19]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> low_bits 16
  refine ⟨?_, ?_, ?_, ?_⟩
  · assumption
  · assumption
  · assumption
  · assumption

theorem packing_lemma_field_window (d : Nat) (o w : Seq u8) (at_ base e : Int)
    (h1 : 0 ≤ at_)
    (h2 : at_ + (Seq.len w : Int) ≤ (Seq.len o : Int))
    (h3 : w = Seq.subrange o at_ (at_ + (Seq.len w : Int)))
    (h4 : 8 * at_ = base * (d : Int))
    (h5 : 0 ≤ e * (d : Int))
    (h6 : e * (d : Int) + (d : Int) ≤ ((8 * Seq.len w : Nat) : Int)) :
    field d w e = field d o (base + e) := by
  have h7 := lemma_field_bits d w e
  have h8 : (base + e) * (d : Int) = base * (d : Int) + e * (d : Int) := by
    grind
  have h10 : ∀ (k : Int), 0 ≤ k ∧ k < (d : Int) → bit (field d w e) ((d : Int) - 1 - k) = packed_bit o ((base + e) * (d : Int) + k) := by
    intro k h9
    let t : Int := e * (d : Int) + k
    have h11 : bit (field d w e) ((d : Int) - 1 - k) = packed_bit w (e * (d : Int) + k) := by grind
    have h12 : (8 * at_ + t) / 8 = at_ + t / 8 ∧ (8 * at_ + t) % 8 = t % 8 := by omega
    have hw : Seq.index w (t / 8) = Seq.index o (t / 8 + at_) := by
      conv_lhs => rw [h3]
      exact Seq.index_subrange o h1 (by omega) h2 (by omega) (by omega)
    rw [h11, show (base + e) * (d : Int) + k = 8 * at_ + t by omega, packed_bit, packed_bit, h12.1, h12.2, hw,
      Int.add_comm at_]
  have h13 := lemma_field_is d o (base + e) (field d w e) (by omega) (by assumption)
  omega

theorem lemma_column (d : Nat) (o w : Seq u8) (i : Int) (r a b c e : u64) (l k : Int)
    (h1 : d = 15 ∨ d = 16)
    (h2 : 0 ≤ i)
    (h3 : 0 ≤ k ∧ k < 8)
    (h4 : ((4 * d : Nat) : Int) * i + ((4 * d : Nat) : Int) ≤ (Seq.len o : Int))
    (h5 : w = Seq.subrange o (((4 * d : Nat) : Int) * i) (((4 * d : Nat) : Int) * i + ((4 * d : Nat) : Int)))
    (h6 : is_column r a b c e l)
    (h7 : ((quarter a l).toNat : Int) = field d w k)
    (h8 : ((quarter b l).toNat : Int) = field d w (8 + k))
    (h9 : ((quarter c l).toNat : Int) = field d w (16 + k))
    (h10 : ((quarter e l).toNat : Int) = field d w (24 + k)) :
    (∀ (t : Int), 0 ≤ t ∧ t < 4 → ((quarter r t).toNat : Int) = field d o (8 * (4 * i + t) + k)) := by
  let at_ : Int := ((4 * d : Nat) : Int) * i
  have h12 : ∀ (t : Int), 0 ≤ t ∧ t < 4 → ((quarter r t).toNat : Int) = field d o (8 * (4 * i + t) + k) := by
    intro t h11
    let x : Int := 8 * t + k
    have h13 : (0 ≤ at_ ∧ 8 * at_ = 32 * i * (d : Int) ∧ 0 ≤ x * (d : Int) ∧ x * (d : Int) + (d : Int) ≤ ((32 * d : Nat) : Int)) := by
      have h14 : at_ = ((4 * d : Nat) : Int) * i := by omega
      have h15 : 0 ≤ i := by assumption
      have h16 : 0 ≤ x ∧ x < 32 := by omega
      grind
    have h17 := packing_lemma_field_window d o w at_ (32 * i) x (by omega) (by grind) (by grind) (by omega) (by omega) (by grind)
    have h18 : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by omega
    grind [vd]
  assumption

theorem lemma_column_stored (before after : Seq u8) (d : Nat) (o : Seq u8) (k i : Int) (v : u64)
    (h1 : 0 ≤ i)
    (h2 : 2 * i + 8 ≤ (Seq.len before : Int))
    (h3 : Seq.len after = Seq.len before)
    (h4 : ∀ (j : Int), 2 * i ≤ j ∧ j < 2 * i + 8 → Seq.index after j = asU 8 ((v >>> (asU 64 (8 * (j - 2 * i))).toNat &&& 0xff#64).toNat : Int))
    (h5 : ∀ (j : Int), 0 ≤ j ∧ j < (Seq.len before : Int) ∧ ¬(2 * i ≤ j ∧ j < 2 * i + 8) → Seq.index after j = Seq.index before j)
    (h6 : is_column_upto before d o k i)
    (h7 : ∀ (l : Int), 0 ≤ l ∧ l < 4 → ((quarter v l).toNat : Int) = field d o (8 * (i + l) + k)) :
    is_column_upto after d o k (i + 4) := by
  have h8 := lemma_stored before after i v (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
  have h10 : ∀ (j : Int), 0 ≤ j ∧ j < i + 4 → word after j = field d o (8 * j + k) := by
    intro j h9
    by_cases h11 : j < i
    · have h12 : word before j = field d o (8 * j + k) := by grind [is_column_upto]
      grind [is_column_upto]
    · have h13 : ((quarter v (j - i)).toNat : Int) = field d o (8 * (i + (j - i)) + k) := by grind [is_column_upto]
      grind [is_column_upto]
  assumption

theorem lemma_columns (p : Params) (bt o : Seq u8) (n : Nat) (rows : Seq (Seq u8))
    (h1 : n > 0)
    (h2 : 8 * Seq.len o = p.log_q * (n * 8))
    (h3 : Seq.len rows = 8)
    (h4 : bt = Seq.add (Seq.index rows 0) (Seq.add (Seq.index rows 1) (Seq.add (Seq.index rows 2) (Seq.add (Seq.index rows 3) (Seq.add (Seq.index rows 4) (Seq.add (Seq.index rows 5) (Seq.add (Seq.index rows 6) (Seq.index rows 7))))))))
    (h5 : ∀ (k : Int), 0 ≤ k ∧ k < 8 → Seq.len (Seq.index rows k) = 2 * n ∧ is_column_upto (Seq.index rows k) p.log_q o k (n : Int)) :
    mat p bt 8 n = transpose (unpack p o n 8) ∧
    (n = p.n → all_reduced p bt) := by
  have h7 : ∀ (k i : Int), 0 ≤ k ∧ k < 8 ∧ 0 ≤ i ∧ i < (n : Int) → word bt (k * (n : Int) + i) = field p.log_q o (8 * i + k) := by
    intro k i h6
    let row : Seq u8 := Seq.index rows k
    have h8 : word row i = field p.log_q o (8 * i + k) := by
      grind [is_column_upto]
    have h9 : Seq.len (Seq.index rows 0) = 2 * n ∧ Seq.len (Seq.index rows 1) = 2 * n ∧ Seq.len (Seq.index rows 2) = 2 * n ∧ Seq.len (Seq.index rows 3) = 2 * n := by grind
    have h10 : Seq.len (Seq.index rows 4) = 2 * n ∧ Seq.len (Seq.index rows 5) = 2 * n ∧ Seq.len (Seq.index rows 6) = 2 * n ∧ Seq.len (Seq.index rows 7) = 2 * n := by grind
    by_cases h11 : k = 0
    · have h12 : k * (n : Int) = ((0 * n : Nat) : Int) := by grind
      grind [vd]
    · by_cases h13 : k = 1
      · have h14 : k * (n : Int) = ((1 * n : Nat) : Int) := by grind
        grind (splits := 30) (ematch := 10) (gen := 12) [vd]
      · by_cases h15 : k = 2
        · have h16 : k * (n : Int) = ((2 * n : Nat) : Int) := by grind
          grind (splits := 30) (ematch := 10) (gen := 12) [vd]
        · by_cases h17 : k = 3
          · have h18 : k * (n : Int) = ((3 * n : Nat) : Int) := by grind
            grind [vd]
          · by_cases h19 : k = 4
            · have h20 : k * (n : Int) = ((4 * n : Nat) : Int) := by grind
              grind [vd]
            · by_cases h21 : k = 5
              · have h22 : k * (n : Int) = ((5 * n : Nat) : Int) := by grind
                grind (splits := 30) (ematch := 10) (gen := 12) [vd]
              · by_cases h23 : k = 6
                · have h24 : k * (n : Int) = ((6 * n : Nat) : Int) := by grind
                  grind [vd]
                · have h25 : k * (n : Int) = ((7 * n : Nat) : Int) := by grind
                  grind (splits := 30) (ematch := 10) (gen := 12) [vd]
  have h26 := lemma_holds_transposed p bt o n (by assumption) (by assumption) (by assumption)
  refine ⟨?_, ?_⟩
  · grind
  · grind

theorem reversed_parts (x : u64) :
    reversed x >>> 0 &&& 0xff#64 = x >>> 56 &&& 0xff#64 ∧ reversed x >>> 8 &&& 0xff#64 = x >>> 48 &&& 0xff#64 ∧
    reversed x >>> 16 &&& 0xff#64 = x >>> 40 &&& 0xff#64 ∧ reversed x >>> 24 &&& 0xff#64 = x >>> 32 &&& 0xff#64 ∧
    reversed x >>> 32 &&& 0xff#64 = x >>> 24 &&& 0xff#64 ∧ reversed x >>> 40 &&& 0xff#64 = x >>> 16 &&& 0xff#64 ∧
    reversed x >>> 48 &&& 0xff#64 = x >>> 8 &&& 0xff#64 ∧ reversed x >>> 56 &&& 0xff#64 = x >>> 0 &&& 0xff#64 := by
  unfold reversed
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> low_bits 8

theorem lemma_reversed_bytes (x : u64) :
    (∀ (k : Int), 0 ≤ k ∧ k < 8 → asU 8 ((reversed x >>> (asU 64 (8 * k)).toNat &&& 0xff#64).toNat : Int) = be64_byte x k) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := reversed_parts x
  have h8 : x >>> 56 &&& 0xff#64 = x >>> 56 := by
    apply BitVec.eq_of_toNat_eq; have := x.isLt; rw [and8_64, shr_toNat]; omega
  rw [h8] at h0
  rw [BitVec.ushiftRight_zero x] at h7
  intro k hk
  rw [asU64_toNat' _ (8 * k.toNat) (by omega) (by omega)]
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl :
    k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  all_goals simp only [Int.reduceToNat, Nat.reduceMul, be64_byte, Int.reduceEq, ↓reduceIte]
  · rw [h0]
  · rw [h1]
  · rw [h2]
  · rw [h3]
  · rw [h4]
  · rw [h5]
  · rw [h6]
  · rw [h7]

theorem le64_digits (m : Seq u8) (a : Int) :
    (le64_at m a).toNat / 2 ^ 56 % 256 = (Seq.index m (a + 7)).toNat ∧
    (le64_at m a).toNat / 2 ^ 48 % 256 = (Seq.index m (a + 6)).toNat ∧
    (le64_at m a).toNat / 2 ^ 40 % 256 = (Seq.index m (a + 5)).toNat ∧
    (le64_at m a).toNat / 2 ^ 32 % 256 = (Seq.index m (a + 4)).toNat ∧
    (le64_at m a).toNat / 2 ^ 24 % 256 = (Seq.index m (a + 3)).toNat ∧
    (le64_at m a).toNat / 2 ^ 16 % 256 = (Seq.index m (a + 2)).toNat ∧
    (le64_at m a).toNat / 2 ^ 8 % 256 = (Seq.index m (a + 1)).toNat ∧
    (le64_at m a).toNat / 2 ^ 0 % 256 = (Seq.index m a).toNat := by
  have := (Seq.index m a).isLt; have := (Seq.index m (a + 1)).isLt; have := (Seq.index m (a + 2)).isLt
  have := (Seq.index m (a + 3)).isLt; have := (Seq.index m (a + 4)).isLt; have := (Seq.index m (a + 5)).isLt
  have := (Seq.index m (a + 6)).isLt; have := (Seq.index m (a + 7)).isLt
  rw [le64_toNat]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem lemma_reversed_load (m : Seq u8) (a : Int) :
    reversed (le64_at m a) = be64_at m a := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := reversed_parts (le64_at m a)
  obtain ⟨d0, d1, d2, d3, d4, d5, d6, d7⟩ := le64_digits m a
  apply BitVec.eq_of_toNat_eq
  replace h0 := congrArg BitVec.toNat h0; replace h1 := congrArg BitVec.toNat h1
  replace h2 := congrArg BitVec.toNat h2; replace h3 := congrArg BitVec.toNat h3
  replace h4 := congrArg BitVec.toNat h4; replace h5 := congrArg BitVec.toNat h5
  replace h6 := congrArg BitVec.toNat h6; replace h7 := congrArg BitVec.toNat h7
  simp only [and8_64, shr_toNat, d0, d1, d2, d3, d4, d5, d6, d7] at h0 h1 h2 h3 h4 h5 h6 h7
  have := (reversed (le64_at m a)).isLt
  clear d0 d1 d2 d3 d4 d5 d6 d7
  rw [be64_toNat]; omega

end FrodoAsm.Verus.Kem
