import Refine.RimeEarned.Proof.Base
import Fips204.Proof.Forms
/-! # Digits in groups, as numbers -/
noncomputable section
namespace Refine.RimeEarned.Packing
open RimeCapped
open Classical Rust Fips204

/-! ## Bits, bytes and numbers -/
theorem bti_cons (b : Bool) (y : List Bool) : bitsToInteger (b :: y) = 2 * bitsToInteger y + b.toNat := by rewrite [Fips204.bitsToInteger_fun]; rfl
theorem bti_append (a b : List Bool) : bitsToInteger (a ++ b) = bitsToInteger a + 2 ^ a.length * bitsToInteger b := by
  induction a with
  | nil => simp [bitsToInteger]
  | cons x a ih => rw [List.cons_append, bti_cons, bti_cons, ih, List.length_cons, pow_succ]; ring
theorem bti_lt (a : List Bool) : bitsToInteger a < 2 ^ a.length := by
  induction a with
  | nil => simp [bitsToInteger]
  | cons x a ih => rw [bti_cons, List.length_cons, pow_succ]; have := Bool.toNat_le x; omega
theorem itb_length (x w : ℕ) : (integerToBits x w).length = w := by simp [integerToBits]
theorem bti_itb (x w : ℕ) : bitsToInteger (integerToBits x w) = x % 2 ^ w := by
  induction w with
  | zero => simp [integerToBits, bitsToInteger, Nat.mod_one]
  | succ w ih =>
    have : integerToBits x (w + 1) = integerToBits x w ++ [decide (x / 2 ^ w % 2 = 1)] := by simp [integerToBits, List.range_succ]
    rw [this, bti_append, ih, itb_length, Nat.mod_pow_succ]
    congr 2
    rcases Nat.mod_two_eq_zero_or_one (x / 2 ^ w) with h | h <;> simp [h, bitsToInteger]
theorem bti_part (y : List Bool) (i n : ℕ) : bitsToInteger (part y i n) = bitsToInteger y / 2 ^ i % 2 ^ n := by
  have d : bitsToInteger (y.drop i) = bitsToInteger y / 2 ^ i := by
    by_cases h : i ≤ y.length
    · conv_rhs => rw [← List.take_append_drop i y, bti_append, List.length_take_of_le h]
      have := bti_lt (y.take i)
      rw [List.length_take_of_le h] at this
      rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt this, zero_add]
    · rw [List.drop_of_length_le (by omega), Nat.div_eq_of_lt ((bti_lt y).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))]
      rewrite [Fips204.bitsToInteger_fun]; rfl
  rw [part, ← d]
  generalize y.drop i = z
  by_cases h : n ≤ z.length
  · conv_rhs => rw [← List.take_append_drop n z, bti_append, List.length_take_of_le h]
    have := bti_lt (z.take n)
    rw [List.length_take_of_le h] at this
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt this]
  · rw [List.take_of_length_le (by omega), Nat.mod_eq_of_lt ((bti_lt z).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))]
theorem pow256 (k : ℕ) : 256 ^ k = 2 ^ (8 * k) := by rw [pow_mul]; norm_num
theorem btb_eq (y : List Bool) : bitsToBytes y = le ((y.length + 7) / 8) (bitsToInteger y) := by
  (rewrite [bitsToBytes_fun]; beta_reduce; unfold le)
  refine List.map_congr_left fun j _ => Fin.ext ?_
  simp only [Fin.ofNat, bti_part, pow256]
  norm_num
theorem le_number (x : Bytes) : le x.length (number x) = x := by
  induction x with
  | nil => rfl
  | cons a x ih =>
    have := a.isLt
    rw [List.length_cons, le_succ, number_cons, Nat.add_mul_div_left _ _ (by norm_num), Nat.div_eq_of_lt this, zero_add, ih]
    congr 1; exact Fin.ext (by simp [Fin.ofNat])
theorem le_snoc (n k : ℕ) : le (n + 1) k = le n k ++ [Fin.ofNat 256 (k / 256 ^ n)] := by simp [le, List.range_succ]
theorem le_congr {n a b : ℕ} (h : a % 256 ^ n = b % 256 ^ n) : le n a = le n b := by
  rw [← le_number (le n a), ← le_number (le n b), number_le, number_le, h, le_length, le_length]
theorem number_take (x : Bytes) (k : ℕ) (h : k < x.length) :
    number x % 256 ^ (k + 1) = number x % 256 ^ k + 256 ^ k * (x[k]).val := by
  rw [Nat.mod_pow_succ]
  congr 2
  have : (le x.length (number x))[k]'(by simpa) = x[k] := by simp only [le_number]
  rw [← this]; simp [le, Fin.ofNat]

/-! ## Digits -/
def split (M s x : ℕ) : List ℕ := (List.range s).map fun i => x / M ^ i % M
theorem ofDigits_split (M s x : ℕ) : Nat.ofDigits M (split M s x) = x % M ^ s := by
  induction s with
  | zero => simp [split, Nat.mod_one]
  | succ s ih =>
    unfold split at *
    rw [List.range_succ, List.map_append, Nat.ofDigits_append, ih, Nat.mod_pow_succ]; simp
theorem ofDigits_lt {M : ℕ} (l : List ℕ) (h : ∀ x ∈ l, x < M) : Nat.ofDigits M l < M ^ l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have h1 := ih fun x hx => h x (.tail _ hx)
    have h2 := h a (.head _)
    rw [Nat.ofDigits_cons, List.length_cons, pow_succ']; nlinarith
theorem split_ofDigits {M : ℕ} (l : List ℕ) (h : ∀ x ∈ l, x < M) : split M l.length (Nat.ofDigits M l) = l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have h2 := h a (.head _)
    unfold split at *
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map, Nat.ofDigits_cons]
    congr 1
    · simp [Nat.mod_eq_of_lt h2]
    · conv_rhs => rw [← ih fun x hx => h x (.tail _ hx)]
      refine List.map_congr_left fun i _ => ?_
      simp only [Function.comp, Nat.succ_eq_add_one, pow_succ', ← Nat.div_div_eq_div_mul]
      rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt h2, zero_add]
theorem le_bits (M s : ℕ) : M ^ s ≤ 2 ^ bits M s := by have := Nat.lt_size_self (M ^ s - 1); unfold bits; omega
theorem bits_zero (M : ℕ) : bits M 0 = 0 := by simp [bits]
theorem bits_le {M s : ℕ} (h : M ^ s ≤ 2 ^ 64) (hM : 0 < M) : bits M s ≤ 64 := by
  have : 0 < M ^ s := by positivity
  exact Nat.size_le.2 (by omega)

/-! ## Groups -/
variable (M n : ℕ)
/-- The number of groups, the size of group a, and the place of its first bit. -/
def count : ℕ := (n + group M - 1) / group M
def size (a : ℕ) : ℕ := min (group M) (n - group M * a)
def off : ℕ → ℕ | 0 => 0 | a + 1 => off a + bits M (size M n a)
def total : ℕ := n / group M * bits M (group M) + bits M (n % group M)
/-- The bits of the first a groups, as a list. -/
def pre (v : List ℕ) (a : ℕ) : List Bool := (List.range a).flatMap fun a =>
  let x := part v (group M * a) (group M); integerToBits (Nat.ofDigits M x) (bits M x.length)
def field (B a : ℕ) : ℕ := B / 2 ^ off M n a % 2 ^ bits M (size M n a)
def digit (B i : ℕ) : ℕ := field M n B (i / group M) / M ^ (i % group M) % M
def dec (B : ℕ) : List ℕ := (List.range n).map (digit M n B)
def Good (B : ℕ) : Prop := (∀ a < count M n, field M n B a < M ^ size M n a) ∧ B / 2 ^ total M n = 0
variable {M n}
theorem part_length (v : List ℕ) (a : ℕ) : (part v (group M * a) (group M)).length = size M v.length a := by simp [part, size]
theorem pre_succ (v : List ℕ) (a : ℕ) : pre M v (a + 1) = pre M v a ++
    integerToBits (Nat.ofDigits M (part v (group M * a) (group M))) (bits M (size M v.length a)) := by
  simp [pre, List.range_succ, part_length]
theorem pre_length (v : List ℕ) (a : ℕ) : (pre M v a).length = off M v.length a := by
  induction a with
  | zero => rfl
  | succ a ih => rw [pre_succ, List.length_append, ih, itb_length, off]
theorem off_full {a : ℕ} (h : group M * a ≤ n) : off M n a = a * bits M (group M) := by
  induction a with
  | zero => simp [off]
  | succ a ih =>
    rw [Nat.mul_succ] at h
    rw [off, ih (by omega), size, min_eq_left (by omega)]; ring
theorem lt_count (hg : 0 < group M) {a : ℕ} : a < count M n ↔ group M * a < n := by
  unfold count
  rw [Nat.lt_div_iff_mul_lt hg, Nat.mul_comm a]; omega
theorem off_count (hg : 0 < group M) : off M n (count M n) = total M n := by
  have e := Nat.div_add_mod n (group M)
  have r := Nat.mod_lt n hg
  by_cases h : n % group M = 0
  · have : count M n = n / group M := by
      apply Nat.le_antisymm
      · by_contra c; have := (lt_count (n := n) hg).1 (not_le.1 c); omega
      · by_contra c
        have c : count M n + 1 ≤ n / group M := by omega
        have := (lt_count (n := n) (a := count M n) hg).not.1 (lt_irrefl _)
        have := Nat.mul_le_mul_left (group M) c
        rw [Nat.mul_succ] at this; omega
    rw [this, off_full (by omega), total, h, bits_zero, add_zero]
  · have : count M n = n / group M + 1 := by
      apply Nat.le_antisymm
      · by_contra c; have := (lt_count (n := n) hg).1 (not_le.1 c); rw [Nat.mul_succ] at this; omega
      · exact (lt_count hg).2 (by omega)
    rw [this, off, off_full (by omega), total, size, min_eq_right (by omega), show n - group M * (n / group M) = n % group M by omega]
theorem off_mono {a b : ℕ} (h : a ≤ b) : off M n a ≤ off M n b := by
  induction h with
  | refl => rfl
  | step _ ih => exact ih.trans (Nat.le_add_right _ _)
theorem encLen_eq : encLen M n = (total M n + 7) / 8 := rfl
theorem enc_eq (hg : 0 < group M) (v : List ℕ) : enc M v = le (encLen M v.length) (bitsToInteger (pre M v (count M v.length))) := by
  rw [encLen_eq, ← off_count hg, ← pre_length, ← btb_eq]; rfl
theorem enc_length (hg : 0 < group M) (v : List ℕ) : (enc M v).length = encLen M v.length := by rw [enc_eq hg, le_length]
theorem pre_value {v : List ℕ} (h : ∀ x ∈ v, x < M) (a : ℕ) : bitsToInteger (pre M v (a + 1)) =
    bitsToInteger (pre M v a) + 2 ^ off M v.length a * Nat.ofDigits M (part v (group M * a) (group M)) := by
  have := ofDigits_lt (part v (group M * a) (group M)) fun x hx => h x (List.mem_of_mem_drop (List.mem_of_mem_take hx))
  rw [part_length] at this
  rw [pre_succ, bti_append, pre_length, bti_itb, Nat.mod_eq_of_lt (this.trans_le (le_bits _ _))]
theorem pre_mod {v : List ℕ} (h : ∀ x ∈ v, x < M) {a b : ℕ} (hab : a ≤ b) :
    bitsToInteger (pre M v b) % 2 ^ off M v.length a = bitsToInteger (pre M v a) := by
  induction hab with
  | refl => exact Nat.mod_eq_of_lt (pre_length v a ▸ bti_lt _)
  | step hab ih =>
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (off_mono (M := M) (n := v.length) hab)
    rw [pre_value h, hk, pow_add, mul_assoc, Nat.add_mul_mod_self_left, ih]
theorem part_dec (hg : 0 < group M) (B a : ℕ) : part (dec M n B) (group M * a) (group M) = split M (size M n a) (field M n B a) := by
  apply List.ext_getElem
  · simp [part, dec, split, size]
  · intro i h1 h2
    have hi : i < group M := by simp [split, size] at h2; omega
    simp [part, dec, split, digit, Nat.mul_add_div hg, Nat.div_eq_of_lt hi, Nat.mod_eq_of_lt hi]
theorem dec_length (B : ℕ) : (dec M n B).length = n := by simp [dec]
theorem dec_lt (hM : 0 < M) (B : ℕ) : ∀ x ∈ dec M n B, x < M := by
  intro x hx
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
  exact Nat.mod_lt _ hM
/-- A string whose groups and fill are in range is the encoding of its digits. -/
theorem enc_dec (hM : 0 < M) (hg : 0 < group M) {b : Bytes} (hb : b.length = encLen M n) (h : Good M n (number b)) :
    enc M (dec M n (number b)) = b := by
  have key : ∀ a ≤ count M n, bitsToInteger (pre M (dec M n (number b)) a) = number b % 2 ^ off M n a := by
    intro a ha
    induction a with
    | zero => simp [pre, off, bitsToInteger, Nat.mod_one]
    | succ a ih =>
      rw [pre_value (dec_lt hM _), ih (by omega), dec_length, part_dec hg, ofDigits_split, Nat.mod_eq_of_lt (h.1 a (by omega)), off,
        pow_add, Nat.mod_mul, field]
  rw [enc_eq hg, dec_length, key _ le_rfl, off_count hg, Nat.mod_eq_of_lt ((Nat.div_eq_zero_iff_lt (by positivity)).1 h.2), ← hb,
    le_number]
/-- An encoding is in range and gives its digits back. -/
theorem dec_enc (hg : 0 < group M) {v : List ℕ} (h : ∀ x ∈ v, x < M) :
    Good M v.length (number (enc M v)) ∧ dec M v.length (number (enc M v)) = v := by
  have lt : bitsToInteger (pre M v (count M v.length)) < 2 ^ total M v.length := by
    rw [← off_count hg, ← pre_length]; exact bti_lt _
  have e : number (enc M v) = bitsToInteger (pre M v (count M v.length)) := by
    rw [enc_eq hg, number_le, Nat.mod_eq_of_lt]
    rw [pow256, encLen_eq]
    exact lt.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
  have f : ∀ a < count M v.length, field M v.length (number (enc M v)) a = Nat.ofDigits M (part v (group M * a) (group M)) := by
    intro a ha
    have := pre_mod h (Nat.succ_le_of_lt ha)
    rw [off, pow_add, Nat.mod_mul, pre_mod h ha.le, pre_value h] at this
    rw [field, e]
    exact Nat.eq_of_mul_eq_mul_left (by positivity) (Nat.add_left_cancel this)
  have p (a : ℕ) : ∀ x ∈ part v (group M * a) (group M), x < M := fun x hx => h x (List.mem_of_mem_drop (List.mem_of_mem_take hx))
  refine ⟨⟨fun a ha => ?_, by rw [e, Nat.div_eq_of_lt lt]⟩, List.ext_getElem (dec_length _) fun i h1 h2 => ?_⟩
  · rw [f a ha, ← part_length]; exact ofDigits_lt _ (p a)
  · have e := Nat.div_add_mod i (group M)
    have r := Nat.mod_lt i hg
    have ha : i / group M < count M v.length := (lt_count hg).2 (by omega)
    have s := split_ofDigits _ (p (i / group M))
    have hl : i % group M < (part v (group M * (i / group M)) (group M)).length := by rw [part_length, size]; omega
    have := congrArg (·[i % group M]?) s
    simp only [split, List.getElem?_map, List.getElem?_range hl, Option.map_some, List.getElem?_eq_getElem hl, Option.some.injEq] at this
    simp only [dec, List.getElem_map, List.getElem_range, digit, f _ ha, this]
    simp [part, e]
theorem decode_enc (hM : 0 < M) (hg : 0 < group M) {b : Bytes} (hb : b.length = encLen M n) :
    decode (fun v => v.length = n ∧ ∀ x ∈ v, x < M) (enc M) b = if Good M n (number b) then some (dec M n (number b)) else none := by
  split
  · next h =>
    refine decode_some ⟨dec_length _, dec_lt hM _⟩ (enc_dec hM hg hb h) ?_
    rintro u ⟨rfl, hu⟩ rfl
    exact (dec_enc hg hu).2.symm
  · next h =>
    refine decode_none ?_
    rintro u ⟨rfl, hu⟩ rfl
    exact h (dec_enc hg hu).1
end Refine.RimeEarned.Packing
