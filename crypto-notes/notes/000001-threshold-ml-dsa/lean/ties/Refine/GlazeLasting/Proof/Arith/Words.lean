import Refine.GlazeLasting.Proof.Arith.Casts
/-! # Words of 132 bits in bytes -/
noncomputable section
namespace Refine.GlazeLasting.Arith.Own
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting Classical Finset
open MoulinUnaided.Ring (big three lt64)
open Common (Bytes)
theorem number_append (a b : Bytes) : number (a ++ b) = number a + 256 ^ a.length * number b := by
  unfold number; rw [List.map_append, Nat.ofDigits_append, List.length_map]
theorem number_drop (x : Bytes) (a : ℕ) : number (x.drop a) = number x / 256 ^ a := by
  induction a generalizing x with
  | zero => simp
  | succ a ih => cases x with
    | nil => simp [number]
    | cons b x =>
      rw [List.drop_succ_cons, ih, number_cons, pow_succ', ← Nat.div_div_eq_div_mul]
      congr 1; have := b.isLt; omega
theorem number_take (x : Bytes) (n : ℕ) : number (x.take n) = number x % 256 ^ n := by
  induction n generalizing x with
  | zero => simp [number, Nat.mod_one]
  | succ n ih => cases x with
    | nil => simp [number]
    | cons b x =>
      rw [List.take_succ_cons, number_cons, ih, number_cons, pow_succ', Nat.mod_mul]
      have := b.isLt
      rw [show (b.val + 256 * number x) % 256 = b.val by omega, show (b.val + 256 * number x) / 256 = number x by omega]
theorem number_get (l : List U8) (i : ℕ) (h : i < l.length) : l[i].val = number (bytes l) / 256 ^ i % 256 := by
  rw [← number_drop, ← bytes_drop, List.drop_eq_getElem_cons h, bytes_cons, number_cons, byte_val]
  have : l[i].val < 256 := by scalar_tac
  omega
theorem le_add (m k x : ℕ) : le (m + k) x = le m x ++ le k (x / 256 ^ m) := by
  induction m generalizing x with
  | zero => simp [le]
  | succ m ih => rw [Nat.add_right_comm, le_succ, ih, le_succ, pow_succ', Nat.div_div_eq_div_mul]; rfl
theorem le_congr (n : ℕ) {x y : ℕ} (h : x % 256 ^ n = y % 256 ^ n) : le n x = le n y := by
  induction n generalizing x y with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Nat.mod_mul, Nat.mod_mul] at h
    rw [le_succ, le_succ, ih (x := x / 256) (y := y / 256) (by omega)]
    congr 1; exact Fin.ext (by show x % 256 = y % 256; omega)
theorem u128_to_le (x : U128) : bytes (core.num.U128.to_le_bytes x).val = le 16 x.val := by
  simpa [core.num.U128.to_le_bytes] using toLE_bytes 16 x.bv
theorem word_spec (b : Slice U8) (i : Usize) (h : i.val + 16 ≤ b.length) : zq.word b i ⦃ r => r.val = number (bytes b.val) / 256 ^ i.val % 2 ^ 128 ⦄ := by
  unfold zq.word
  step as ⟨s, back, h1, h2⟩
  step as ⟨j, hj⟩
  step as ⟨t, ht, ht'⟩
  step as ⟨y, hy⟩
  rw [u128_from_le, h2, hy]
  simp only [Array.from_slice, ht', Slice.length] at *
  rw [dif_pos (by simp [ht']; omega)]
  simp only [Array.from_val, ht, List.slice, bytes_take, bytes_drop, number_take, number_drop, hj, Nat.add_sub_cancel_left]
  norm_num
/-- The limbs have 44 bits and hold y. -/
def Holds (x : zq.Zq) (y : ℕ) : Prop := (∀ w ∈ x.val, w.val < 2 ^ 44) ∧ limbs x = y
theorem limbs_spec (low : U128) (top : U64) (h : top.val < 16) : zq.limbs low top ⦃ r => Holds r (low.val + 2 ^ 128 * top.val) ⦄ := by
  unfold zq.limbs
  have := limb_val; have := lt128 low
  step*
  have : i2.val = low.val % 2 ^ 44 ∧ i6.val = low.val / 2 ^ 44 % 2 ^ 44 ∧ i10.val = low.val / 2 ^ 88 + top.val * 2 ^ 40 := by
    simp only [UScalar.val_and, UScalar.val_or, to64, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.and_two_pow_sub_one_eq_mod, U64.size, U64.numBits, UScalarTy.numBits, *]
    refine ⟨by omega, by omega, ?_⟩
    rw [mod64 (by omega), mod64 (by omega), or_up (by omega)]
  refine ⟨by simp; omega, ?_⟩
  show i2.val + 2 ^ 44 * i6.val + 2 ^ 88 * i10.val = _
  omega
theorem above_spec {x y} (h : Holds x y) : zq.above x ⦃ r => r.val = if y < Q then 0 else 1 ⦄ := by
  obtain ⟨a, b, c, rfl⟩ := three x
  obtain ⟨h1, h2⟩ := h
  simp only [Array.make_val, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at h1
  obtain ⟨ha, hb, hc⟩ := h1
  replace h2 : a.val + 2 ^ 44 * b.val + 2 ^ 88 * c.val = y := h2
  have qv := Q_val
  generalize hz : (if y < Q then 0 else 1) = z
  unfold zq.above
  have := limb_val; have := fold_val
  step*
  simp only [Array.make_val, List.getElem_cons_zero, List.getElem_cons_succ] at *
  rw [← hz]; clear hz
  simp (disch := omega) only [wadd, mod64, Nat.shiftRight_eq_div_pow, r_post, i7_post, i6_post, i5_post, i4_post, i3_post, i2_post, i1_post, i_post, limb_val, fold_val]
  split <;> omega
theorem Holds.isZ {x y} (h : Holds x y) (lt : y < Q) : IsZ x (y : ℕ) := ⟨h.1, by rw [h.2, ZMod.val_cast_of_lt lt]⟩
theorem size_spec (n : Usize) (h : 132 * n.val ≤ Usize.max) : zq.bytes n ⦃ r => r.val = (132 * n.val + 7) / 8 ⦄ := by
  unfold zq.bytes
  have : zq.BITS.val = 132 := by simp [zq.BITS]
  step*

/-! ## Packing -/
theorem packZ_append (l r : List ZQ) {m} (h : l.length = 2 * m) : packZ (l ++ r) = packZ l ++ packZ r := by
  have lt : Nat.ofDigits (2 ^ 132) (l.map ZMod.val) < (2 ^ 132) ^ (l.map ZMod.val).length :=
    Nat.ofDigits_lt_base_pow_length (by norm_num) fun x hx => by
      obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
      have : y.val < 2 ^ 132 - 10239 := ZMod.val_lt y
      omega
  have p : (2 ^ 132) ^ (l.map ZMod.val).length = 256 ^ (33 * m) := by
    rw [List.length_map, h, ← pow_mul, show 256 = 2 ^ 8 by norm_num, ← pow_mul]; congr 1; omega
  unfold packZ
  rw [List.map_append, Nat.ofDigits_append, List.length_append, p, h, show (132 * (2 * m + r.length) + 7) / 8 = 33 * m + (132 * r.length + 7) / 8 by omega,
    show (132 * (2 * m) + 7) / 8 = 33 * m by omega, le_add, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt (a := Nat.ofDigits _ _) (p ▸ lt), Nat.zero_add,
    le_congr _ (Nat.add_mul_mod_self_left _ _ _)]
theorem packZ_one (x : ZQ) : packZ [x] = le 16 x.val ++ le 1 (x.val / 2 ^ 128) := by
  rw [show 2 ^ 128 = 256 ^ 16 by norm_num, ← le_add]; simp [packZ]
theorem packZ_two (x y : ZQ) : packZ [x, y] = le 16 x.val ++ le 1 (x.val / 2 ^ 128 + 16 * y.val) ++ le 16 (y.val / 16) := by
  have : x.val < 2 ^ 132 - 10239 := ZMod.val_lt x
  have e : packZ [x, y] = le (16 + 1 + 16) (x.val + 2 ^ 132 * y.val) := by simp [packZ, Nat.ofDigits]
  rw [e, le_add, le_add]
  generalize x.val = a at *; generalize y.val = b
  congr 2
  · exact le_congr _ (by omega)
  · congr 1; omega
  · omega
end Refine.GlazeLasting.Arith.Own
