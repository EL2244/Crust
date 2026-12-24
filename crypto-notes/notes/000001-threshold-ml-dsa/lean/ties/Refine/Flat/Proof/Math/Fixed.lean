import Aggregate.Inner.Statement.BoolHalf
import Aggregate.Outer.Proof.Fields.Points
import Refine.Aggregate.Proof.Field.MathReduce
/-! # The constants of the zerocheck as words -/
namespace Refine.Flat.Forms
open Finset Aggregate.Iop Aggregate.Iop.Inner Aggregate.Iop.Fields Refine.Aggregate.Math.Field

/-- The product of two words in K. -/
def km (a b : ℕ) : ℕ := constN (loOf (softN (a % 2 ^ 64) (b % 2 ^ 64))) (hiOf (softN (a % 2 ^ 64) (b % 2 ^ 64)))
theorem word_km (a b : ℕ) : word (km a b) = word a * word b := by
  rw [km, word_kmul_const (Nat.mod_lt _ (by norm_num)) (Nat.mod_lt _ (by norm_num)), word_mod, word_mod]

/-- The powers of the root of the byte field's modulus, and the embedding of bytes. -/
def gW (k : ℕ) : ℕ := [1, 0x033ce8beddc8a656, 0x512620375ed2a108, 0x0c9e636090aafc01, 0xba4f3cd82801769c, 0xba26e7904adb4a47,
  0x467698598926dc01, 0x4418ae808b28bdd0].getD k 0
@[inherit_doc gW]
def f8N (v : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => f8N v n ^^^ if v.testBit n then gW n else 0
/-- The words of tw, of zk below 16, of zk from 16 on without its factor outside K, and of d, wb0 and wo. -/
def twW (y : ℕ) : ℕ := km (if y % 2 = 1 then 0x4087b8cbb37a32ec else 1) (if y / 2 % 2 = 1 then 0xe96f9805d6ce0bb0 else 1)
@[inherit_doc twW]
def lowW (y : ℕ) : ℕ := if y < 4 then twW y else f8N 0x20 8 ^^^ km (f8N 0x08 8) 0x4087b8cbb37a32ec
@[inherit_doc twW]
def highW (y : ℕ) : ℕ := km (twW (y / 4)) (f8N (4 ^ (y % 4)) 8)
@[inherit_doc twW]
def dW (k : ℕ) : ℕ := [0x0c9e636090aafc01, 0x033ce8beddc8a656, 0x19a0edd74550e0d8, 0x512620375ed2a108, 1].getD k 0
@[inherit_doc twW]
def wb0W (i : ℕ) : ℕ := km (lowW (i / 5)) (gW (i % 5) ^^^ gW ((i % 5 + 3) % 5) ^^^ if i % 5 = 1 then km (dW 1) (dW 1) else 0)
@[inherit_doc twW]
def woW (i : ℕ) : ℕ := km (lowW (i / 5)) (gW (i % 5))
/-- The scales of the subspace polynomials, their values at a word, and at the point h 2^(k+1). -/
def stepW : List ℕ := [0x49bdc8cfa69eba8c, 0xf19cc2ce8c91adc0, 0x5eed70a1716ac785, 0xfc39a481a127aa9c, 0x5cea9d3011be9a8f,
  0x0c9e636090aafc00]
@[inherit_doc stepW]
def subW (w : ℕ) : ℕ → ℕ
  | 0 => w
  | k + 1 => (fun x => km (km x x ^^^ x) (stepW.getD k 0)) (subW w k)
@[inherit_doc stepW]
def whatW (k h : ℕ) : ℕ := subW (f8N (h * 2 ^ (k + 1)) 8) k

theorem gW_step : ∀ k < 7, gW (k + 1) = km (gW k) 0x033ce8beddc8a656 := by decide +kernel
theorem dW_step : ∀ k < 5, km (dW k) (km (gW k) (gW ((k + 2) % 5))) = gW 5 := by decide +kernel
theorem r0_step : km 0x9e12502e46a3dfe4 (1 ^^^ 0xed57ce778f0d6244) = 0xed57ce778f0d6244 := by decide +kernel
set_option maxRecDepth 100000 in
theorem cb_words : (chainW 63 0x9dc338f8399031b4).getD 55 0 = 0x4087b8cbb37a32ec ∧
    (chainW 63 0x9dc338f8399031b4).getD 47 0 = 0xe96f9805d6ce0bb0 ∧
    (chainW 63 0x9dc338f8399031b4).getD 31 0 = 0xed57ce778f0d6244 := by decide +kernel
theorem subW_bits : ∀ k < 7, ∀ i < 128,
    subW (f8N i 8) k = (if i.testBit k then 1 else 0) ^^^ whatW k (i >>> (k + 1)) := by decide +kernel
theorem whatW_six : whatW 6 0 = 0 := by decide +kernel

noncomputable section
variable {E : Type} [Field E] [Algebra K E]

/-- The constants in K are those of the crate. -/
structure Words (B : Bool8 K E) : Prop where
  x : B.x = word 2
  A : B.A = word 0x033ce8beddc8a656
  t₁ : B.t₁ = cb 8
  t₂ : B.t₂ = cb 16
  t₃ : B.t₃ = cb 32

/-- A word as an element of E. -/
abbrev up (w : ℕ) : E := algebraMap K E (word w)
theorem up_km (a b : ℕ) : (up (km a b) : E) = up a * up b := by rw [up, word_km, map_mul]
theorem up_xor (a b : ℕ) : (up (a ^^^ b) : E) = up a + up b := by rw [up, word_xor, map_add]
theorem up_zero : (up 0 : E) = 0 := by rw [up, word_zero, map_zero]
theorem up_one : (up 1 : E) = 1 := by rw [up, word_one, map_one]

/-- The values of the subspace polynomials at z. -/
def sub (z : E) : ℕ → E
  | 0 => z
  | k + 1 => (sub z k ^ 2 + sub z k) * up (stepW.getD k 0)
theorem sub_up (w : ℕ) : ∀ k, sub (up w : E) k = up (subW w k)
  | 0 => rfl
  | k + 1 => by rw [sub, sub_up w k, subW, up_km, up_xor, up_km, sq]

variable {B : Bool8 K E} (h : Words B)
include h
theorem Words.pow : ∀ k < 8, algebraMap K E B.A ^ k = up (gW k)
  | 0, _ => by rw [pow_zero]; exact up_one.symm
  | k + 1, hk => by rw [pow_succ, Words.pow k (by omega), gW_step k (by omega), up_km, h.A]
theorem Words.g {k : ℕ} (hk : k < 8) : B.g k = up (gW k) := h.pow k hk
theorem Words.f8 (v : ℕ) : B.f8 v = up (f8N v 8) := by
  have : ∀ n ≤ 8, ∑ i ∈ range n, (if v.testBit i then algebraMap K E B.A ^ i else 0) = up (f8N v n) := by
    intro n hn
    induction n with
    | zero => exact up_zero.symm
    | succ n ih =>
      rw [sum_range_succ, ih (by omega), f8N, up_xor, h.pow n (by omega)]
      split <;> simp only [up_zero]
  exact this 8 le_rfl
omit [Field E] [Algebra K E] in
theorem Words.one : B.t₁ = word 0x4087b8cbb37a32ec := by rw [h.t₁, cb_eq, cb_words.1]
omit [Field E] [Algebra K E] in
theorem Words.two : B.t₂ = word 0xe96f9805d6ce0bb0 := by rw [h.t₂, cb_eq, cb_words.2.1]
omit [Field E] [Algebra K E] in
theorem Words.three : B.t₃ = word 0xed57ce778f0d6244 := by rw [h.t₃, cb_eq, cb_words.2.2]
theorem Words.tw (y : ℕ) : B.tw y = up (twW y) := by
  rw [Bool8.tw, twW, up, word_km, h.one, h.two]
  rcases Nat.mod_two_eq_zero_or_one y with a | a <;> rcases Nat.mod_two_eq_zero_or_one (y / 2) with b | b <;> simp [a, b]
theorem Words.low {y : ℕ} (hy : y < 5) : B.zk y = up (lowW y) := by
  rw [Bool8.zk, lowW]
  split
  · exact h.tw y
  · rw [if_pos (by omega), up_xor, up_km, h.f8, h.f8, h.one]
omit h in
theorem zk_mid {y : ℕ} (h5 : 5 ≤ y) (hy : y < 16) : B.zk y = 0 := by
  rw [Bool8.zk, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
theorem Words.high {y : ℕ} (hy : y < 16) : B.zk (16 + y) = B.Y * up (highW y) := by
  rw [Bool8.zk, if_neg (by omega), if_neg (by omega), if_pos (by omega), highW, up_km, h.tw, h.f8, mul_assoc,
    Nat.add_sub_cancel_left, show (16 + y) % 4 = y % 4 by omega]
theorem Words.ne : algebraMap K E B.A ≠ 0 := by
  rw [h.A, map_ne_zero, ← word_zero, Ne, word_inj (by norm_num) (by norm_num)]
  norm_num
theorem Words.d {k : ℕ} (hk : k < 5) : B.d k = up (dW k) := by
  have hm : (k + 2) % 5 < 5 := Nat.mod_lt _ (by norm_num)
  have n (j : ℕ) : B.g j ≠ 0 := pow_ne_zero _ h.ne
  rw [Bool8.d, div_eq_iff (mul_ne_zero (n _) (n _)), h.g (by norm_num), ← dW_step k hk, up_km,
    up_km, ← h.g (by omega), ← h.g (by omega)]
theorem Words.wb0 {i : ℕ} (hi : i < 25) : B.wb0 i = up (wb0W i) := by
  have a : i % 5 < 5 := Nat.mod_lt _ (by norm_num)
  have b : (i % 5 + 3) % 5 < 5 := Nat.mod_lt _ (by norm_num)
  rw [Bool8.wb0, wb0W, up_km, up_xor, up_xor, h.low (by omega), h.g (by omega), h.g (by omega), h.d (by norm_num)]
  split
  · rw [up_km, sq]
  · rw [up_zero]
theorem Words.wo {i : ℕ} (hi : i < 25) : B.wo i = up (woW i) := by
  have a : i % 5 < 5 := Nat.mod_lt _ (by norm_num)
  rw [Bool8.wo, woW, up_km, h.low (by omega), h.g (by omega)]
theorem Words.r0 : B.r0 = up 0x9e12502e46a3dfe4 := by
  have e : (1 : K) + word 0xed57ce778f0d6244 = word (1 ^^^ 0xed57ce778f0d6244) := by rw [word_xor, word_one]
  have n : word (1 ^^^ 0xed57ce778f0d6244) ≠ 0 := by
    rw [← word_zero, Ne, word_inj (by decide) (by norm_num)]
    decide
  rw [Bool8.r0, h.three, e, (div_eq_iff n).2 (by rw [← word_km, r0_step] : _ = word 0x9e12502e46a3dfe4 * _)]

end
end Refine.Flat.Forms
