import Aggregate.Outer.Proof.Fields.Points
import Refine.Aggregate.Proof.Field.MathSoft

namespace Refine.Aggregate.Math.Field

open Aggregate.Iop.Fields (K word word_eq_ev word_injOn)
open Aggregate.Circuit (ev ev_zero ev_one ev_xor ev_shiftLeft ev_two_mul ev_two_mul_add_one ev_clmul clmul xK fKn ev_xK)

theorem split_xor (n k : ℕ) : n % 2 ^ k ^^^ (n >>> k) <<< k = n := by
  apply Nat.eq_of_testBit_eq
  intro p
  simp only [Nat.testBit_xor, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft,
    Nat.testBit_shiftRight]
  by_cases h : p < k
  · simp [h, not_le.2 h]
  · simp [h, not_lt.1 h]

theorem shift_back (h : ℕ) {k : ℕ} (hk : k ≤ 64) : (h <<< k) >>> 64 = h >>> (64 - k) := by
  apply Nat.eq_of_testBit_eq
  intro p
  simp only [Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
  rw [show 64 + p - k = 64 - k + p by omega]
  simp [show 64 + p ≥ k by omega]

theorem shr_lt {n k m : ℕ} (h : n < 2 ^ (k + m)) : n >>> k < 2 ^ m := by
  rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, add_comm]
  exact h

theorem shr_zero {n k : ℕ} (h : n < 2 ^ k) : n >>> k = 0 := by
  rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt h]

section Ring

variable {R : Type*} [CommRing R] [CharP R 2]

theorem ev_mod (x : R) (n k : ℕ) : ev x (n % 2 ^ k) = ev x n + x ^ k * ev x (n >>> k) := by
  have h := congrArg (ev x) (split_xor n k)
  have h2 : (2 : R) = 0 := CharTwo.two_eq_zero
  rw [ev_xor, ev_shiftLeft] at h
  linear_combination h - x ^ k * ev x (n >>> k) * h2

theorem ev_shl (x : R) (h : ℕ) {k : ℕ} (hk : k ≤ 64) :
    ev x (h <<< k % 2 ^ 64) = x ^ k * ev x h + x ^ 64 * ev x (h >>> (64 - k)) := by
  rw [ev_mod, ev_shiftLeft, shift_back h hk]

end Ring

theorem word_mod (n : ℕ) : word (n % 2 ^ 64) = word n := by
  unfold word
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Nat.testBit_mod_two_pow]
  simp [Finset.mem_range.1 hk]

theorem word_eq_ev_mod (n : ℕ) : word n = ev xK (n % 2 ^ 64) := by
  rw [← word_mod, word_eq_ev (Nat.mod_lt _ (by norm_num))]

theorem word_xor (a b : ℕ) : word (a ^^^ b) = word a + word b := by
  simp only [word_eq_ev_mod, Nat.xor_mod_two_pow, ev_xor]

@[simp] theorem word_zero : word 0 = 0 := by simp [word]

@[simp] theorem word_one : word 1 = 1 := by rw [word_eq_ev (by norm_num)]; simp

theorem word_inj {a b : ℕ} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) : word a = word b ↔ a = b :=
  ⟨fun h => word_injOn ha hb h, fun h => h ▸ rfl⟩

theorem xK_pow : xK ^ 64 = xK ^ 4 + xK ^ 3 + xK + 1 := by
  have h := ev_xK
  have h2 : (2 : K) = 0 := CharTwo.two_eq_zero
  rw [Aggregate.Circuit.ev_fKn] at h
  linear_combination h - (xK ^ 4 + xK ^ 3 + xK + 1) * h2

theorem ev_1b {R : Type*} [CommRing R] [CharP R 2] (x : R) :
    ev x 0x1b = x ^ 4 + x ^ 3 + x + 1 := by
  rw [show (0x1b : ℕ) = 1 <<< 4 ^^^ 1 <<< 3 ^^^ 1 <<< 1 ^^^ 1 by decide]
  simp only [ev_xor, ev_shiftLeft, ev_one]; ring

def wide (lo hi : ℕ) : ℕ := lo ^^^ hi <<< 64

noncomputable def wideK (lo hi : ℕ) : K := ev xK (wide lo hi)

theorem wide_eq_add {lo : ℕ} (h : lo < 2 ^ 64) (hi : ℕ) : wide lo hi = lo + 2 ^ 64 * hi := by
  have e := split_xor (lo + 2 ^ 64 * hi) 64
  rw [Nat.shiftRight_eq_div_pow, show (lo + 2 ^ 64 * hi) % 2 ^ 64 = lo by omega,
    show (lo + 2 ^ 64 * hi) / 2 ^ 64 = hi by omega] at e
  exact e

theorem wide_lt_iff {lo : ℕ} (h : lo < 2 ^ 64) (hi : ℕ) : wide lo hi < 2 ^ 127 ↔ hi < 2 ^ 63 := by
  rw [wide_eq_add h]; omega

theorem wideK_eq (lo hi : ℕ) : wideK lo hi = ev xK lo + xK ^ 64 * ev xK hi := by
  rw [wideK, wide, ev_xor, ev_shiftLeft]

theorem wideK_word {lo : ℕ} (h : lo < 2 ^ 64) : wideK lo 0 = word lo := by
  rw [wideK_eq, word_eq_ev h, ev_zero, mul_zero, add_zero]

@[simp] theorem wideK_zero : wideK 0 0 = 0 := by rw [wideK_word (by norm_num), word_zero]

theorem wide_xor (lo hi lo' hi' : ℕ) :
    wide (lo ^^^ lo') (hi ^^^ hi') = wide lo hi ^^^ wide lo' hi' := by
  rw [wide, wide, wide, Nat.shiftLeft_xor_distrib]
  generalize hi <<< 64 = p, hi' <<< 64 = q
  ac_rfl

theorem wideK_xor (lo hi lo' hi' : ℕ) :
    wideK (lo ^^^ lo') (hi ^^^ hi') = wideK lo hi + wideK lo' hi' := by
  rw [wideK, wide_xor, ev_xor]; rfl

def loOf (r : ℕ) : ℕ := r % 2 ^ 64
def hiOf (r : ℕ) : ℕ := r >>> 64 % 2 ^ 64

theorem loOf_lt (r : ℕ) : loOf r < 2 ^ 64 := Nat.mod_lt _ (by norm_num)
theorem hiOf_lt (r : ℕ) : hiOf r < 2 ^ 64 := Nat.mod_lt _ (by norm_num)

theorem hiOf_eq {r : ℕ} (h : r < 2 ^ 128) : hiOf r = r >>> 64 :=
  Nat.mod_eq_of_lt (shr_lt (k := 64) (m := 64) h)

theorem wide_split {r : ℕ} (h : r < 2 ^ 128) : wide (loOf r) (hiOf r) = r := by
  rw [hiOf_eq h]; exact split_xor r 64

theorem wideK_soft {a b : ℕ} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    wideK (loOf (softN a b)) (hiOf (softN a b)) = word a * word b := by
  rw [wideK, wide_split ((softN_lt a hb).trans (by norm_num)), ev_softN _ ha hb, word_eq_ev ha,
    word_eq_ev hb]

theorem wide_soft_lt (a : ℕ) {b : ℕ} (hb : b < 2 ^ 64) :
    wide (loOf (softN a b)) (hiOf (softN a b)) < 2 ^ 127 := by
  rw [wide_split ((softN_lt a hb).trans (by norm_num))]; exact softN_lt a hb

theorem hiOf_soft_lt (a : ℕ) {b : ℕ} (hb : b < 2 ^ 64) : hiOf (softN a b) < 2 ^ 63 :=
  (wide_lt_iff (Nat.mod_lt _ (by norm_num)) _).1 (wide_soft_lt a hb)

def spill (hi : ℕ) : ℕ := hi >>> 63 ^^^ hi >>> 61 ^^^ hi >>> 60

theorem spill_lt {hi : ℕ} (h : hi < 2 ^ 64) : spill hi < 2 ^ 4 :=
  Nat.xor_lt_two_pow (Nat.xor_lt_two_pow ((shr_lt (k := 63) (m := 1) h).trans (by norm_num))
    ((shr_lt (k := 61) (m := 3) h).trans (by norm_num))) (shr_lt (k := 60) (m := 4) h)

theorem shr_xor_spill {hi : ℕ} (h : hi < 2 ^ 64) {k : ℕ} (hk : 4 ≤ k) :
    (hi ^^^ spill hi) >>> k = hi >>> k := by
  rw [Nat.shiftRight_xor_distrib,
    shr_zero ((spill_lt h).trans_le (Nat.pow_le_pow_right (by norm_num) hk)), Nat.xor_zero]

def constH (hi : ℕ) : ℕ := hi ^^^ hi >>> 63 ^^^ hi >>> 61 ^^^ hi >>> 60

def constN (lo hi : ℕ) : ℕ :=
  lo ^^^ constH hi ^^^ constH hi <<< 1 % 2 ^ 64 ^^^ constH hi <<< 3 % 2 ^ 64 ^^^
    constH hi <<< 4 % 2 ^ 64

def reduceH (hi : ℕ) : ℕ := hi ^^^ hi >>> 63 ^^^ (hi >>> 61 ^^^ hi >>> 60)

def reduceN (lo hi : ℕ) : ℕ :=
  lo ^^^ reduceH hi ^^^ reduceH hi <<< 1 % 2 ^ 64 ^^^
    (reduceH hi <<< 3 % 2 ^ 64 ^^^ reduceH hi <<< 4 % 2 ^ 64)

theorem reduceN_eq_constN (lo hi : ℕ) : reduceN lo hi = constN lo hi := by
  simp only [reduceN, constN, reduceH, constH, Nat.xor_assoc]

theorem constH_eq (hi : ℕ) : constH hi = hi ^^^ spill hi := by
  simp only [constH, spill, Nat.xor_assoc]

theorem constN_lt {lo hi : ℕ} (hl : lo < 2 ^ 64) (hh : hi < 2 ^ 64) : constN lo hi < 2 ^ 64 := by
  have m : ∀ n, n % 2 ^ 64 < 2 ^ 64 := fun n => Nat.mod_lt _ (by norm_num)
  have : constH hi < 2 ^ 64 := by
    rw [constH_eq]; exact Nat.xor_lt_two_pow hh ((spill_lt hh).trans (by norm_num))
  exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow (Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hl this)
    (m _)) (m _)) (m _)

theorem word_constN {lo hi : ℕ} (hl : lo < 2 ^ 64) (hh : hi < 2 ^ 64) :
    word (constN lo hi) = wideK lo hi := by
  have h2 : (2 : K) = 0 := CharTwo.two_eq_zero
  rw [word_eq_ev (constN_lt hl hh), wideK_eq, constN]
  simp only [ev_xor]
  rw [ev_shl _ _ (by norm_num), ev_shl _ _ (by norm_num), ev_shl _ _ (by norm_num), constH_eq,
    shr_xor_spill hh (by norm_num), shr_xor_spill hh (by norm_num), shr_xor_spill hh (by norm_num)]
  simp only [spill, ev_xor, Nat.reduceSub]
  generalize ev xK (hi >>> 63) = t1, ev xK (hi >>> 61) = t3, ev xK (hi >>> 60) = t4,
    ev xK hi = H
  linear_combination (-(H + t1 + t3 + t4)) * xK_pow + xK ^ 64 * (t1 + t3 + t4) * h2

theorem word_reduceN {lo hi : ℕ} (hl : lo < 2 ^ 64) (hh : hi < 2 ^ 64) :
    word (reduceN lo hi) = wideK lo hi := by
  rw [reduceN_eq_constN, word_constN hl hh]

theorem word_kmul_const {a b : ℕ} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    word (constN (loOf (softN a b)) (hiOf (softN a b))) = word a * word b := by
  rw [word_constN (loOf_lt _) (hiOf_lt _), wideK_soft ha hb]

def kmulXN (a : ℕ) : ℕ := a <<< 1 % 2 ^ 64 ^^^ (negW (a >>> 63) &&& 0x1b)

theorem word_kmulXN {a : ℕ} (ha : a < 2 ^ 64) : word (kmulXN a) = xK * word a := by
  have h2 : (2 : K) = 0 := CharTwo.two_eq_zero
  have h1 : a >>> 63 = a >>> 63 &&& 1 := by
    rw [Nat.and_one_is_mod, Nat.mod_eq_of_lt (b := 2) (shr_lt (k := 63) (m := 1) ha)]
  have hn : negW (a >>> 63) &&& 0x1b < 2 ^ 64 := Nat.and_le_right.trans_lt (by norm_num)
  rw [kmulXN, word_xor, word_eq_ev (Nat.mod_lt _ (by norm_num)), word_eq_ev hn, word_eq_ev ha,
    ev_shl _ _ (by norm_num), h1, ev_negW _ (by norm_num), ← h1, ev_1b]
  linear_combination (-ev xK (a >>> 63)) * xK_pow + xK ^ 64 * ev xK (a >>> 63) * h2

theorem wideK_times_x {lo hi : ℕ} (hl : lo < 2 ^ 64) (h : wide lo hi < 2 ^ 127) :
    wideK (lo <<< 1 % 2 ^ 64 ^^^ 0 >>> 63) (hi <<< 1 % 2 ^ 64 ^^^ lo >>> 63) = xK * wideK lo hi := by
  have h2 : (2 : K) = 0 := CharTwo.two_eq_zero
  rw [wideK_eq, wideK_eq, ev_xor, ev_xor, ev_shl _ _ (by norm_num), ev_shl _ _ (by norm_num),
    Nat.zero_shiftRight, show 64 - 1 = 63 from rfl, shr_zero ((wide_lt_iff hl hi).1 h)]
  simp only [ev_zero]
  linear_combination xK ^ 64 * ev xK (lo >>> 63) * h2

end Refine.Aggregate.Math.Field
