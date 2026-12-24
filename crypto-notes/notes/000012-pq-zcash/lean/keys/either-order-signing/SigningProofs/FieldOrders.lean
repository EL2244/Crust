import Mathlib
/-! The order of X in K = F2[X]/(X^128 + X^7 + X^2 + X + 1) and in K' = F2[X]/(X^127 + X + 1), by checked computation. -/
namespace EitherOrderSigning.BinaryFields
open Polynomial
variable {R : Type} [CommRing R] [CharP R 2] (x : R)
/-- a number read as a polynomial in x -/
def ev (n : ℕ) : R := ∑ i ∈ Finset.range 130, if n.testBit i then x ^ i else 0
theorem ev_xor (a b : ℕ) : ev x (a ^^^ b) = ev x a + ev x b := by
  simp only [ev, ← Finset.sum_add_distrib, Nat.testBit_xor]
  exact Finset.sum_congr rfl fun i _ => by cases a.testBit i <;> cases b.testBit i <;> simp [CharTwo.add_self_eq_zero]
omit [CharP R 2] in
theorem ev_two {a : ℕ} (h : a < 2 ^ 129) : ev x (2 * a) = x * ev x a := by
  rw [ev, Finset.sum_range_succ', ev, Finset.sum_range_succ _ 129, Nat.testBit_lt_two_pow h]
  simp [Nat.testBit_succ, Finset.mul_sum, pow_succ']
/-- makes the kernel evaluate n first -/
def force (n : ℕ) (k : ℕ → ℕ) : ℕ := match n with | 0 => k 0 | m + 1 => k (m + 1)
theorem force_eq (n k) : force n k = k n := by cases n <;> rfl
variable (d P : ℕ)
def mulx (a : ℕ) : ℕ := if 2 * a < 2 ^ d then 2 * a else 2 * a ^^^ P
def mul (a b : ℕ) : ℕ → ℕ
  | 0 => 0 | k + 1 => force (b / 2) fun c => force (mul a c k) fun m => mulx d P m ^^^ (if b % 2 = 1 then a else 0)
def pw (a e : ℕ) : ℕ → ℕ
  | 0 => 1 | k + 1 => force (e / 2) fun c => force (pw a c k) fun s => force (mul d P s s d) fun t => if e % 2 = 1 then mul d P a t d else t
variable {x d P} (hd : 0 < d ∧ d ≤ 128) (hP : P / 2 ^ d = 1) (h0 : ev x P = 0)
include hd hP h0
theorem mulx_ok {a} (h : a < 2 ^ d) : mulx d P a < 2 ^ d ∧ ev x (mulx d P a) = x * ev x a := by
  have := ev_two x (h.trans_le (Nat.pow_le_pow_right two_pos (show d ≤ 129 by omega)))
  unfold mulx; split
  · exact ⟨‹_›, this⟩
  · refine ⟨?_, by rw [ev_xor, h0, this, add_zero]⟩
    rw [← Nat.div_eq_zero_iff_lt (by positivity), Nat.xor_div_two_pow, hP, show 2 * a / 2 ^ d = 1 from Nat.div_eq_of_lt_le (by omega) (by omega)]; rfl
theorem mul_ok {a} (h : a < 2 ^ d) (k) : ∀ b, b < 2 ^ k → k ≤ 128 → mul d P a b k < 2 ^ d ∧ ev x (mul d P a b k) = ev x a * ev x b := by
  induction k with
  | zero => intro b l _; obtain rfl : b = 0 := by omega
            simp [mul, ev]
  | succ k ih =>
    intro b l m
    obtain ⟨p, q⟩ := ih (b / 2) (by omega) (by omega)
    obtain ⟨r, s⟩ := mulx_ok hd hP h0 p
    have e : ev x b = x * ev x (b / 2) + if b % 2 = 1 then 1 else 0 := by
      have := Nat.pow_le_pow_right two_pos (show k ≤ 129 by omega)
      rw [ev, Finset.sum_range_succ', ev, Finset.sum_range_succ _ 129, Nat.testBit_lt_two_pow (show b / 2 < 2 ^ 129 by omega)]
      simp [Nat.testBit_succ, Finset.mul_sum, pow_succ']
    simp only [mul, force_eq]
    refine ⟨Nat.xor_lt_two_pow r (by split; exact h; positivity), ?_⟩
    rw [ev_xor, s, q, e]; split
    · ring
    · simp only [ev, Nat.zero_testBit, Bool.false_eq_true, ite_false, Finset.sum_const_zero]; ring
omit hd hP h0 [CharP R 2] in
theorem ev_one : ev x 1 = 1 ∧ ev x 2 = x := by
  have : ev x 1 = 1 := by rw [ev, Finset.sum_range_succ']; simp [Nat.testBit_succ]
  exact ⟨this, by simpa [this] using ev_two x (a := 1) (by norm_num)⟩
theorem pw_ok {a} (h : a < 2 ^ d) (k) : ∀ e, e < 2 ^ k → pw d P a e k < 2 ^ d ∧ ev x (pw d P a e k) = ev x a ^ e := by
  induction k with
  | zero => intro e l; obtain rfl : e = 0 := by omega
            exact ⟨Nat.one_lt_two_pow hd.1.ne', by rw [pow_zero]; exact ev_one.1⟩
  | succ k ih =>
    intro e l
    obtain ⟨p, q⟩ := ih (e / 2) (by omega)
    obtain ⟨r, s⟩ := mul_ok hd hP h0 p d _ p hd.2
    obtain ⟨t, v⟩ := mul_ok hd hP h0 h d _ r hd.2
    simp only [pw, force_eq]; split
    · exact ⟨t, by rw [v, s, q, ← pow_add, ← pow_succ']; congr 1; omega⟩
    · exact ⟨r, by rw [s, q, ← pow_add]; congr 1; omega⟩
omit hd hP h0
theorem big_prime : Nat.Prime 67280421310721 := by
  refine lucas_primality _ 3 (by reduce_mod_char) fun q p h => ?_
  rw [show 67280421310721 - 1 = 2 ^ 8 * (5 * (47 * (373 * 2998279))) by norm_num] at h
  simp only [p.dvd_mul] at h
  rcases h with h | h | h | h | h
  · cases (Nat.prime_dvd_prime_iff_eq p Nat.prime_two).1 (p.dvd_of_dvd_pow h); norm_num; reduce_mod_char; decide
  all_goals cases (Nat.prime_dvd_prime_iff_eq p (by norm_num)).1 h; norm_num; reduce_mod_char; decide
def Unit1 (p i : ℕ) : Prop := i < 2 ^ 128 ∧ force (pw 128 (2 ^ 128 + 135) 2 ((2 ^ 128 - 1) / p) 128 ^^^ 1) (mul 128 (2 ^ 128 + 135) · i 128) = 1
theorem u0 : Unit1 3 54969562866131847669016652494142573321 := by unfold Unit1; decide +kernel
theorem u1 : Unit1 5 185144418027086590385499042188121375787 := by unfold Unit1; decide +kernel
theorem u2 : Unit1 17 11914761122307989455696034213571483204 := by unfold Unit1; decide +kernel
theorem u3 : Unit1 257 200324115208362390261450224821483902308 := by unfold Unit1; decide +kernel
theorem u4 : Unit1 641 312059934334363910518045536501970693795 := by unfold Unit1; decide +kernel
theorem u5 : Unit1 65537 268706782806966225695688262371015074188 := by unfold Unit1; decide +kernel
theorem u6 : Unit1 274177 49726914331609679737505681783221446756 := by unfold Unit1; decide +kernel
theorem u7 : Unit1 6700417 334385291008760364588517792722065255015 := by unfold Unit1; decide +kernel
theorem u8 : Unit1 67280421310721 1832339306089783853179761498418801873 := by unfold Unit1; decide +kernel
variable [Nontrivial R]
/-- X has order 2^128 - 1 -/
theorem order128 (h : x ^ 128 + x ^ 7 + x ^ 2 + x + 1 = 0) : orderOf x = 2 ^ 128 - 1 := by
  have h0 : ev x (2 ^ 128 + 135) = 0 := by
    rw [ev, ← Finset.sum_filter, show (Finset.range 130).filter (fun i => Nat.testBit (2 ^ 128 + 135) i = true) = {128, 7, 2, 1, 0} by decide +kernel, ← h]
    simp; ring
  have k := fun a l => pw_ok (d := 128) (by decide) (by decide +kernel) h0 (a := a) l 128
  refine orderOf_eq_of_pow_and_pow_div_prime (by norm_num) ?_ fun p pp dv e => ?_
  · rw [← (ev_one (x := x)).2, ← (k 2 (by norm_num) _ (by norm_num)).2, show pw 128 (2 ^ 128 + 135) 2 (2 ^ 128 - 1) 128 = 1 by decide +kernel, ev_one.1]
  · obtain ⟨i, li, t⟩ : ∃ i, Unit1 p i := by
      rw [show 2 ^ 128 - 1 = 3 * (5 * (17 * (257 * (641 * (65537 * (274177 * (6700417 * 67280421310721))))))) by norm_num] at dv
      simp only [pp.dvd_mul, Nat.prime_dvd_prime_iff_eq pp big_prime] at dv
      rcases dv with h | h | h | h | h | h | h | h | rfl <;> try cases (Nat.prime_dvd_prime_iff_eq pp (by norm_num)).1 h
      exacts [⟨_, u0⟩, ⟨_, u1⟩, ⟨_, u2⟩, ⟨_, u3⟩, ⟨_, u4⟩, ⟨_, u5⟩, ⟨_, u6⟩, ⟨_, u7⟩, ⟨_, u8⟩]
    obtain ⟨a, b⟩ := k 2 (by norm_num) ((2 ^ 128 - 1) / p) (Nat.lt_of_le_of_lt (Nat.div_le_self ..) (by norm_num))
    have := (mul_ok (d := 128) (by decide) (by decide +kernel) h0 (Nat.xor_lt_two_pow a (show 1 < 2 ^ 128 by norm_num)) 128 i li le_rfl).2
    rw [force_eq] at t
    rw [t, ev_xor, b, ev_one.1, ev_one.2, e, CharTwo.add_self_eq_zero, zero_mul] at this
    exact one_ne_zero this
theorem l_prime : Nat.Prime (2 ^ 127 - 1) := lucas_lehmer_sufficiency 127 (by norm_num) (by norm_num)
/-- In the binary field K', the element g = X has prime multiplicative order l = 2^127 - 1. -/
theorem order127 (h : x ^ 127 + x + 1 = 0) : orderOf x = 2 ^ 127 - 1 := by
  have h0 : ev x (2 ^ 127 + 3) = 0 := by
    rw [ev, ← Finset.sum_filter, show (Finset.range 130).filter (fun i => Nat.testBit (2 ^ 127 + 3) i = true) = {127, 1, 0} by decide +kernel, ← h]
    simp; ring
  haveI := Fact.mk l_prime
  refine orderOf_eq_prime ?_ fun e => ?_
  · rw [← (ev_one (x := x)).2, ← (pw_ok (d := 127) (by decide) (by decide +kernel) h0 (by norm_num) 127 _ (by norm_num)).2,
      show pw 127 (2 ^ 127 + 3) 2 (2 ^ 127 - 1) 127 = 1 by decide +kernel, ev_one.1]
  · rw [e, one_pow, CharTwo.add_self_eq_zero, zero_add] at h; exact one_ne_zero h
end EitherOrderSigning.BinaryFields
#print axioms EitherOrderSigning.BinaryFields.order128
#print axioms EitherOrderSigning.BinaryFields.order127
#print axioms EitherOrderSigning.BinaryFields.l_prime
