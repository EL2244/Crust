import NistP.Field.Fold
import NistP.Spec.Params

/-!
# Montgomery reduction, word by word

P. L. Montgomery, Modular multiplication without trial division, Math. Comp. 44 (1985);
the interleaved product is in Koç, Acar and Kaliski (IEEE Micro, 1996), the form without a final
subtraction in Shand and Vuillemin and in Walter (as credited in the survey of Bos and
Montgomery, ePrint 2017/1057, 2.4.1).
For both primes the constant `-1/p` modulo the word size is so simple that a step needs shifts and
additions only.
-/
set_option exponentiation.threshold 1200

namespace NistP.Limbs

theorem redcStep_mul {B m m' : ℕ} (h : (m' * m + 1) % B = 0) (t : ℕ) :
    redcStep B m m' t * B = t + (t % B * m' % B) * m := by
  apply Nat.div_mul_cancel
  rw [← Nat.modEq_zero_iff_dvd]
  have h1 : t % B * m' % B ≡ t * m' [MOD B] :=
    (Nat.mod_modEq _ _).trans ((Nat.mod_modEq _ _).mul_right _)
  have h2 : t + (t % B * m' % B) * m ≡ t + t * m' * m [MOD B] :=
    (Nat.ModEq.refl t).add (h1.mul_right m)
  refine h2.trans ?_
  rw [show t + t * m' * m = t * (m' * m + 1) by ring]
  exact (Nat.modEq_zero_iff_dvd.2 ((Nat.dvd_of_mod_eq_zero h).mul_left t))

/-- STATUS: One Montgomery step divides by the radix B modulo m, and B times the result is at
most t + (B - 1) m. -/
theorem redcStep_spec {B m m' : ℕ} (hB : 0 < B) (h : (m' * m + 1) % B = 0) (t : ℕ) :
    redcStep B m m' t * B ≡ t [MOD m] ∧ redcStep B m m' t * B + m ≤ t + B * m := by
  rw [redcStep_mul h]
  refine ⟨by simp [Nat.ModEq], ?_⟩
  have h1 : t % B * m' % B + 1 ≤ B := Nat.mod_lt _ hB
  have := Nat.mul_le_mul_right m h1
  rw [add_mul] at this; omega

theorem redc_aux {B m m' : ℕ} (hB : 0 < B) (h : (m' * m + 1) % B = 0) (k t : ℕ) :
    redc B m m' k t * B ^ k ≡ t [MOD m] ∧ redc B m m' k t * B ^ k + m ≤ t + B ^ k * m := by
  induction k generalizing t with
  | zero => simp [redc, Nat.ModEq]
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih (redcStep B m m' t)
    obtain ⟨h3, h4⟩ := redcStep_spec hB h t
    rw [redc, pow_succ, ← mul_assoc]
    refine ⟨(h1.mul_right B).trans h3, ?_⟩
    have := Nat.mul_le_mul_right B h2
    nlinarith

/-- STATUS: Montgomery reduction in k steps: for t < B^k m the result r has r B^k = t modulo m and
r < 2m, so one conditional subtraction makes it canonical. -/
theorem redc_spec {B m m' k t : ℕ} (hB : 0 < B) (h : (m' * m + 1) % B = 0) (ht : t < B ^ k * m) :
    redc B m m' k t * B ^ k ≡ t [MOD m] ∧ redc B m m' k t < 2 * m := by
  obtain ⟨h1, h2⟩ := redc_aux hB h k t
  refine ⟨h1, Nat.lt_of_mul_lt_mul_right (a := B ^ k) ?_⟩
  nlinarith

/-- STATUS: Without any subtraction: if 4m ≤ B^k and a, b < 2m then the reduction of a b is again
below 2m. The condition holds for P-521 in nine words and fails for P-384 in six
(redc_lazy_instances). -/
theorem redc_lazy {B m m' k a b : ℕ} (hB : 0 < B) (h : (m' * m + 1) % B = 0) (hk : 4 * m ≤ B ^ k)
    (ha : a < 2 * m) (hb : b < 2 * m) : redc B m m' k (a * b) < 2 * m := by
  refine (redc_spec hB h ?_).2
  calc a * b < 2 * m * (2 * m) := Nat.mul_lt_mul'' ha hb
    _ = 4 * m * m := by ring
    _ ≤ B ^ k * m := Nat.mul_le_mul_right _ hk

theorem redc_lazy_instances :
    4 * params521.p ≤ (2 ^ 64) ^ 9 ∧ ¬ 4 * params384.p ≤ (2 ^ 64) ^ 6 := by decide +kernel

/-- STATUS: The interleaved Montgomery product over the digits of b: the result r has
r B^k = t + a b modulo m, and the running value stays below a + m. -/
theorem montMul_spec {B m m' a : ℕ} (hB : 0 < B) (h : (m' * m + 1) % B = 0) {bs : List ℕ}
    (hb : ∀ b ∈ bs, b < B) {t : ℕ} (ht : t < a + m) :
    montMul B m m' a bs t * B ^ bs.length ≡ t + a * hornerN B bs [MOD m] ∧
      montMul B m m' a bs t < a + m := by
  induction bs generalizing t with
  | nil => simp [montMul, hornerN, Nat.ModEq, ht]
  | cons b bs ih =>
    obtain ⟨h3, h4⟩ := redcStep_spec hB h (t + a * b)
    have hb1 : a * (b + 1) ≤ a * B := Nat.mul_le_mul_left _ (hb b List.mem_cons_self)
    obtain ⟨h1, h2⟩ := ih (fun y hy => hb y (List.mem_cons_of_mem _ hy))
      (t := redcStep B m m' (t + a * b)) (Nat.lt_of_mul_lt_mul_right (a := B) (by nlinarith))
    refine ⟨?_, h2⟩
    rw [montMul, List.length_cons, pow_succ, ← mul_assoc, hornerN]
    refine (h1.mul_right B).trans ?_
    rw [add_mul, show t + a * (b + B * hornerN B bs) = t + a * b + a * hornerN B bs * B by ring]
    exact h3.add_right _

/-! ## The constants -/

/-- STATUS: For P-384, -1/p is 2^32 + 1 modulo 2^64 (so also modulo 2^52 and 2^48) and 1 modulo
2^32; for P-521 it is 1 modulo 2^64. -/
theorem mont_constants :
    ((2 ^ 32 + 1) * params384.p + 1) % 2 ^ 64 = 0 ∧ ((2 ^ 32 + 1) * params384.p + 1) % 2 ^ 52 = 0 ∧
    ((2 ^ 32 + 1) * params384.p + 1) % 2 ^ 48 = 0 ∧ (1 * params384.p + 1) % 2 ^ 32 = 0 ∧
    (1 * params521.p + 1) % 2 ^ 64 = 0 := by decide +kernel

/-- The constants for the group orders, modulo `2^64`. -/
theorem mont_constants_n :
    (0x6ed46089e88fdc45 * params384.n + 1) % 2 ^ 64 = 0 ∧
    (0x1d2f5ccd79a995c7 * params521.n + 1) % 2 ^ 64 = 0 := by decide +kernel

/-- For `m = B R - c` a step is: drop the low word, put `q` on top, subtract `⌊q c / B⌋`. -/
theorem redcStep_sub {B R c m m' : ℕ} (hB : 0 < B) (hm : m + c = B * R)
    (h : (m' * m + 1) % B = 0) (t : ℕ) :
    redcStep B m m' t + (t % B * m' % B) * c / B = t / B + (t % B * m' % B) * R := by
  have h1 := redcStep_mul h t
  generalize t % B * m' % B = q at *
  have h2 : redcStep B m m' t * B + q * c = t + q * R * B := by
    rw [h1, add_assoc, ← mul_add, hm]; ring
  have h3 := congrArg (· / B) h2
  simp only [Nat.add_mul_div_right _ _ hB] at h3
  rw [add_comm, Nat.add_mul_div_right _ _ hB] at h3
  omega

/-- STATUS: P-384, the step by shifts: with q = (t + 2^32 t) mod 2^64, the step is
⌊t / 2^64⌋ + 2^320 q - ⌊q (2^128 + 2^96 - 2^32 + 1) / 2^64⌋; no multiplication occurs. -/
theorem redcStep384 (t : ℕ) :
    let q := (t % 2 ^ 64 + (t % 2 ^ 64) <<< 32) % 2 ^ 64
    redcStep (2 ^ 64) params384.p (2 ^ 32 + 1) t
        + (q <<< 128 + q <<< 96 + q - q <<< 32) / 2 ^ 64 = t / 2 ^ 64 + q <<< 320 := by
  intro q
  have h := redcStep_sub (B := 2 ^ 64) (R := 2 ^ 320) (c := delta384) (m := params384.p)
    (m' := 2 ^ 32 + 1) (by positivity) (by decide +kernel) mont_constants.1 t
  have e : t % 2 ^ 64 * (2 ^ 32 + 1) % 2 ^ 64 = q := by
    simp only [q, Nat.shiftLeft_eq]; congr 1; ring
  rw [e] at h
  have e2 : q <<< 128 + q <<< 96 + q - q <<< 32 = q * delta384 := by
    simp only [Nat.shiftLeft_eq, delta384]; omega
  rw [e2, Nat.shiftLeft_eq]; exact h

/-- STATUS: For a Mersenne modulus 2^(w+s) - 1 the Montgomery step in radix 2^w moves the low word
to the top: it is a rotation. -/
theorem redcStep_mersenne (w s t : ℕ) :
    redcStep (2 ^ w) (2 ^ (w + s) - 1) 1 t = t / 2 ^ w + t % 2 ^ w * 2 ^ s := by
  have hp : 0 < 2 ^ (w + s) := by positivity
  have h := redcStep_sub (B := 2 ^ w) (R := 2 ^ s) (c := 1) (m := 2 ^ (w + s) - 1) (m' := 1)
    (by positivity) (by rw [← pow_add]; omega)
    (by rw [one_mul, Nat.sub_add_cancel hp, pow_add, Nat.mul_mod_right]) t
  simp only [mul_one, Nat.mod_mod] at h
  rw [Nat.div_eq_of_lt (Nat.mod_lt _ (by positivity))] at h
  omega

/-- STATUS: P-384: six steps reduce the product of two residues to a number below 2p. -/
theorem redc384 {a b : ℕ} (ha : a < 2 ^ 384) (hb : b < params384.p) :
    redc (2 ^ 64) params384.p (2 ^ 32 + 1) 6 (a * b) * 2 ^ 384 ≡ a * b [MOD params384.p] ∧
      redc (2 ^ 64) params384.p (2 ^ 32 + 1) 6 (a * b) < 2 * params384.p := by
  have e : ((2 : ℕ) ^ 64) ^ 6 = 2 ^ 384 := by rw [← pow_mul]
  have := redc_spec (k := 6) (t := a * b) (by positivity) mont_constants.1
    (by rw [e]; exact Nat.mul_lt_mul'' ha hb)
  rwa [e] at this

example : redc 10 13 3 2 144 = 3 ∧ 3 * 100 % 13 = 144 % 13 := by decide

end NistP.Limbs
