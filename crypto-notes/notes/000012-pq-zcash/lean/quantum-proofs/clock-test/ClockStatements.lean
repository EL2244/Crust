import Mathlib
import OneRewind
/-! Theorem 1 for attackers on a purified oracle. -/
open Finset Real
noncomputable section
namespace RealClock
open Classical
variable {C K Y R A Mg D : Type} [NormedAddCommGroup C] [InnerProductSpace ℝ C] [FiniteDimensional ℝ C]
  [Fintype K] [Fintype Y] [Fintype R] [Fintype A] [Fintype Mg] (S : Scheme K Y R A Mg D) {T0 : ℕ} {Qs : Finset ℕ}
  (w : K → ℝ) (a : K → Attacker Y R A C T0 Qs)

/-- The submitted register is supported on preimages of the submitted digest. -/
theorem submitted_preimages (k : K) (y : Y) :
    ∑ m ∈ univ.filter (S.h k · = S.dig y), S.holds m (S.sub w a k y) = S.sub w a k y := S.sub_valid w a k y

/-- Theorem 1(a).  The setup value k has the law w, the attacker queries at the times Qs and wins with probability at
least b, and (E) holds. -/
theorem clock_test (w0 : ∀ k, 0 ≤ w k) (w1 : ∑ k, w k = 1) (hV : S.Val.Nonempty) {ε q b : ℝ} (ε0 : 0 ≤ ε) (hE : S.HypE ε)
    {T L : ℕ} (hT : T0 ≤ T) (T4 : 4000 ≤ T) (hq : #Qs ≤ q) (qT : q ≤ T) (hL : 2 ≤ L) (b0 : 0 < b) (hb : b ≤ S.winProb w a) :
    b * (max (Short.vt L / (Short.vt L + (Phi0 T q 1 S.ϖ b + 1000))) (1 - (Phi0 T q 1 S.ϖ b + 1000) / (4 * L^2))
      - Short.vt L * Scheme.kappa T q S.ϖ * ε) ≤ |S.advantage w a T L q| :=
  S.bound w a w0 w1 hV ε0 hE hT T4 hq qT hL b0 hb

/-- Theorem 1(b), with L = ⌈√Φ₀⌉. -/
theorem long_clock (w0 : ∀ k, 0 ≤ w k) (w1 : ∑ k, w k = 1) (hV : S.Val.Nonempty) {ε q b : ℝ} (ε0 : 0 ≤ ε) (hE : S.HypE ε)
    {T L : ℕ} (hT : T0 ≤ T) (T4 : 4000 ≤ T) (hq : #Qs ≤ q) (qT : q ≤ T) (b0 : 0 < b) (b1 : b ≤ 1) (hb : b ≤ S.winProb w a)
    (hQ : 2^10 ≤ QQ T q 1 S.ϖ) (hL : L = ⌈√(Phi0 T q 1 S.ϖ b)⌉₊) : L ≤ 2.3 * (T+1) * √(QQ T q 1 S.ϖ / b) ∧
    0.74 * b - 7 * (2*q + 1)^2 * S.ϖ * ε ≤ |S.advantage w a T L q| := by
  obtain ⟨l1, l2, l3⟩ := long_length T4 b0 b1 hQ hL
  refine ⟨l1.trans (by gcongr; norm_num), le_trans ?_ (clock_test S w a w0 w1 hV ε0 hE hT T4 hq qT (by omega) b0 hb)⟩
  have v0 : 0 ≤ S.ϖ := by unfold Scheme.ϖ; positivity
  have l4 : (4000:ℝ) ≤ L := by exact_mod_cast l3
  have x : 0.74 ≤ 1 - (Phi0 T q 1 S.ϖ b + 1000) / (4 * L^2) := by
    rw [le_sub_comm, div_le_iff₀ (by positivity)]; nlinarith
  have y : b * (Short.vt L * Scheme.kappa T q S.ϖ) ≤ 7 * (2*q + 1)^2 * S.ϖ := by
    have s := pow_le_pow_left₀ (by positivity) l1 2
    rw [mul_pow, mul_pow, sq_sqrt (by positivity), ← mul_div_assoc, le_div_iff₀ b0] at s
    rw [Scheme.kappa, ← mul_assoc, ← mul_div_assoc, div_le_iff₀ (by positivity), Short.vt]
    have p : 0 ≤ (T + 1 : ℝ)^2 * QQ T q 1 S.ϖ := by positivity
    nlinarith [mul_le_mul_of_nonneg_right (show b * (4 * ((L:ℝ)^2 - 1) / 3) ≤ 7 * ((T + 1)^2 * QQ T q 1 S.ϖ) by nlinarith)
      (show 0 ≤ (2*q + 1)^2 * S.ϖ by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left (x.trans (le_max_right (Short.vt L / (Short.vt L + (Phi0 T q 1 S.ϖ b + 1000))) _)) b0.le,
    mul_le_mul_of_nonneg_right y ε0]

/-- Theorem 1(c).  The density ϖε is that of the bad answers among all answers. -/
theorem one_rewind (w0 : ∀ k, 0 ≤ w k) (w1 : ∑ k, w k = 1) (hV : S.Val.Nonempty) {ε q b : ℝ} (ε0 : 0 ≤ ε) (hE : S.HypE ε)
    (hq : #Qs ≤ q) (b0 : 0 ≤ b) (hb : b ≤ S.winProb w a) :
    b^2 / (q+1) - 4 * (q+1) * (S.ϖ * ε) * b ≤ |S.rewindAdvantage w a| := S.rewind_bound w a w0 w1 hV ε0 hE hq b0 hb

/-- Both second stages are tests: they accept a vector u with a weight between 0 and ‖u‖². -/
theorem tests_are_effects (hV : S.Val.Nonempty) {q : ℝ} {T L : ℕ} (hT : T0 ≤ T) (T4 : 4000 ≤ T) (q0 : 0 ≤ q) (qT : q ≤ T)
    (k : K) (y : Y) (u : Sp Y R A C) : (0 ≤ S.test a T L q k y u ∧ S.test a T L q k y u ≤ ‖u‖^2) ∧
    0 ≤ OneRewindBound.acc (a k).back (unif y univ) T0 u ∧ OneRewindBound.acc (a k).back (unif y univ) T0 u ≤ ‖u‖^2 :=
  ⟨S.test_range a hV hT T4 q0 qT k y u, S.acc_range a hV k y u⟩

/-- Under any hash, an attacker that never wins at one point with two messages gives both tests the advantage 0, and so
wins with probability at most 4(q + 1)²ϖε.  If the hash is the identity, which is plain Fiat–Shamir, this is every attacker. -/
theorem one_message (w0 : ∀ k, 0 ≤ w k) (w1 : ∑ k, w k = 1) (hV : S.Val.Nonempty) {ε q : ℝ} (ε0 : 0 ≤ ε) (hE : S.HypE ε)
    (hq : #Qs ≤ q) : (S.OneMessage w a → (∀ T L, S.advantage w a T L q = 0) ∧ S.rewindAdvantage w a = 0 ∧
      S.winProb w a ≤ 4 * (q+1)^2 * (S.ϖ * ε)) ∧ ((∀ k, Function.Injective (S.h k)) → S.OneMessage w a) := by
  refine ⟨fun h => ?_, fun i k y m m' c d => i k ((S.holds_pre w a c).trans (S.holds_pre w a d).symm)⟩
  have r : S.rewindAdvantage w a = 0 := sum_eq_zero fun k _ => sum_eq_zero fun y _ =>
    h.sum k y (le_antisymm (by simpa using (S.acc_range a hV k y 0).2) (S.acc_range a hV k y 0).1)
  have q0 : 0 ≤ q := le_trans (Nat.cast_nonneg _) hq
  have b0 : 0 ≤ S.winProb w a := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  refine ⟨fun T L => sum_eq_zero fun k _ => sum_eq_zero fun y _ => h.sum k y ?_, r, ?_⟩
  · rw [Scheme.test, clockTest, show J T (0 : Sp Y R A C) = 0 from funext fun _ => smul_zero _, map_zero, map_zero,
      walkAccept, sum_eq_zero fun _ _ => LinearMap.map_zero _, smul_zero, sub_self]
  · have := one_rewind S w a w0 w1 hV ε0 hE hq b0 le_rfl
    have v0 : 0 ≤ S.ϖ := by unfold Scheme.ϖ; positivity
    rw [r, abs_zero, sub_nonpos, div_le_iff₀ (by positivity)] at this
    rcases b0.eq_or_lt with z | z
    · rw [← z]; positivity
    · nlinarith

/-- A broken hash.  Under a constant hash, the attacker that reads the challenge into its message always wins, though
each message survives one challenge in 2000, and the clock test has advantage at least 1/2. -/
theorem constant_hash_loses : (constScheme (ZMod 2000)).HypE (1 / 2000) ∧
    (constScheme (ZMod 2000)).winProb (fun _ => 1) (fun _ => reader (ZMod 2000)) = 1 ∧
    1 / 2 ≤ |(constScheme (ZMod 2000)).advantage (fun _ => 1) (fun _ => reader (ZMod 2000)) 4000 20000 1| := by
  obtain ⟨e, p⟩ := reader_wins (ZMod 2000)
  rw [ZMod.card, Nat.cast_ofNat] at e
  refine ⟨e, p, le_trans ?_ (clock_test _ _ _ (fun _ => zero_le_one) (by simp) univ_nonempty (by norm_num) e (by norm_num)
    le_rfl (by simp) (by norm_num) (by norm_num) one_pos p.ge)⟩
  have v : (constScheme (ZMod 2000)).ϖ = 1 := div_self (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
  have lo := Qlo (T := 4000) zero_le_one (by norm_num) le_rfl one_pos le_rfl
  have hi : QQ 4000 1 1 1 ≤ 4 := by
    have : √(min 1 (2 * √1) * (1 - 1^2 / (2 * ((4000:ℕ) + 1)))) ≤ 1 := sqrt_le_one.2 (by norm_num)
    have := sqrt_nonneg (min 1 (2 * √1) * (1 - 1^2 / (2 * ((4000:ℕ) + 1))))
    rw [QQ, mul_one, sqrt_one] at *; nlinarith
  have r : √(5.02 * QQ 4000 1 1 1 / 1) ≤ 4.5 := sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
  have Φ : Phi0 4000 1 1 1 1 ≤ (4000 + 1)^2 * (4.5 + 1.16)^2 := by
    rw [Phi0, sqrt_one, mul_one, Nat.cast_ofNat]; gcongr
  have κ : Scheme.kappa 4000 1 1 ≤ 9 / ((4000 + 1)^2 * 1.5) := by
    rw [Scheme.kappa, Nat.cast_ofNat, show (2 * 1 + 1 : ℝ)^2 * 1 = 9 by norm_num]; gcongr; linarith
  rw [v, one_mul, Short.vt]
  refine le_trans ?_ (sub_le_sub_right (le_max_right _ _) _)
  push_cast
  linarith

/-- Grinding 12 bits under a constant hash.  An answer is valid if its first part is 0, and each message survives one
valid answer in 20.  The attacker that reads the answer into its message wins with probability b = 2⁻¹², and one rewind
has advantage at least b²/10, though b²/(q + 1) - 4(q + 1)εb, without the factor ϖ, is negative. -/
theorem rewind_after_grinding (S : Scheme Unit Unit _ _ _ Unit)
    (hS : S = grindScheme (univ.filter fun ρ : ZMod 4096 × ZMod 20 => ρ.1 = 0)) (b : ℝ) (hb : b = 1 / 4096) :
    S.ϖ = 1 / 4096 ∧ S.HypE (1 / 20) ∧ S.winProb (fun _ => 1) (fun _ => reader _) = b ∧
    b^2 / 10 ≤ |S.rewindAdvantage (fun _ => 1) (fun _ => reader _)| ∧ b^2 / (1+1) - 4 * (1+1) * (1 / 20) * b < 0 := by
  have c : #(univ.filter fun ρ : ZMod 4096 × ZMod 20 => ρ.1 = 0) = 20 := by
    rw [show (univ.filter fun ρ : ZMod 4096 × ZMod 20 => ρ.1 = 0) = {0} ×ˢ univ by
      ext ρ; simp only [mem_filter, mem_product, mem_singleton, mem_univ, true_and, and_true], card_product]; simp
  have ne : (univ.filter fun ρ : ZMod 4096 × ZMod 20 => ρ.1 = 0).Nonempty := card_pos.1 (by omega)
  obtain ⟨e, p⟩ := reader_grinds ne
  have v : S.ϖ = 1 / 4096 := by
    rw [hS, Scheme.ϖ, grindScheme, c, Fintype.card_prod, ZMod.card, ZMod.card]; norm_num
  rw [c, ← hS] at e p
  rw [Fintype.card_prod, ZMod.card, ZMod.card] at p
  have p' : S.winProb (fun _ => 1) (fun _ => reader _) = b := by rw [p, hb]; norm_num
  refine ⟨v, by exact_mod_cast e, p', le_trans ?_ (one_rewind S _ _ (fun _ => zero_le_one) (by simp) (hS ▸ ne)
    (by norm_num) e (q := 1) (by simp) (by rw [hb]; norm_num) p'.ge), by rw [hb]; norm_num⟩
  rw [v, hb]; norm_num
end RealClock
#print axioms RealClock.submitted_preimages
#print axioms RealClock.clock_test
#print axioms RealClock.long_clock
#print axioms RealClock.one_rewind
#print axioms RealClock.tests_are_effects
#print axioms RealClock.one_message
#print axioms RealClock.constant_hash_loses
#print axioms RealClock.rewind_after_grinding
#print axioms RealClock.clock_walk
