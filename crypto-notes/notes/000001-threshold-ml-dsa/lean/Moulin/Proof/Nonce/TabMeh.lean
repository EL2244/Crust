import Moulin.Model.Nonce
import Moulin.Proof.Renyi.HermMehlerF0
import Moulin.Proof.Renyi.HermMehlerPt2

open Finset
open Moulin.Proof.Renyi

namespace Moulin.Proof.Nonce

def SpecMehlerSum : Prop := ∀ y : ℝ, 0 ≤ y → y * rho ^ 2 < 1 →
  HasSum (fun k => law.c rho k ^ 2 * y ^ k)
    (∑ ω : Om, ∑ ω' : Om, 1 / 2 ^ 42 * mehler (y * rho ^ 2) (law.val ω) (law.val ω'))

namespace Hmeh

lemma law_E (f : ℝ → ℝ) : law.E f = ∑ ω : Om, 1 / 2 ^ 21 * f (law.val ω) := rfl

lemma c_sq (y : ℝ) (k : ℕ) : law.c rho k ^ 2 * y ^ k =
    ∑ ω : Om, ∑ ω' : Om, 1 / 2 ^ 42 * ((y * rho ^ 2) ^ k * h k (law.val ω) * h k (law.val ω')) := by
  rw [Law.c, law_E, mul_pow, pow_two (∑ ω : Om, 1 / 2 ^ 21 * h k (law.val ω)), Finset.sum_mul_sum]
  simp only [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun ω _ => Finset.sum_congr rfl fun ω' _ => ?_
  ring

end Hmeh

theorem specMehlerSum : SpecMehlerSum := by
  intro y hy hz
  have hz0 : 0 ≤ y * rho ^ 2 := mul_nonneg hy (sq_nonneg _)
  have hs : HasSum (fun k => ∑ ω : Om, ∑ ω' : Om,
      1 / 2 ^ 42 * ((y * rho ^ 2) ^ k * h k (law.val ω) * h k (law.val ω')))
      (∑ ω : Om, ∑ ω' : Om, 1 / 2 ^ 42 * mehler (y * rho ^ 2) (law.val ω) (law.val ω')) :=
    hasSum_sum fun ω _ => hasSum_sum fun ω' _ => (herm_mehler _ _ _ hz0 hz).mul_left _
  convert hs using 1
  funext k
  exact Hmeh.c_sq y k

namespace Hmeh

lemma c_zero : law.c rho 0 = 1 := (herm_lowcoeffs Om law rho).1

lemma d_eq {k : ℕ} (hk : k ≠ 0) : law.d rho k = law.c rho k := by simp [Law.d, hk]

lemma partial_le {y M : ℝ} (hy : 0 ≤ y) (hM : HasSum (fun k => law.c rho k ^ 2 * y ^ k) M) (n : ℕ) :
    ∑ k ∈ range n, law.d rho k ^ 2 * y ^ k ≤ M - 1 := by
  have hnn : ∀ k, 0 ≤ law.c rho k ^ 2 * y ^ k := fun k => by positivity
  have h1 : ∑ k ∈ range (n + 1), law.c rho k ^ 2 * y ^ k ≤ M :=
    sum_le_hasSum _ (fun k _ => hnn k) hM
  have h2 : ∑ k ∈ range (n + 1), law.c rho k ^ 2 * y ^ k =
      1 + ∑ k ∈ range n, law.c rho (k + 1) ^ 2 * y ^ (k + 1) := by
    rw [sum_range_succ', c_zero]; ring
  have h3 : ∑ k ∈ range n, law.d rho k ^ 2 * y ^ k ≤
      ∑ k ∈ range n, law.c rho (k + 1) ^ 2 * y ^ (k + 1) := by
    cases n with
    | zero => simp
    | succ n =>
      rw [sum_range_succ']
      have : law.d rho 0 = 0 := by simp [Law.d]
      rw [this]; simp only [zero_pow two_ne_zero, zero_mul, add_zero]
      rw [sum_range_succ]
      have hl : ∀ k ∈ range n, law.d rho (k + 1) ^ 2 * y ^ (k + 1) = law.c rho (k + 1) ^ 2 * y ^ (k + 1) :=
        fun k _ => by rw [d_eq (Nat.succ_ne_zero k)]
      rw [sum_congr rfl hl]
      have := hnn (n + 1)
      linarith
  linarith

end Hmeh

lemma dbh_d0 : law.d rho 0 = 0 := by simp [Law.d]

lemma dbh_d2 : law.d rho 2 = 0 := by
  rw [Hmeh.d_eq two_ne_zero]; exact (herm_lowcoeffs Om law rho).2.2.1

lemma dbh_odd (k : ℕ) (hk : Odd k) : law.d rho k = 0 := by
  have : k ≠ 0 := by rintro rfl; exact absurd hk (by decide)
  rw [Hmeh.d_eq this]; exact (herm_lowcoeffs Om law rho).2.2.2 k hk

end Moulin.Proof.Nonce
