import Rejected.NormC
import Rejected.NormB
open Finset Real
namespace Rejected
noncomputable section
open Classical
attribute [local irreducible] q

namespace Norm
open Polynomial

theorem q_dvd (e : ℕ) (he : e ≤ 8) (U : ℕ → ℤ) (Z : Finset ℕ) (hZ : Z ⊆ range (2 ^ e))
    (hU : ∀ s ∈ Z, ∑ t ∈ range (2 ^ e), (U t : Zq) * ((zeta ^ 2 ^ (8 - e)) ^ (2 * s + 1)) ^ t = 0)
    (N : ℤ) (hN : ∀ (R : Type) [CommRing R] (x : R), x ^ 2 ^ e = -1 →
      ∏ s ∈ range (2 ^ e), aeval (x ^ (2 * s + 1)) (pol (2 ^ e) U) = (N : R)) : (q : ℤ) ^ Z.card ∣ N := by
  obtain ⟨z, hz1, hz2⟩ := lift_zeta
  have hzq : ((z : ℤ) : Zq) = zeta := by
    rw [Int.cast_natCast]
    exact ((ZMod.natCast_eq_natCast_iff' z 1753 q).2 hz2).trans Nat.cast_ofNat
  have h256 : 2 ^ (8 - e) * 2 ^ e = 256 := by rw [← pow_add, Nat.sub_add_cancel he]; rfl
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = q ^ 256 := ⟨_, rfl⟩
  rw [← hM] at hz1
  have hx : ((((z : ℤ) ^ 2 ^ (8 - e) : ℤ) : ZMod M)) ^ 2 ^ e = -1 := by
    have h0 := (ZMod.natCast_eq_zero_iff _ _).2 hz1
    rw [Nat.cast_add, Nat.cast_pow, Nat.cast_one] at h0
    rw [Int.cast_pow, ← pow_mul, h256, Int.cast_natCast]
    exact eq_neg_of_add_eq_zero_left h0
  have h1 := hN (ZMod M) _ hx
  simp only [← Int.cast_pow, aeval_cast] at h1
  rw [← Int.cast_prod, ZMod.intCast_eq_intCast_iff] at h1
  have h2 : (M : ℤ) ∣ N - ∏ s ∈ range (2 ^ e), eval (((z : ℤ) ^ 2 ^ (8 - e)) ^ (2 * s + 1)) (pol (2 ^ e) U) := h1.dvd
  have hcard : Z.card ≤ 256 := by
    have := card_le_card hZ
    rw [card_range] at this
    exact this.trans (by rw [← h256]; exact Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))
  have h3 : (q : ℤ) ^ Z.card ∣ (M : ℤ) := by
    rw [hM, Nat.cast_pow]; exact pow_dvd_pow _ hcard
  have h4 : (q : ℤ) ^ Z.card ∣ ∏ s ∈ range (2 ^ e), eval (((z : ℤ) ^ 2 ^ (8 - e)) ^ (2 * s + 1)) (pol (2 ^ e) U) := by
    refine dvd_trans ?_ (prod_dvd_prod_of_subset _ _ _ hZ)
    rw [← prod_const]
    refine prod_dvd_prod_of_dvd _ _ fun s hs => ?_
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← aeval_cast, aeval_pol, Int.cast_pow, Int.cast_pow, hzq]
    exact hU s hs
  have h5 := dvd_add (h3.trans h2) h4
  rwa [sub_add_cancel] at h5

theorem norm_sq_le (e B : ℕ) (hB0 : 0 < B) (U : ℕ → ℤ) (hB : ∀ t < 2 ^ e, |U t| ≤ B) (x : ℂ) (h1 : ‖x‖ = 1)
    (hx : x ^ 2 ^ e = -1) (N : ℤ)
    (hN : ∏ s ∈ range (2 ^ e), aeval (x ^ (2 * s + 1)) (pol (2 ^ e) U) = (N : ℂ)) :
    N ^ 2 ≤ (((2 ^ e * B ^ 2) ^ 2 ^ e : ℕ) : ℤ) := by
  have hBR : (0 : ℝ) < B := by exact_mod_cast hB0
  have h2 := amgm' (2 ^ e) (Nat.two_pow_pos e)
    (fun s => ‖∑ t ∈ range (2 ^ e), (U t : ℂ) * (x ^ (2 * s + 1)) ^ t‖ ^ 2) (fun _ => sq_nonneg _)
    (2 ^ e * (B : ℝ) ^ 2) (by positivity) (by
      rw [parseval e U x h1 hx, Nat.cast_pow, Nat.cast_ofNat]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have : ∑ t ∈ range (2 ^ e), (U t : ℝ) ^ 2 ≤ ∑ _t ∈ range (2 ^ e), (B : ℝ) ^ 2 := by
        refine sum_le_sum fun t ht => ?_
        have h3 : |(U t : ℝ)| ≤ B := by exact_mod_cast hB t (mem_range.1 ht)
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h3 2
      rwa [sum_const, card_range, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at this)
  simp only [← aeval_pol] at h2
  rw [prod_pow, ← norm_prod, hN, Complex.norm_intCast, sq_abs] at h2
  exact_mod_cast h2

end Norm
open Norm

/-- The Euclidean minimum of an ideal of Z[Y]/(Y^m + 1), m = 2^e, above q: a short integer vector whose polynomial
vanishes modulo q at many roots of Y^m + 1 is zero. -/
theorem sepNorm (e : ℕ) (he : e ≤ 8) (B : ℕ) (U : ℕ → ℤ) (Z : Finset ℕ) (hZ : Z ⊆ range (2 ^ e))
    (hU : ∀ s ∈ Z, ∑ t ∈ range (2 ^ e), (U t : Zq) * ((zeta ^ 2 ^ (8 - e)) ^ (2 * s + 1)) ^ t = 0)
    (hB : ∀ t < 2 ^ e, |U t| ≤ B) (h : (2 ^ e * B ^ 2) ^ 2 ^ e < q ^ (2 * Z.card)) :
    ∀ t < 2 ^ e, U t = 0 := by
  rcases Nat.eq_zero_or_pos B with rfl | hB0
  · intro t ht; have := abs_le.1 (hB t ht); omega
  obtain ⟨N, hN⟩ := univ_norm e (pol (2 ^ e) U)
  obtain ⟨x, h1, hx⟩ := exists_root e
  have h2 := norm_sq_le e B hB0 U hB x h1 hx N (hN ℂ x hx)
  have h3 := pow_dvd_pow_of_dvd (q_dvd e he U Z hZ hU N hN) 2
  have h4 : N ^ 2 = 0 := by
    apply Int.eq_zero_of_abs_lt_dvd h3
    rw [abs_of_nonneg (sq_nonneg N), ← pow_mul, mul_comm]
    exact lt_of_le_of_lt h2 (by exact_mod_cast h)
  have h5 := hN ℂ x hx
  rw [pow_eq_zero_iff two_ne_zero |>.1 h4, Int.cast_zero, prod_eq_zero_iff] at h5
  obtain ⟨s, _, hs⟩ := h5
  refine indep e (x ^ (2 * s + 1)) ?_ B U hB hs
  rw [← pow_mul, mul_comm, pow_mul, hx, pow_succ, pow_mul]; simp

end
end Rejected
