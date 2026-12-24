import Refine.RimeWider.Statement.Sums
import AllLive.Proof.Facts.Short
/-! # What the key check on a matched table gives

The proof is that of AllLive.Proof.shortShift, with b D in place of the bound and d in place of 10^4. -/
namespace Refine.RimeWider
open Common Finset Negacyclic
open AllLive (V₀ wt shift Filter)
open AllLive.Proof (gram_conj gram_zero)

theorem Proof.short : Short := by
  intro ρ b d m tab x o e hk hc
  simp only [KeyCheck, e] at hk
  obtain ⟨-, -, room, spread⟩ := hk
  set c := sampleInBall o
  set g : Fin 256 → ℤ := mul c (conj c)
  set a₁ : Fin 256 → ℤ := fun k => ∑ j, mul (elt x.1 j) (conj (elt x.1 j)) k
  set a₂ : Fin 256 → ℤ := fun k => ∑ j, mul (elt x.2 j) (conj (elt x.2 j)) k
  set D := (univ : Finset (Fin 256)).filter fun d => 1 ≤ d.val ∧ d.val ≤ 127
  have e₁ : ∑ j, scale c x.1 j * scale c x.1 j = g 0 * a₁ 0 + 2 * ∑ d ∈ D, g d * a₁ d := by
    rw [← dot_self_conj (conj_mul_conj c) (gram_conj x.1)]
    simpa only [sq, Int.cast_id] using dot_scale_scale c x.1
  have e₂ : ∑ j, scale c x.2 j * scale c x.2 j = g 0 * a₂ 0 + 2 * ∑ d ∈ D, g d * a₂ d := by
    rw [← dot_self_conj (conj_mul_conj c) (gram_conj x.2)]
    simpa only [sq, Int.cast_id] using dot_scale_scale c x.2
  have ew : wt (shift c x) (shift c x) = g 0 * (a₁ 0 + 32 * a₂ 0) + 2 * ∑ d ∈ D, g d * (a₁ d + 32 * a₂ d) := by
    simp only [wt, shift, e₁, e₂, mul_add, sum_add_distrib, mul_left_comm _ (32 : ℤ), ← mul_sum]; ring
  have g0 : g 0 ≤ 49 := by
    have := sampleInBall_square o
    have h : g 0 = square c := by rw [square_int]; simpa only [sq] using (dot_eq c c).symm
    rw [h]; exact_mod_cast this
  have a0 : 0 ≤ a₁ 0 + 32 * a₂ 0 := add_nonneg (gram_zero x.1) (mul_nonneg (by norm_num) (gram_zero x.2))
  change 0 ≤ 32 * (b : ℤ) ^ 2 * (ρ.V - V₀) * ρ.D ^ 2 - 49 * d ^ 2 * (a₁ 0 + 32 * a₂ 0) at room
  change 4 * 1250 * (d : ℤ) ^ 4 * ∑ j ∈ D, (a₁ j + 32 * a₂ j) ^ 2 ≤
    (32 * (b : ℤ) ^ 2 * (ρ.V - V₀) * ρ.D ^ 2 - 49 * d ^ 2 * (a₁ 0 + 32 * a₂ 0)) ^ 2 at spread
  change ∑ d ∈ D, g d ^ 2 ≤ 1250 at hc
  have cs := sum_mul_sq_le_sq_mul_sq D g fun d => a₁ d + 32 * a₂ d
  have nn : 0 ≤ ∑ d ∈ D, (a₁ d + 32 * a₂ d) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have d2 : 0 ≤ (d : ℤ) ^ 2 := sq_nonneg _
  set S := ∑ j ∈ D, g j * (a₁ j + 32 * a₂ j)
  set A := ∑ j ∈ D, (a₁ j + 32 * a₂ j) ^ 2
  set R := 32 * (b : ℤ) ^ 2 * (ρ.V - V₀) * ρ.D ^ 2 - 49 * d ^ 2 * (a₁ 0 + 32 * a₂ 0)
  have h1 : S ^ 2 ≤ 1250 * A := cs.trans (by rw [mul_comm 1250 A, mul_comm _ A]; exact mul_le_mul_of_nonneg_left hc nn)
  have d4 : (0 : ℤ) ≤ 4 * (d : ℤ) ^ 4 := mul_nonneg (by norm_num) (pow_nonneg (Int.natCast_nonneg d) 4)
  have h2 : (2 * (d : ℤ) ^ 2 * S) ^ 2 ≤ R ^ 2 := calc
    (2 * (d : ℤ) ^ 2 * S) ^ 2 = 4 * (d : ℤ) ^ 4 * S ^ 2 := by ring
    _ ≤ 4 * (d : ℤ) ^ 4 * (1250 * A) := mul_le_mul_of_nonneg_left h1 d4
    _ = 4 * 1250 * (d : ℤ) ^ 4 * A := by ring
    _ ≤ R ^ 2 := spread
  have key : 2 * (d : ℤ) ^ 2 * S ≤ R := (abs_le_of_sq_le_sq' h2 room).2
  have h3 : (d : ℤ) ^ 2 * (g 0 * (a₁ 0 + 32 * a₂ 0)) ≤ (d : ℤ) ^ 2 * (49 * (a₁ 0 + 32 * a₂ 0)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right g0 a0) d2
  show (d : ℤ) ^ 2 * wt (shift c x) (shift c x) ≤ _
  rw [ew]
  have e3 : (d : ℤ) ^ 2 * (g 0 * (a₁ 0 + 32 * a₂ 0) + 2 * S) = (d : ℤ) ^ 2 * (g 0 * (a₁ 0 + 32 * a₂ 0)) + 2 * (d : ℤ) ^ 2 * S := by ring
  have e4 : (d : ℤ) ^ 2 * (49 * (a₁ 0 + 32 * a₂ 0)) = 49 * (d : ℤ) ^ 2 * (a₁ 0 + 32 * a₂ 0) := by ring
  rw [e3]; linarith
end Refine.RimeWider
