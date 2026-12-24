import Ogive.Proof.Plan.Attempt
import AllLive.Proof.Facts.Short
/-! # A share that passes the key check has short shifts -/
namespace Ogive
open Common Finset Negacyclic
open AllLive (wt shift Filter)
open AllLive.Proof (gram_conj gram_zero)

theorem short_int (ρ : Row) (x : Pair) (o : Out) (hx : ρ.Passes x) (hc : Filter (sampleInBall o)) :
    10 ^ 8 * wt (shift (sampleInBall o) x) (shift (sampleInBall o) x) ≤ 288 * ρ.bnd ^ 2 * (ρ.V - 1183 ^ 2) := by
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
  have e : wt (shift c x) (shift c x) = g 0 * (a₁ 0 + 32 * a₂ 0) + 2 * ∑ d ∈ D, g d * (a₁ d + 32 * a₂ d) := by
    simp only [wt, shift, e₁, e₂, mul_add, sum_add_distrib, mul_left_comm _ (32 : ℤ), ← mul_sum]; ring
  have g0 : g 0 ≤ 49 := by
    have := sampleInBall_square o
    have h : g 0 = square c := by rw [square_int]; simpa only [sq] using (dot_eq c c).symm
    rw [h]; exact_mod_cast this
  have a0 : 0 ≤ a₁ 0 + 32 * a₂ 0 := add_nonneg (gram_zero x.1) (mul_nonneg (by norm_num) (gram_zero x.2))
  obtain ⟨room, spread⟩ := hx
  change 0 ≤ 288 * (ρ.bnd : ℤ) ^ 2 * (ρ.V - 1183 ^ 2) - 49 * 10 ^ 8 * (a₁ 0 + 32 * a₂ 0) at room
  change 4 * 1250 * 10 ^ 16 * ∑ d ∈ D, (a₁ d + 32 * a₂ d) ^ 2 ≤
    (288 * (ρ.bnd : ℤ) ^ 2 * (ρ.V - 1183 ^ 2) - 49 * 10 ^ 8 * (a₁ 0 + 32 * a₂ 0)) ^ 2 at spread
  change ∑ d ∈ D, g d ^ 2 ≤ 1250 at hc
  have cs := sum_mul_sq_le_sq_mul_sq D g fun d => a₁ d + 32 * a₂ d
  have nn : 0 ≤ ∑ d ∈ D, (a₁ d + 32 * a₂ d) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have key : 2 * 10 ^ 8 * ∑ d ∈ D, g d * (a₁ d + 32 * a₂ d) ≤
      288 * (ρ.bnd : ℤ) ^ 2 * (ρ.V - 1183 ^ 2) - 49 * 10 ^ 8 * (a₁ 0 + 32 * a₂ 0) := by
    refine abs_le_of_sq_le_sq' ?_ room |>.2
    nlinarith [mul_le_mul_of_nonneg_right hc nn]
  rw [e]; nlinarith [mul_le_mul_of_nonneg_right g0 a0]
theorem shorts : Shorts := by
  intro ρ x o hV hx hc
  have h := (Int.cast_le (R := ℝ)).2 (short_int ρ x o hx hc)
  have V0 : (0 : ℝ) < ρ.V := by exact_mod_cast hV
  push_cast at h
  rw [div_le_iff₀ (by positivity), Row.ζ, Row.B]
  refine le_of_mul_le_mul_left (h.trans_eq ?_) (by norm_num)
  field_simp
  ring
end Ogive
