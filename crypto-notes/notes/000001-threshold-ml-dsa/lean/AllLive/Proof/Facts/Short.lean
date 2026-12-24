import AllLive.Statement
import Common.Tools.RingConj
import Common.Tools.Challenge
/-! # A piece that passes its test has short shifts -/
namespace AllLive.Proof
open Common Finset Negacyclic

/-- The sum of `x_l x_l*` over the elements of a vector is fixed by conjugation, and its constant term is not negative. -/
theorem gram_conj {n : ℕ} (s : Vec n ℤ) :
    conj (fun k => ∑ j, mul (elt s j) (conj (elt s j)) k) = fun k => ∑ j, mul (elt s j) (conj (elt s j)) k := by
  funext k
  have h (j : Fin n) := congrFun (conj_mul_conj (elt s j)) k
  simp only [conj] at h ⊢
  split_ifs with e
  · subst e; rfl
  · simp only [e, if_false] at h
    rw [← sum_neg_distrib]; exact sum_congr rfl fun j _ => h j
theorem gram_zero {n : ℕ} (s : Vec n ℤ) : 0 ≤ ∑ j, mul (elt s j) (conj (elt s j)) 0 :=
  sum_nonneg fun j _ => by rw [← dot_eq]; exact sum_nonneg fun _ _ => mul_self_nonneg _

theorem shortShift : ShortShift := by
  intro r x o hx hc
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
  obtain ⟨room, spread, -⟩ := hx
  change 0 ≤ 32 * (r.bnd : ℤ) ^ 2 * (r.V - V₀) - 49 * 10 ^ 8 * (a₁ 0 + 32 * a₂ 0) at room
  change 4 * 1250 * 10 ^ 16 * ∑ d ∈ D, (a₁ d + 32 * a₂ d) ^ 2 ≤
    (32 * (r.bnd : ℤ) ^ 2 * (r.V - V₀) - 49 * 10 ^ 8 * (a₁ 0 + 32 * a₂ 0)) ^ 2 at spread
  change ∑ d ∈ D, g d ^ 2 ≤ 1250 at hc
  have cs := sum_mul_sq_le_sq_mul_sq D g fun d => a₁ d + 32 * a₂ d
  have nn : 0 ≤ ∑ d ∈ D, (a₁ d + 32 * a₂ d) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have key : 2 * 10 ^ 8 * ∑ d ∈ D, g d * (a₁ d + 32 * a₂ d) ≤
      32 * (r.bnd : ℤ) ^ 2 * (r.V - V₀) - 49 * 10 ^ 8 * (a₁ 0 + 32 * a₂ 0) := by
    refine abs_le_of_sq_le_sq' ?_ room |>.2
    nlinarith [mul_le_mul_of_nonneg_right hc nn]
  rw [e]; nlinarith [mul_le_mul_of_nonneg_right g0 a0]
end AllLive.Proof
