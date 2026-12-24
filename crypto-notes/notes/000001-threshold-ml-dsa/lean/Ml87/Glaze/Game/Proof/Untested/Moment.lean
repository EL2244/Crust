import Ml87.Glaze.Game.Proof.Untested.Mean
import Ml87.Glaze.Steps.Proof.Spectrum
-- A copy of `Glaze.Game.Proof.Untested.Moment` at the constants of ML-DSA-87.
/-! # The moment of an answer against the simulation -/
noncomputable section
namespace Glaze.Game.Untested.Proof
open Common hiding Vec
open MeasureTheory ProbabilityTheory Classical JointTest JointTest.Proof Glaze.Game.Prem Real
open Finset hiding image dens
open scoped ENNReal
open scoped Matrix
namespace Nonce
section General
variable {β : Type} {a : ℝ} (ha : 1 < a) {p p' : PMF β}
include ha
/-- Hölder's inequality against the moment, for any function. -/
theorem mean_le_moment (hR : renyi a p p' ≠ ⊤) (φ : β → ℝ≥0∞) :
    mean p (fun b => φ b ^ (1 - a⁻¹)) ≤ renyi a p p' ^ a⁻¹ * mean p' φ ^ (1 - a⁻¹) := by
  have i1 : a⁻¹ < 1 := inv_lt_one_of_one_lt₀ ha
  rw [renyi_eq_sum]
  refine le_trans (ENNReal.tsum_le_tsum fun b => ?_)
    (holder (fun b => p b ^ a * p' b ^ (1 - a)) (fun b => p' b * φ b) (inv_pos.2 (by linarith)) i1)
  by_cases z : p b = 0
  · simp [z]
  rcases root_term ha (p b) (p'.apply_ne_top b) with e | ⟨e, -⟩
  · rw [ENNReal.mul_rpow_of_nonneg (p' b) (φ b) (by linarith), ← mul_assoc]
    exact mul_le_mul_left e _
  · exact absurd e (support_subset_of_renyi ha hR z)
/-- A weight with a moment bounds the divergence. -/
theorem moment_le {k : ℝ≥0∞} {ξ : β → ℝ≥0∞} (h : ∀ b, p b ≤ k * (p' b * ξ b)) : renyi a p p' ≤ k ^ a * mean p' fun b => ξ b ^ a := by
  have a0 : 0 ≤ a := by linarith
  rw [renyi_eq_sum, mean, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun b => (mul_le_mul_left (ENNReal.rpow_le_rpow (h b) a0) _).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ a0, ENNReal.mul_rpow_of_nonneg _ _ a0, mul_assoc, mul_right_comm,
    split_rpow (p'.apply_ne_top b) (by linarith)]
end General
variable {ρ : Row} {A : Mat} (r : ρ ∈ rows) (hA : Smooth A) {R : Rotation} {x : Pair} {κ : Fin 128 → ℤ}
  (p : (ρ.checked x κ).Passes 60 54.9 0.0159925) (w : Twist R) (c : Common.Vec 8 Fq → Chal)
include r hA
theorem coset_move (u v : RealPair) (y : Pair) :
    coset ρ A v (image A y) y ≤ E * (coset ρ A u (image A y) y * .ofReal (densR ρ.dev v y / densR ρ.dev u y)) := by
  have c := ENNReal.mul_inv_cancel (mass_ne r hA u (image A y)).1 (mass_ne r hA u (image A y)).2
  rw [coset_eq r hA, coset_eq r hA, dens, dens, if_pos rfl, if_pos rfl, mul_right_comm,
    ← ENNReal.ofReal_mul (densR_pos (d1 r) (d2 r) _ _).le, mul_div_cancel₀ _ (densR_pos (d1 r) (d2 r) _ _).ne']
  calc _ = .ofReal (densR ρ.dev v y) * (mass A ρ.dev v (image A y))⁻¹ * (mass A ρ.dev u (image A y) * (mass A ρ.dev u (image A y))⁻¹) := by
        rw [c, mul_one]
    _ = mass A ρ.dev u (image A y) * (mass A ρ.dev v (image A y))⁻¹ * (.ofReal (densR ρ.dev v y) * (mass A ρ.dev u (image A y))⁻¹) := by ring
    _ ≤ _ := mul_le_mul_left (near r hA ..) _
include p
theorem finite {α : ℝ} (hα : 1 < α) : momentOf ρ A x c (unrejected ρ A x κ w) α ≠ ⊤ := by
  obtain ⟨M, hM⟩ := (Set.finite_range fun t => len ρ.dev (0 - -shiftAt ρ x c t)).bddAbove
  refine ne_top_of_le_ne_top ?_ ((renyi_map hα ..).trans ((moment_le hα (k := .ofReal (1 + 0.76 * 2⁻¹ ^ 67) * E)
    (ξ := fun y => .ofReal (densR ρ.dev 0 y / densR ρ.dev (-shiftAt ρ x c (image A y)) y)) fun y => ?_).trans (mul_le_mul_right
      (mean_bind_le r hA inside (fun t => -shiftAt ρ x c t) (G := fun t y => .ofReal (densR ρ.dev 0 y / densR ρ.dev (-shiftAt ρ x c t) y) ^ α)
        (b := .ofReal (exp (α * (α - 1) / 2 * M)) * E) fun t => ?_) _)))
  · exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by linarith) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
  · refine (ratio r hA p w y).trans ?_
    rw [mul_assoc, centred₀, bind_apply r hA inside fun _ => 0, show feigned ρ A x c y = _ from
      bind_apply r hA inside (fun t => -shiftAt ρ x c t) y, mul_assoc, mul_left_comm E]
    exact mul_le_mul_right (mul_le_mul_right (coset_move r hA ..) _) _
  · rw [coset, moment (d1 r) (d2 r) α _ 0 t (mass_ne r hA _ t).1]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (exp_le_exp.2 (mul_le_mul_of_nonneg_left (hM ⟨t, rfl⟩) (by nlinarith)))) (near r hA ..)
omit hA p in
/-- The logarithm of the ratio of the two densities on the first part, against an exponential moment. -/
theorem ratio_eq (u : Common.Vec 7 ℝ) (y : Common.Vec 7 ℤ) (s : ℝ) (o : Common.Vec 7 ℝ) :
    exp (s * ((∑ i, u i * y i + (∑ i, u i ^ 2) / 2) / ρ.dev.1 ^ 2)) =
      exp (s * (∑ i, u i * o i + (∑ i, u i ^ 2) / 2) / ρ.dev.1 ^ 2) * exp (∑ i, s * u i / ρ.dev.1 ^ 2 * (y i - o i)) := by
  rw [← exp_add]
  congr 1
  simp only [div_mul_eq_mul_div, ← sum_div, mul_sub, mul_assoc, ← mul_sum, sum_sub_distrib]
  ring
omit p in
theorem ratio_moment (u : Common.Vec 7 ℝ) (s : ℝ) (o : RealPair) (t) :
    mean (coset ρ A o t) (fun y => .ofReal (exp (s * ((∑ i, u i * y.1 i + (∑ i, u i ^ 2) / 2) / ρ.dev.1 ^ 2)))) ≤
      E * .ofReal (exp ((s * ∑ i, u i * o.1 i + (s + s ^ 2) * (∑ i, u i ^ 2) / 2) / ρ.dev.1 ^ 2)) := by
  simp only [ratio_eq r u _ s o.1, ENNReal.ofReal_mul (exp_pos _).le, mean_mul]
  refine (mul_le_mul_right (mgf r hA o t _) _).trans_eq ?_
  rw [mul_left_comm, ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]
  have := (d1 r).ne'
  simp only [div_pow, mul_pow, ← sum_div, ← mul_sum]
  generalize ∑ i, u i * o.1 i = a
  generalize ∑ i, u i ^ 2 = b
  congr 3
  field_simp
  ring
theorem lower {α b : ℝ} (hα : 2 ≤ α) (hb : Wide ρ x c b) :
    .ofReal (exp ((α - 1) * b / 4 - α / 2 ^ 65)) ≤ momentOf ρ A x c (unrejected ρ A x κ w) α := by
  have fin := finite r hA p w c (show 1 < α by linarith)
  let u (e : Chal) := (shifted e ((ρ.D : ℝ)⁻¹ • real x)).1
  let L (z : Chal × Common.Vec 7 ℤ) : ℝ := (∑ i, u z.1 i * z.2 i + (∑ i, u z.1 i ^ 2) / 2) / ρ.dev.1 ^ 2
  let shown (y : Pair) := (c (image A y), y.1)
  have g : 1 / 2 ≤ 1 - α⁻¹ ∧ 1 - α⁻¹ ≤ 1 := by
    have : α⁻¹ ≤ 2⁻¹ := inv_anti₀ two_pos hα
    have : 0 < α⁻¹ := inv_pos.2 (by linarith)
    constructor <;> linarith
  have a := mean_le_moment (show 1 < α by linarith) fin fun z => .ofReal (exp (L z))
  have e : (1 - α⁻¹) * α = α - 1 := by field_simp
  generalize 1 - α⁻¹ = γ at g a e
  have a₁ : mean ((feigned ρ A x c).map shown) (fun z => .ofReal (exp (L z))) ≤ E := by
    rw [mean_map]
    refine mean_bind_le r hA inside (fun t => -shiftAt ρ x c t) (G := fun t y => .ofReal (exp (L (c t, y.1)))) fun t => ?_
    have := ratio_moment r hA (u (c t)) 1 (-shiftAt ρ x c t) t
    simp only [one_mul] at this
    refine this.trans_eq ?_
    have n : ∑ i, u (c t) i * (-shiftAt ρ x c t).1 i = -∑ i, u (c t) i ^ 2 := by
      rw [← sum_neg_distrib]; exact sum_congr rfl fun i _ => by rw [sq, ← mul_neg]; rfl
    rw [n, show ∀ s : ℝ, (-s + (1 + 1 ^ 2) * s / 2) / ρ.dev.1 ^ 2 = 0 from fun s => by ring, exp_zero, ENNReal.ofReal_one, mul_one]
  have a₂ : mean ((unrejected ρ A x κ w).map shown) (fun z => .ofReal (exp (-(γ / 2) * L z))) ≤
      .ofReal (1 + 0.76 * 2⁻¹ ^ 67) * (E * .ofReal (exp (-(γ * b / 8)))) := by
    rw [mean_map]
    refine ((ratio r hA p w).mean_le _).trans (mul_le_mul_right (mean_bind_le r hA inside (fun _ => 0)
      (G := fun t y => .ofReal (exp (-(γ / 2) * L (c t, y.1)))) fun t => (ratio_moment r hA (u (c t)) _ 0 t).trans
        (mul_le_mul_right (ENNReal.ofReal_le_ofReal (exp_le_exp.2 ?_)) _)) _)
    have l : b * ρ.dev.1 ^ 2 ≤ ∑ i, u (c t) i ^ 2 := hb t
    have l' : 0 ≤ ∑ i, u (c t) i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    simp only [Prod.fst_zero, Pi.zero_apply, mul_zero, sum_const_zero, zero_add]
    generalize ∑ i, u (c t) i ^ 2 = s at l l'
    rw [div_le_iff₀ (pow_pos (d1 r) 2)]
    nlinarith [mul_le_mul_of_nonneg_left l (show 0 ≤ γ by linarith), mul_nonneg (mul_nonneg (show 0 ≤ γ by linarith) (sub_nonneg.2 g.2)) l']
  have h := holder_mean ((unrejected ρ A x κ w).map shown) (fun z => .ofReal (exp (L z)) ^ γ) (fun z => .ofReal (exp (-(γ / 2) * L z)))
    (θ := 1 / 3) (by norm_num) (by norm_num)
  have one (z) : (ENNReal.ofReal (exp (L z)) ^ γ) ^ (1 / 3 : ℝ) * .ofReal (exp (-(γ / 2) * L z)) ^ (1 - 1 / 3 : ℝ) = 1 := by
    simp only [ENNReal.ofReal_rpow_of_pos (exp_pos _), ← exp_mul, ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]
    rw [show L z * γ * (1 / 3) + -(γ / 2) * L z * (1 - 1 / 3) = 0 by ring, exp_zero, ENNReal.ofReal_one]
  simp only [one, mean_const] at h
  have k : ENNReal.ofReal (1 + 0.76 * 2⁻¹ ^ 67) ≤ .ofReal (exp (0.76 * 2⁻¹ ^ 67)) ∧ E ≤ .ofReal (exp (2⁻¹ ^ 108)) :=
    ⟨ENNReal.ofReal_le_ofReal (by linarith [add_one_le_exp (0.76 * 2⁻¹ ^ 67)]),
      ENNReal.ofReal_le_ofReal (by linarith [add_one_le_exp (2⁻¹ ^ 108)])⟩
  have all := h.trans (mul_le_mul' (ENNReal.rpow_le_rpow (a.trans (mul_le_mul_right (ENNReal.rpow_le_rpow (a₁.trans k.2) (by linarith)) _))
    (by norm_num)) (ENNReal.rpow_le_rpow (a₂.trans (mul_le_mul' k.1 (mul_le_mul_left k.2 _))) (by norm_num)))
  change 1 ≤ (momentOf ρ A x c (unrejected ρ A x κ w) α ^ _ * _) ^ _ * _ at all
  have pos : 1 ≤ momentOf ρ A x c (unrejected ρ A x κ w) α := one_le_renyi (by linarith) ..
  generalize momentOf ρ A x c (unrejected ρ A x κ w) α = m at fin all pos
  obtain ⟨l, rfl⟩ : ∃ l, m = .ofReal (exp l) := ⟨log m.toReal, by
    rw [exp_log (ENNReal.toReal_pos (one_pos.trans_le pos).ne' fin), ENNReal.ofReal_toReal fin]⟩
  simp only [ENNReal.ofReal_rpow_of_pos (exp_pos _), ← exp_mul, ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add, ENNReal.one_le_ofReal,
    one_le_exp_iff] at all
  refine ENNReal.ofReal_le_ofReal (exp_le_exp.2 ?_)
  have α0 : 0 < α := by linarith
  have := mul_nonneg α0.le all
  have i : α * (l * α⁻¹) = l := by field_simp
  rw [← e]
  nlinarith [mul_nonneg α0.le (sub_nonneg.2 g.2)]
omit hA p in
theorem wide_of_ne (h : Roots) (hx : x.1 ≠ 0) (hc : ∀ t, c t ≠ 0) : Wide ρ x c (2⁻¹ ^ 53) := by
  intro t
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
  have n : scale (c t) x.1 ≠ 0 := fun z => by
    let e : Chal := fun k => x.1 (finProdFinEquiv (i.divNat, k))
    have a := Glaze.Proof.value_times (fun k => c t k) (fun k => e k) 0
    have b : times (fun k => (c t k : ℝ)) *ᵥ (fun k => (e k : ℝ)) = 0 := funext fun k => by
      have := congrArg (Int.cast : ℤ → ℝ) (congrFun z (finProdFinEquiv (i.divNat, k)))
      simp only [scale, ringMul, Negacyclic.modNat_pair, Negacyclic.divNat_pair, Int.cast_id, Pi.zero_apply] at this
      push_cast at this
      exact this
    rw [b] at a
    refine mul_ne_zero (h _ (hc t) 0) (h e (fun z => hi ?_) 0) (a.symm.trans (by simp [value]))
    exact (congrArg x.1 (finProdFinEquiv.apply_symm_apply i)).symm.trans (congrFun z i.modNat)
  obtain ⟨j, hj⟩ := Function.ne_iff.1 n
  have D : (0 : ℝ) < ρ.D := Nat.cast_pos.2 (rows_dev ρ r).2.2
  have e : (shiftAt ρ x c t).1 j = (ρ.D : ℝ)⁻¹ * (scale (c t) x.1 j : ℤ) := by
    show scale (c t) ((ρ.D : ℝ)⁻¹ • fun j => ((x.1 j : ℤ) : ℝ)) j = _
    rw [scale_smul, Pi.smul_apply, ← cast_scale, smul_eq_mul]
  refine le_trans ?_ (single_le_sum (f := fun i => (shiftAt ρ x c t).1 i ^ 2) (fun _ _ => sq_nonneg _) (mem_univ j))
  have a : (1 : ℝ) ≤ (scale (c t) x.1 j : ℤ) ^ 2 := by exact_mod_cast (Int.one_le_abs hj).trans (by rw [← sq_abs]; exact Int.le_self_sq _)
  have b : (ρ.D : ℝ) ^ 2 * ρ.dev₁ ^ 2 ≤ 2 ^ 53 * ρ.T' := by exact_mod_cast (rows_dev ρ r).2.1
  have T : (0 : ℝ) < ρ.T' := Nat.cast_pos.2 (rowFacts r).t.1
  rw [e, mul_pow, dev_sq_eq r]
  refine le_trans ?_ (le_mul_of_one_le_right (sq_nonneg _) a)
  rw [inv_pow, inv_pow, inv_mul_le_iff₀ (by positivity), div_le_iff₀ T, mul_right_comm, le_mul_inv_iff₀ (by positivity)]
  linarith
end Nonce
open Nonce

theorem momentExceeds : MomentExceeds := fun _ r _ _ _ _ w c hA p _ _ hα hb => ⟨lower r hA p w c hα hb, finite r hA p w c (by linarith)⟩
theorem priceExceeded (h : Roots) : PriceExceeded := fun ρ r _ _ _ _ w c hA p => ⟨wide_of_ne r c h, fun n b α l hb => by
  refine le_trans (ENNReal.ofReal_le_ofReal (exp_le_exp.2 ?_)) (lower r hA p w c (by rw [α]; norm_num) hb)
  have m : (ρ.m : ℝ) ≤ 9 := by exact_mod_cast (rowFacts r).m
  have e : ((2 : ℝ) ^ (-40.5 : ℝ)) ^ 2 = 2⁻¹ ^ 81 := by
    rw [← rpow_natCast, ← rpow_mul (by norm_num), inv_pow, ← rpow_natCast, ← rpow_neg (by norm_num)]; norm_num
  rw [Numbers.price, releasePrice, α, e]
  nlinarith [mul_le_mul_of_nonneg_left m (show 0 ≤ b by linarith [show (0 : ℝ) < 2⁻¹ ^ 53 by positivity])]⟩

end Glaze.Game.Untested.Proof
