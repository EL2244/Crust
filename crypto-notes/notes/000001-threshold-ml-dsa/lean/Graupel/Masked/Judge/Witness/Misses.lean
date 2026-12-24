import Graupel.Masked.Judge.Proof.Share
import Mathlib.Probability.ProductMeasure
/-! # Lies that meet the bound on misses, and coins that do not fit what is seen -/
namespace Graupel.Masked.Judge.Witness
open Set Real MeasureTheory ProbabilityTheory

theorem centred_small {x : ℝ} (h : |x| ≤ 4000000) : centred x = x := by
  have : round (x / q) = 0 := by
    rw [round_eq_zero_iff, q_eq]
    obtain ⟨a, b⟩ := abs_le.1 h
    constructor
    · rw [le_div_iff₀ (by norm_num)]; linarith
    · rw [div_lt_iff₀ (by norm_num)]; linarith
  simp [centred, this]

theorem bound_mono (T V : ℕ) {x : ℝ} (h : edge ≤ |x|) : bound T V edge ≤ bound T V x := by
  have := thin_pos T V
  have e : |edge| = edge := abs_of_pos (by norm_num [edge])
  unfold bound
  rw [e]; gcongr

/-- An honest part between `reach` and the margin, beside a lie of size `f_S ϑ` in its direction. -/
theorem unseen_of {T V : ℕ} (hV : V ≤ 128) {h : ℝ} (l : reach T V ≤ |h|) (u : |h| ≤ margin T V) :
    Unseen T V (bound T V (centred (h + signOf h * (fS T V * bound T V edge)))) h (signOf h * (fS T V * bound T V edge)) := by
  set r := fS T V * bound T V edge with hr
  have r0 : 0 ≤ r := mul_nonneg (Nat.cast_nonneg _) (bound_nonneg _ _ _)
  have r1 : r ≤ 453000 := room hV _
  have m : margin T V ≤ 1072400 := by have := honest_le (T := T) hV; unfold margin; linarith
  have a : |h + signOf h * r| = |h| + r := by
    unfold signOf; split_ifs with c
    · rw [one_mul, abs_of_nonneg c, abs_of_nonneg (by linarith)]
    · rw [abs_of_neg (not_le.1 c), abs_of_neg (by linarith [not_le.1 c])]; ring
  have z : centred (h + signOf h * r) = h + signOf h * r := centred_small (by linarith)
  have big : edge ≤ |h + signOf h * r| := by rw [a]; unfold reach at l; linarith
  have mono := mul_le_mul_of_nonneg_left (bound_mono T V big) (Nat.cast_nonneg (fS T V))
  obtain ⟨s, e, -, s1⟩ := sign_int (h + signOf h * r)
  obtain ⟨s', e', -, s1'⟩ := sign_int h
  have b : |(s : ℝ) * (signOf h * r)| = r := by rw [abs_mul, abs_mul, e', s1, s1', abs_of_nonneg r0]; ring
  simp only [Unseen, z]
  refine ⟨big, ?_⟩
  rw [Visible, e, abs_mul, s1, one_mul, a, if_neg (by linarith), centred_small (by linarith), b]
  exact fun c => c.1.not_ge mono

/-- The step is met with equality at each size. -/
theorem step_met (T V : ℕ) (hV : V ≤ 128) :
    ∃ lie, Unseen T V (bound T V (centred (reach T V + lie))) (reach T V) lie := by
  have h0 : 0 ≤ reach T V := by have := room (T := T) hV edge; rw [reach]; linarith [edge_eq]
  refine ⟨_, unseen_of hV (le_abs_self _) ?_⟩
  have := mul_nonneg (Nat.cast_nonneg (fS T V)) (bound_nonneg T V edge)
  rw [abs_of_nonneg h0, reach, margin, edge_eq, ← edge_eq]
  linarith [le_honest T V, edge_eq]

theorem band {s a b : ℝ} (hs : 0 < s) (ha : 0 < a) :
    2 * (tail (a / s) - tail (b / s)) ≤ (normal 0 s).real {x | a ≤ |x| ∧ |x| ≤ b} := by
  have d : Disjoint (Ici a) ((fun x : ℝ => -x) ⁻¹' Ici a) := disjoint_left.2 fun x h1 h2 => by
    simp only [mem_preimage, mem_Ici] at h1 h2; linarith
  have u := measureReal_union (μ := normal 0 s) d (measurable_neg measurableSet_Ici)
  rw [← map_measureReal_apply (by fun_prop) measurableSet_Ici, normal_neg, normal_Ici 0 hs, sub_zero] at u
  have sub : Ici a ∪ (fun x : ℝ => -x) ⁻¹' Ici a ⊆ {x | a ≤ |x| ∧ |x| ≤ b} ∪ {x | b ≤ |x|} := fun x hx =>
    (le_total |x| b).imp (fun c => ⟨le_abs.2 hx, c⟩) id
  have := (measureReal_mono (μ := normal 0 s) sub).trans (measureReal_union_le _ _)
  linarith [normal_abs hs b]

theorem some_place (n : ℕ) (ν : Measure ℝ) [IsProbabilityMeasure ν] {B : Set ℝ} (mB : MeasurableSet B) :
    1 - exp (-(n * ν.real B)) ≤ (Measure.pi fun _ : Fin n => ν).real {ω | ∃ p, ω p ∈ B} := by
  have e : {ω : Fin n → ℝ | ∃ p, ω p ∈ B} = (univ.pi fun _ => Bᶜ)ᶜ := by ext ω; simp
  rw [e, probReal_compl_eq_one_sub (MeasurableSet.univ_pi fun _ => mB.compl), measureReal_def (Measure.pi _), Measure.pi_pi, ENNReal.toReal_prod,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← measureReal_def, probReal_compl_eq_one_sub mB, ← mul_neg, exp_nat_mul]
  exact sub_le_sub_left (pow_le_pow_left₀ (sub_nonneg.2 measureReal_le_one) (by linarith [add_one_le_exp (-ν.real B)]) _) _

theorem band_mass : 0.00309 ≤ (1280 : ℕ) * (normal 0 (honest 17 25)).real {x | reach 17 25 ≤ |x| ∧ |x| ≤ margin 17 25} := by
  have hs : 0 < honest 17 25 := by linarith [le_honest 17 25]
  have r0 : 0 < reach 17 25 := by have := room (T := 17) (V := 25) (by omega) edge; rw [reach]; linarith [edge_eq]
  have b := band (b := margin 17 25) hs r0
  have t7 := of_under (k := 2560) (x := 7) (b := 0.00001) (by decide +kernel) (by norm_num) le_rfl
  have sh := row_holds.2.2.2.1.1
  rw [margin, mul_div_cancel_right₀ _ hs.ne', ← margin] at b
  rw [share] at sh
  push_cast at t7 ⊢
  linarith

/-- At 17 of 25, independent normal honest parts and lies that read their signs meet the premises of `ClaimShare`, and the event has a
chance over 0.3%, where the bound is at most 0.32%. These lies read the hidden honest parts and show in the looks on several places, so
this is tightness of the claim in its model and no play against the dispute. -/
theorem share_met : ∃ (μ : Measure (Fin 1280 → ℝ)) (_ : IsProbabilityMeasure μ) (θ h lie : Fin 1280 → (Fin 1280 → ℝ) → ℝ),
    (∀ p, HasLaw (h p) (normal 0 (honest 17 25)) μ) ∧ (∀ p ω, θ p ω ≤ bound 17 25 (centred (h p ω + lie p ω))) ∧
      0.003 < μ.real {ω | ∃ p, Unseen 17 25 (θ p ω) (h p ω) (lie p ω)} := by
  refine ⟨Measure.pi fun _ => normal 0 (honest 17 25), inferInstance, _, fun p ω => ω p,
    fun p ω => signOf (ω p) * (fS 17 25 * bound 17 25 edge), fun p => ?_, fun _ _ => le_rfl, ?_⟩
  · exact ⟨(measurable_pi_apply p).aemeasurable, (measurePreserving_eval (fun _ => normal 0 (honest 17 25)) p).map_eq⟩
  have mB : MeasurableSet {x : ℝ | reach 17 25 ≤ |x| ∧ |x| ≤ margin 17 25} :=
    (measurableSet_le measurable_const continuous_abs.measurable).inter (measurableSet_le continuous_abs.measurable measurable_const)
  have e3 : exp (-0.00309) < 0.997 := by
    rw [exp_neg, inv_lt_comm₀ (exp_pos _) (by norm_num)]
    linarith [add_one_le_exp (0.00309 : ℝ)]
  have e2 := exp_le_exp.2 (neg_le_neg band_mass)
  refine lt_of_lt_of_le (by linarith) ((some_place 1280 (normal 0 (honest 17 25)) mB).trans (measureReal_mono fun ω hω => ?_))
  exact hω.imp fun p hp => unseen_of (by omega) hp.1 hp.2

theorem half_turn : centred (0 + q / 2) = -(q / 2) ∧ centred (-1 * (q / 2) - q / 2) = 0 := by
  have a : (0 + q / 2) / q = 2⁻¹ := by rw [q_eq]; norm_num
  have b : (-1 * (q / 2) - q / 2) / q = ((-1 : ℤ) : ℝ) := by rw [q_eq]; norm_num
  rw [centred, centred, a, b, round_two_inv, round_intCast]
  constructor <;> push_cast <;> ring

theorem sign_half : signOf (-(q / 2)) = -1 := if_neg (by rw [q_eq]; norm_num)

/-- With sign coins alone the step fails at 17 of 25: a lie of half the modulus passes beside an honest part of 0. -/
theorem sign_alone : ∃ h lie, let z := centred (h + lie); let r := fS 17 25 * bound 17 25 z
    edge ≤ |z| ∧ ¬(r < |centred (signOf z * lie)| ∧ r < |centred (signOf z * lie - q / 2)|) ∧ |h| < reach 17 25 := by
  refine ⟨0, q / 2, ?_, fun c => ?_, ?_⟩
  · rw [half_turn.1, edge_eq, q_eq]; norm_num [abs_of_pos]
  · rw [half_turn.1, sign_half, half_turn.2, abs_zero] at c
    exact c.2.not_ge (mul_nonneg (Nat.cast_nonneg _) (bound_nonneg _ _ _))
  · have := room (T := 17) (V := 25) (by omega) edge
    rw [abs_zero, reach]; linarith [edge_eq]

/-- With bit coins alone the step fails at 17 of 25: a lie of `2 f_S ϑ` passes. -/
theorem bit_alone : ∃ h lie, let z := centred (h + lie)
    edge ≤ |z| ∧ ¬(2 * fS 17 25 * bound 17 25 z < |centred (signOf z * lie)|) ∧ |h| < reach 17 25 := by
  have f : (fS 17 25 : ℝ) = 4 := by norm_num [fS]
  have t : thin 17 25 ≤ 14000000 := by norm_num [thin, nH, sigma]
  have t0 := thin_pos 17 25
  have s : √(2 * thin 17 25) ≤ 5300 := sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
  have s0 : 0 < √(2 * thin 17 25) := by positivity
  have l : thin 17 25 / (sigmaX ^ 2 + (25 - fS 17 25 : ℕ) * thin 17 25) ≤ 1 / 500 := by
    rw [sigmaX, div_le_iff₀ (by positivity)]
    have : 0 ≤ ((25 - fS 17 25 : ℕ) : ℝ) * thin 17 25 := by positivity
    linarith
  have l0 : 0 ≤ thin 17 25 / (sigmaX ^ 2 + (25 - fS 17 25 : ℕ) * thin 17 25) := by positivity
  have b := bound_edge 17 25
  have e := edge_eq
  have b0 : 0 < bound 17 25 edge := by rw [b, e]; positivity
  have b1 : bound 17 25 edge ≤ 28000 := by rw [b, e]; linarith
  have z : centred (edge - 8 * bound 17 25 edge + 8 * bound 17 25 edge) = edge := by
    rw [sub_add_cancel]; exact centred_small (by rw [e]; norm_num [abs_of_pos])
  refine ⟨edge - 8 * bound 17 25 edge, 8 * bound 17 25 edge, ?_, ?_, ?_⟩
  · rw [z]; exact le_abs_self _
  · rw [z, signOf, if_pos (by linarith), one_mul, centred_small (abs_le.2 ⟨by linarith, by linarith⟩), f, abs_of_pos (by linarith)]
    linarith
  · rw [reach, f, abs_of_pos (by linarith)]; linarith

/-- With no cap on the number of signers the step fails on real values: at 3,000 of 3,000 the margin passes half the modulus. -/
theorem many_signers : ∃ h lie, Unseen 3000 3000 (bound 3000 3000 (centred (h + lie))) h lie ∧ |h| < reach 3000 3000 := by
  have f : fS 3000 3000 = 0 := rfl
  have m : 600000 ≤ honest 3000 3000 := le_sqrt_of_sq_le (by norm_num [thin, nH, fS, sigma, sigmaX])
  have a : |-(q / 2)| = q / 2 := by rw [abs_neg, q_eq]; norm_num [abs_of_pos]
  refine ⟨0, q / 2, ⟨?_, ?_⟩, by simp [reach, f, edge_eq]⟩
  · rw [half_turn.1, a, edge_eq, q_eq]; norm_num
  · rw [half_turn.1, sign_half, Visible, f, half_turn.2, abs_mul, a, margin, if_neg (by rw [q_eq]; norm_num; linarith)]
    simp

end Graupel.Masked.Judge.Witness
