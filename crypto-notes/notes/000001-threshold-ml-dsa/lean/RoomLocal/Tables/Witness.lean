import RoomLocal.Tables.Main
import RoomLocal.Main
import RoomLocal.Witness.Signer
/-! # The tables: a witness at a row, the join of the claims, and a control -/
noncomputable section
namespace RoomLocal.Witness
open Common Real Finset MeasureTheory ProbabilityTheory MomentMatching
open scoped ENNReal
open AllLive (Filter εs Xi sharpL sharpN)

/-- At 17 of 25 on the ramp at the width 2.7, nine rests that sum to `D s` with `s ≠ 0`, a matrix, a challenge and figures with `Ξ ≤ 2⁻⁵⁹` meet all premises of `Costs`. -/
def CostsMet : Prop := ∃ (A : Mat) (o : Out) (x : Fin 9 → Pair) (s : Pair) (F : Figures ramp17of25Narrow.test 9 ramp17of25Narrow.α),
  RoomLocal.Good A ∧ Filter (sampleInBall o) ∧ s ≠ 0 ∧ (∀ i, ramp17of25Narrow.test.KeyCheck (2 ^ 10 * 2520) (x i)) ∧
    ∑ i, x i = (2 ^ 10 * 2520 : ℕ) • s + 0 ∧ F.release ≤ .ofReal (1 / 2 ^ 59)
/-- On each row, values `ξ` and `φ` that meet the bound of `Lost` bound the Rényi sums of the real bit and the real release by `1 + φ` and `1 + ξ`. -/
def Joined : Prop := ∀ r ∈ rows, ∃ ξ φ : ℝ,
  (∀ (D : ℕ) A o, 0 < D → RoomLocal.Good A → Filter (sampleInBall o) → let c := sampleInBall o
    (∀ x w, r.test.KeyCheck D x → renyi r.α ((tested r.test D A c x w).map (·.2)) r.test.coin ≤ 1 + .ofReal φ) ∧
    ∀ g ∈ Icc (r.n - r.f) r.n, ∀ (x : Fin g → Pair) w s o', (∀ i, r.test.KeyCheck D (x i)) → ∑ i, x i = D • s + o' →
      renyi r.α (released r.test D A c x w s) (target r.test D A c g o' (∑ i, w i + scale c (Common.image A s))) ≤ 1 + .ofReal ξ) ∧
  r.carried ξ φ (1 / 2 ^ 128) ≤ 2 ^ ((r.lost + 1 : ℝ) / 100) / 2 ^ 128
/-- Control: at the numbers of the first row, a table that accepts each score with the chance 1/2 has `Ξ(9) > 1` under all figures. -/
def FlatFails : Prop := ∀ F : Figures ⟨170957770, 175, 10, List.replicate 202 (2 ^ 62)⟩ 9 181, 1 < F.release

theorem costsMet : CostsMet := by
  obtain ⟨a, -, o, ho, -⟩ := checkIsTight 10 ramp17of25NarrowTable
  have hA : ∃ A, RoomLocal.Good A := by
    by_contra h
    have e : {A : Mat | ¬ RoomLocal.Good A} = Set.univ := Set.eq_univ_of_forall fun A g => h ⟨A, g⟩
    have := goodMatrices.1
    rw [e, (PMF.toOuterMeasure_apply_eq_one_iff _ _).2 (Set.subset_univ _)] at this
    have b : (1 / 2 ^ 219 : ℝ≥0∞) < 1 := by
      rw [one_div, ENNReal.inv_lt_one]; exact one_lt_pow₀ (by norm_num) (by norm_num)
    exact absurd this b.not_ge
  obtain ⟨A, hA⟩ := hA
  obtain ⟨F, f, -⟩ := (tables _ (List.mem_cons_self ..)).2 9 (by decide)
  refine ⟨A, o, fun _ => flat (20 * (2 ^ 10 * 2520 : ℕ)), flat 180, F, hA, ho, fun h => ?_, fun _ => a, ?_, f.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  · have := congrFun (congrArg Prod.fst h) ⟨0, by norm_num⟩
    simp [flat, Fin.modNat] at this
  · rw [add_zero, sum_const, card_univ, Fintype.card_fin]
    refine Prod.ext (funext fun j => ?_) (funext fun j => ?_) <;> simp only [flat, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply] <;> split_ifs <;> norm_num
  · rw [one_div, ← rpow_natCast, ← rpow_neg zero_le_two]
    exact rpow_le_rpow_of_exponent_le one_le_two (by norm_num [ramp17of25Narrow])
theorem joined : Joined := by
  intro r hr
  obtain ⟨ξ, φ, hF, hb⟩ := lost r hr
  obtain ⟨-, -, a, b, c, d, -, e, -⟩ := rowsFit.2 r hr
  have d' : (2 : ℝ) ≤ r.α := by exact_mod_cast d
  refine ⟨ξ, φ, fun D A o hD hA ho => ⟨fun x w hx => ?_, fun g hg x w s o' hx hs => ?_⟩, hb⟩
  · obtain ⟨F, -, h2⟩ := hF r.n (mem_Icc.2 ⟨Nat.sub_le _ _, le_rfl⟩)
    exact ((costs r.test r.n D r.α F A o a b c hD d' hA ho).1 x w hx).trans (by gcongr)
  · obtain ⟨F, h1, -⟩ := hF g hg
    exact ((costs r.test g D r.α F A o a b c hD d' hA ho).2 x w s o' (e.trans (mem_Icc.1 hg).1) hx hs).trans (by gcongr)

theorem mean_exp (a : ℝ) : ∫ x, exp (a * x) ∂γ1 = exp (a ^ 2 / 2) := by
  have := congrFun (mgf_id_gaussianReal (μ := 0) (v := 1)) a
  simpa [mgf] using this
theorem integrable_exp (a : ℝ) : Integrable (fun x => exp (a * x)) γ1 := integrable_exp_mul_gaussianReal a
/-- The damped deviation of a constant rule has a norm of at least `ρ B`. -/
theorem flat_norm {ψ : Rule} (h : ψ.ψ = fun _ => 1 / 2) (B : ℝ) {ρ : ℝ} (h0 : 0 ≤ ρ * B) (h1 : ρ ^ 2 ≤ 1) : ENNReal.ofReal (ρ * B) ≤ n2 (Tr ρ (δf B ψ)) := by
  have e (x : ℝ) : Tr ρ (δf B ψ) x = exp (-(ρ * B) ^ 2 / 2) * exp (ρ * B * x) - 1 := by
    have (ξ : ℝ) : δf B ψ (ρ * x + √(1 - ρ ^ 2) * ξ) = exp (B * (ρ * x) - B ^ 2 / 2) * exp (B * √(1 - ρ ^ 2) * ξ) - 1 := by
      simp only [δf, Rf, h, pr, integral_const, probReal_univ, one_smul]; rw [← exp_add]; field_simp; congr 2; ring
    simp only [Tr, this]
    rw [integral_sub ((integrable_exp _).const_mul _) (integrable_const _), integral_const_mul, mean_exp, ← exp_add, ← exp_add, mul_pow B, sq_sqrt (by linarith)]
    simp only [integral_const, probReal_univ, one_smul]; congr 2; ring
  have s (x : ℝ) : Tr ρ (δf B ψ) x ^ 2 = exp (-(ρ * B) ^ 2) * exp (2 * (ρ * B) * x) - 2 * exp (-(ρ * B) ^ 2 / 2) * exp (ρ * B * x) + 1 := by
    rw [e, show -(ρ * B) ^ 2 = -(ρ * B) ^ 2 / 2 + -(ρ * B) ^ 2 / 2 by ring, show 2 * (ρ * B) * x = ρ * B * x + ρ * B * x by ring, exp_add, exp_add]; ring_nf
  have i : Integrable (fun x => exp (-(ρ * B) ^ 2) * exp (2 * (ρ * B) * x) - 2 * exp (-(ρ * B) ^ 2 / 2) * exp (ρ * B * x)) γ1 :=
    ((integrable_exp (2 * (ρ * B))).const_mul (exp (-(ρ * B) ^ 2))).sub ((integrable_exp (ρ * B)).const_mul (2 * exp (-(ρ * B) ^ 2 / 2)))
  rw [n2, ← ofReal_integral_eq_lintegral_ofReal (by simp only [s]; exact i.add (integrable_const _)) (ae_of_all _ fun _ => sq_nonneg _)]
  simp only [s]
  rw [integral_add i (integrable_const _), integral_sub ((integrable_exp _).const_mul _) ((integrable_exp _).const_mul _), integral_const_mul, integral_const_mul,
    mean_exp, mean_exp, mul_assoc 2 (exp _), ← exp_add, ← exp_add, show -(ρ * B) ^ 2 / 2 + (ρ * B) ^ 2 / 2 = 0 by ring,
    show -(ρ * B) ^ 2 + (2 * (ρ * B)) ^ 2 / 2 = (ρ * B) ^ 2 by ring, exp_zero]
  simp only [integral_const, probReal_univ, one_smul]
  calc _ = ENNReal.ofReal ((ρ * B) ^ 2) ^ (1 / 2 : ℝ) := by rw [ENNReal.ofReal_pow h0, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
    _ ≤ _ := ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (by linarith [add_one_le_exp ((ρ * B) ^ 2)])) (by norm_num)
theorem flat_release {t : Test} (F : Figures t 9 181) (hW : t.W = fun _ => 1 / 2) (hγ : 0.981 ≤ t.γ ∧ t.γ ≤ 1) (B : t.B = 0.0175) : 1 < F.release := by
  have r : (0.33 : ℝ) ≤ √(t.γ * (1 : ℕ) / (9 : ℕ)) := le_sqrt_of_sq_le (by push_cast; linarith)
  have n := flat_norm (F.rule.trans hW) t.B (ρ := √(t.γ * (1 : ℕ) / (9 : ℕ))) (by rw [B]; positivity) (by rw [sq_sqrt (by push_cast; linarith)]; push_cast; linarith)
  have L : ENNReal.ofReal 0.05 ≤ sharpL t.γ 9 t.B F.ψ := by
    refine le_trans ?_ (single_le_sum (f := fun r => ((9 : ℕ).choose r : ℝ≥0∞) * sharpN t.γ 9 t.B F.ψ r ^ r) (fun _ _ => zero_le) (show 1 ∈ Icc 1 9 by decide))
    simp only [Nat.choose_one_right, pow_one]
    refine le_trans ?_ (mul_le_mul_right n _)
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by rw [B]; push_cast at r ⊢; linarith)
  have x (y : ℝ≥0∞) : 1 ≤ expE y := by
    unfold expE; split_ifs
    exacts [le_top, ENNReal.one_le_ofReal.2 (one_le_exp ENNReal.toReal_nonneg)]
  have e : 1 ≤ ENNReal.ofReal (e1r εs) := ENNReal.one_le_ofReal.2 Tables.Proof.es_le.1
  unfold Figures.release Xi
  refine lt_of_lt_of_le ?_ (le_add_right (mul_le_mul' (le_mul_of_one_le_right' (x _)) (pow_le_pow_left' (le_add_right
    (ENNReal.rpow_le_rpow (le_add_right (le_trans (pow_le_pow_left' L 2) (le_mul_of_one_le_left' e))) (by norm_num))) 2)))
  rw [← ENNReal.rpow_natCast _ 2, ← ENNReal.rpow_mul, ← ENNReal.rpow_natCast _ 2, ← ENNReal.rpow_mul, ENNReal.ofReal_rpow_of_pos (by norm_num),
    ← ENNReal.ofReal_mul (by norm_num), ENNReal.one_lt_ofReal]
  norm_num
theorem flatFails : FlatFails := fun F => flat_release F (funext fun θ => by
  rw [Test.W, List.getD_replicate _ ((card_filter_le ..).trans_lt (by rw [card_range]; norm_num))]; norm_num) (by norm_num [Test.γ, V₀]) (by norm_num [Test.B])
end RoomLocal.Witness
