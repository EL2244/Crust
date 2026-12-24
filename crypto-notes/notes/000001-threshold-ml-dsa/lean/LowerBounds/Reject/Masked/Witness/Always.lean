import LowerBounds.Reject.Masked.Witness.Near
/-! # The test that always passes

Its error against any coalition is at most about the squared length of the whole shift, in deviations of a piece. -/
noncomputable section
namespace LowerBounds.Reject.Masked.Witness
open MeasureTheory ProbabilityTheory Real Finset Function
open LowerBounds.Reject.Gauss (Vec hell)
open scoped ENNReal NNReal

theorem hell_exp (u : ℝ) : hell 1 (exp u) ≤ exp u - 1 - u := by
  have h1 : √(exp u) = exp (u / 2) := (exp_half u).symm
  have h2 : exp (u / 2) ^ 2 = exp u := by rw [← exp_nat_mul]; congr 1; push_cast; ring
  rw [hell, sqrt_one, h1]; nlinarith [add_one_le_exp (u / 2)]

theorem normal_error {q : ℝ} (hq : 0 ≤ q) :
    ∫⁻ x, ENNReal.ofReal (hell 1 (exp (-x - q / 2))) ∂gaussianReal 0 q.toNNReal ≤ ENNReal.ofReal (q / 2) := by
  have i1 : Integrable (fun x => exp (-(q / 2)) * exp (-1 * x)) (gaussianReal 0 q.toNNReal) :=
    (integrable_exp_mul_gaussianReal (-1)).const_mul _
  have i2 : Integrable (fun x : ℝ => x) (gaussianReal 0 q.toNNReal) := (memLp_id_gaussianReal 1).integrable le_rfl
  have e : ∀ x, exp (-x - q / 2) - 1 - (-x - q / 2) = exp (-(q / 2)) * exp (-1 * x) + (x + (q / 2 - 1)) := fun x => by
    rw [← exp_add]; ring_nf
  refine (lintegral_mono fun x => ENNReal.ofReal_le_ofReal ((hell_exp _).trans_eq (e x))).trans (le_of_eq ?_)
  have i3 : Integrable (fun x : ℝ => x + (q / 2 - 1)) (gaussianReal 0 q.toNNReal) := i2.add (integrable_const _)
  have i4 : Integrable (fun x => exp (-(q / 2)) * exp (-1 * x) + (x + (q / 2 - 1))) (gaussianReal 0 q.toNNReal) := i1.add i3
  rw [← ofReal_integral_eq_lintegral_ofReal i4 (ae_of_all _ fun x => (sq_nonneg _).trans ((hell_exp _).trans_eq (e x)))]
  have m := congrFun (mgf_fun_id_gaussianReal (μ := 0) (v := q.toNNReal)) (-1)
  rw [mgf] at m
  rw [integral_add i1 i3, integral_add i2 (integrable_const _), integral_const_mul, m, integral_id_gaussianReal,
    Real.coe_toNNReal _ hq, ← exp_add]
  simp

theorem normal_sq (v : ℝ) : ∫⁻ x, ENNReal.ofReal (x ^ 2) ∂gaussianReal 0 (v ^ 2).toNNReal = ENNReal.ofReal (v ^ 2) := by
  have i : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 (v ^ 2).toNNReal) := (memLp_id_gaussianReal 2).integrable_sq
  rw [← ofReal_integral_eq_lintegral_ofReal i (ae_of_all _ fun x => sq_nonneg _)]
  have := variance_id_gaussianReal (μ := 0) (v := (v ^ 2).toNNReal)
  rw [variance_eq_integral aemeasurable_id, Real.coe_toNNReal _ (sq_nonneg _)] at this
  simpa using congrArg ENNReal.ofReal this

variable {T R n M : ℕ} {D : Type} [MeasurableSpace D] {S : Model T R n M D} {τ : ℝ}

theorem piece_error (hS : S.Ok τ) (a : Fin M → ℝ) (j : Fin T) (d : D) (E : Fin M → Vec R n) :
    ∫⁻ y, ENNReal.ofReal (hell 1 (1 * tilt S (Pi.single j a) d E y : ℝ≥0)) ∂S.pieces ≤
      ∑ k, ∑ rk : Fin R × Fin n, ENNReal.ofReal (n * τ * (a ⬝ᵥ a) * T / S.width rk.1 ^ 2 / 2) * ENNReal.ofReal (E k rk ^ 2) := by
  have hp := piecesOk hS
  have hT : (0 : ℝ) < T := by exact_mod_cast j.pos
  have hv : ∀ r, ((gauss S).pieceVar j r : ℝ) = S.width r ^ 2 / T := fun r => by
    rw [(gauss S).coe_pieceVar j hp]; simp only [gauss]; ring
  have hw := hS.2.2.2.2.1
  set w := (gauss S).mul (S.chal d) (comb E a) with hwd
  set q := ∑ i, w i ^ 2 / (gauss S).pieceVar j i.1 with hq
  have e1 : ∀ y, ((1 * tilt S (Pi.single j a) d E y : ℝ≥0) : ℝ) =
      exp (-(∑ i, w i / (gauss S).pieceVar j i.1 * y j i) - q / 2) := fun y => by
    rw [one_mul, tilt, prod_eq_single j (fun h _ hh => ?_) (by simp), Pi.single_eq_same, one,
      Real.coe_toNNReal _ ((gauss S).ratio_nonneg _ _ _), (gauss S).ratio_eq j _ hp]
    have : (gauss S).mul (S.chal d) (comb E 0) = 0 := by funext i; simp [Gauss.Model.mul, comb]
    simp [one, Pi.single_eq_of_ne hh, Gauss.Model.ratio, this, ((gauss S).pieceDensity_pos h hp _).ne']
  have e2 : ∑ i, (w i / (gauss S).pieceVar j i.1) ^ 2 * ((gauss S).pieceVar j i.1 : ℝ) = q :=
    sum_congr rfl fun i _ => by have := hw i.1; rw [hv]; field_simp
  have hq0 : 0 ≤ q := sum_nonneg fun i _ => by positivity
  have hm : Measurable fun x : ℝ => ENNReal.ofReal (hell 1 (exp (-x - q / 2))) :=
    Gauss.measurable_hell measurable_const (by fun_prop)
  have hl : Measurable fun y : Vec R n => ∑ i, w i / (gauss S).pieceVar j i.1 * y i := by fun_prop
  simp only [e1]
  rw [pieces_eq]
  refine ((measurePreserving_eval (gauss S).pieceDist j).lintegral_comp (f := fun y : Vec R n =>
    ENNReal.ofReal (hell 1 (exp (-(∑ i, w i / (gauss S).pieceVar j i.1 * y i) - q / 2)))) (hm.comp hl)).trans_le ?_
  rw [← lintegral_map hm hl, Gauss.Model.pieceDist, Gauss.map_linear, e2]
  refine (normal_error hq0).trans ?_
  have ha : 0 ≤ a ⬝ᵥ a := sum_nonneg fun _ _ => mul_self_nonneg _
  have hτ := hS.2.2.2.2.2.1
  have c0 : ∀ r, 0 ≤ n * τ * (a ⬝ᵥ a) * T / S.width r ^ 2 / 2 := fun r => by positivity
  simp only [← ENNReal.ofReal_mul (c0 _)]
  simp only [← ENNReal.ofReal_sum_of_nonneg fun (rk : Fin R × Fin n) _ => mul_nonneg (c0 rk.1) (sq_nonneg (E _ rk))]
  rw [← ENNReal.ofReal_sum_of_nonneg fun k _ => sum_nonneg fun rk _ => mul_nonneg (c0 rk.1) (sq_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [sum_comm, hq, sum_div, Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine sum_le_sum fun r _ => ?_
  have b1 : ∀ b, comb E a (r, b) ^ 2 ≤ a ⬝ᵥ a * ∑ k, E k (r, b) ^ 2 := fun b => by
    simpa [comb, Finset.sum_apply, dotProduct, sq] using sum_mul_sq_le_sq_mul_sq univ a fun k => E k (r, b)
  have b2 : ∑ i, w (r, i) ^ 2 ≤ n * τ * (a ⬝ᵥ a * ∑ b, ∑ k, E k (r, b) ^ 2) := by
    rw [← (hS.2.2.2.2.2.2 d).1, sum_mul]
    refine sum_le_sum fun i _ => (sum_mul_sq_le_sq_mul_sq univ (S.chal d i) fun b => comb E a (r, b)).trans ?_
    rw [mul_sum _ _ (a ⬝ᵥ a)]
    exact mul_le_mul_of_nonneg_left (sum_le_sum fun b _ => b1 b) (by positivity)
  have := hw r
  simp only [hv, ← sum_div, ← mul_sum]
  calc (∑ i, w (r, i) ^ 2) / (S.width r ^ 2 / T) / 2 ≤ n * τ * (a ⬝ᵥ a * ∑ b, ∑ k, E k (r, b) ^ 2) / (S.width r ^ 2 / T) / 2 := by
        gcongr
    _ = _ := by field_simp

theorem pass_one (hS : S.Ok τ) (h1 : ∀ d E y, S.acc d E y = 1) : S.pass = 1 := by
  have := hS.1
  simp [Model.pass, h1]

/-- The test that always passes is key-free if the whole shift is short. -/
theorem always_keyFree (hS : S.Ok τ) (h1 : ∀ d E y, S.acc d E y = 1) {ι : Type} {miss : ι → Finset (Fin T)}
    (hm : ∀ J, (miss J).Nonempty) (lack : ι → Fin M → ℝ) {ε : ℝ}
    (hε : S.key ⬝ᵥ S.key * M * n * T * S.base τ / 2 ≤ ε) : KeyFree S miss lack ε := fun J => by
  have := hS.1
  obtain ⟨j, hj⟩ := hm J
  obtain ⟨G, hG, h⟩ := near hS ⟨j, hj⟩ (ψ := lack J) (v := Pi.single j S.key) (by simp)
    (fun h hh => by rw [Pi.single_eq_of_ne (ne_of_mem_of_not_mem hj hh).symm, zero_dotProduct]) 1
  refine ⟨G, hG, h.trans ?_⟩
  simp only [h1, NNReal.coe_one]
  refine (lintegral_mono fun d => lintegral_mono fun E => piece_error hS S.key j d E).trans ?_
  have sq : ∀ k rk, ∫⁻ E, ENNReal.ofReal (E k rk ^ 2) ∂S.hidden = ENNReal.ofReal (S.spread rk.1 ^ 2) := fun k rk => by
    rw [← normal_sq, ← ((measurePreserving_eval _ rk).comp (measurePreserving_eval (fun _ : Fin M => Measure.pi
      fun rk : Fin R × Fin n => gaussianReal 0 (S.spread rk.1 ^ 2).toNNReal) k)).lintegral_comp (by fun_prop)]
    rfl
  have ha : 0 ≤ S.key ⬝ᵥ S.key := sum_nonneg fun _ _ => mul_self_nonneg _
  have hτ := hS.2.2.2.2.2.1
  have c0 : ∀ r, 0 ≤ n * τ * (S.key ⬝ᵥ S.key) * T / S.width r ^ 2 / 2 := fun r => by positivity
  rw [lintegral_const, measure_univ, mul_one, pass_one hS h1, mul_one, lintegral_finsetSum _ fun k _ => by fun_prop]
  have sm := fun k => lintegral_finsetSum (μ := S.hidden) univ fun (rk : Fin R × Fin n) _ =>
    (by fun_prop : Measurable fun E : Fin M → Vec R n =>
      ENNReal.ofReal (n * τ * (S.key ⬝ᵥ S.key) * T / S.width rk.1 ^ 2 / 2) * ENNReal.ofReal (E k rk ^ 2))
  simp only [sm, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, sq]
  simp only [← ENNReal.ofReal_mul (c0 _)]
  rw [← ENNReal.ofReal_sum_of_nonneg fun rk _ => mul_nonneg (c0 _) (sq_nonneg _), sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq_of_le ?_ hε)
  simp only [Fintype.sum_prod_type, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Model.base, mul_sum, sum_div]
  exact sum_congr rfl fun r _ => by ring

end LowerBounds.Reject.Masked.Witness
