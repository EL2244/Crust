import Flurry.Statement.Grid
import Flurry.Proof.HintAll
import Common.Ladder.Proof.Centre
/-! # Draws on the grid: small moves of a centre, and cut normal draws as integrals -/
noncomputable section
open MeasureTheory ProbabilityTheory Matrix Classical Function Finset
open scoped ENNReal
open Common
namespace Flurry.Bridged
open Common.Gauss Ladder

/-- The integers that name the cells of a real point. -/
def floors (p : ℕ) (e : Vec 5 ℝ × Vec 6 ℝ) : Pair := (fun i => ⌊2 ^ p * e.1 i⌋, fun i => ⌊2 ^ p * e.2 i⌋)
/-- Both parts as one vector. -/
abbrev joined (e : Vec 5 ℝ × Vec 6 ℝ) : Place → ℝ := Sum.elim e.1 e.2
theorem around_near {σ : Place → ℝ} {s : ℝ} (hs : 2 ≤ s) (h : ∀ i, s ≤ σ i) (u u' : Place → ℝ) {G : Pair → ℝ≥0∞}
    (hG : ∀ z, G z ≤ 1) : mean (around σ u) G ≤ mean (around σ u') G + .ofReal (5 / s * ∑ i, |u i - u' i|) := by
  refine (mean_le_add_excess _ (around σ u') hG).trans (add_le_add_right (excess_le_ofReal ?_) _)
  have one (i) : statDist (gauss (σ i) (u i)) (gauss (σ i) (u' i)) ≤ 5 / s * |u i - u' i| :=
    (statDist_gauss_centre (hs.trans (h i)) _ _).trans ((div_le_div_of_nonneg_left (by positivity) (by linarith) (h i)).trans_eq
      (by ring))
  refine (statDist_indep₂ (fun i => gauss (σ (.inl i)) (u (.inl i))) (fun i => gauss (σ (.inl i)) (u' (.inl i)))
    (fun i => gauss (σ (.inr i)) (u (.inr i))) fun i => gauss (σ (.inr i)) (u' (.inr i))).trans ?_
  rw [mul_sum, Fintype.sum_sum_type]
  exact add_le_add (sum_le_sum fun i _ => one _) (sum_le_sum fun i _ => one _)
theorem key_near {a1 a2 : ℝ} (h1 : 2 ≤ a1) (h2 : 2 ≤ a2) (u u' : Vec 5 ℝ × Vec 6 ℝ) {G : Pair → ℝ≥0∞} (hG : ∀ z, G z ≤ 1) :
    mean (conv Stock.key (restAt a1 a2 u)) G ≤ mean (conv Stock.key (restAt a1 a2 u')) G +
      .ofReal (40 * ∑ i, |joined u i - joined u' i|) := by
  refine (mean_le_add_excess _ (conv Stock.key (restAt a1 a2 u')) hG).trans (add_le_add_right (excess_le_ofReal ?_) _)
  rw [conv_restAt, conv_restAt, mul_sum, Fintype.sum_sum_type]
  exact (statDist_indep₂ ..).trans (add_le_add (sum_le_sum fun i _ => statDist_split_centre h1 _ _)
    (sum_le_sum fun i _ => statDist_split_centre h2 _ _))
theorem measurable_cut (p : ℕ) : Measurable fun e : ℝ => ⌊2 ^ p * e⌋ := Int.measurable_floor.comp (measurable_const_mul _)
theorem measurable_floors (p : ℕ) : Measurable (floors p) :=
  (Measurable.of_eval fun i => (measurable_cut p).comp ((measurable_pi_apply i).comp measurable_fst)).prodMk
    (Measurable.of_eval fun i => (measurable_cut p).comp ((measurable_pi_apply i).comp measurable_snd))
theorem cell_apply (p : ℕ) (σ : ℝ) (j : ℤ) : cell p σ j = gaussianReal 0 (σ ^ 2).toNNReal {e | ⌊2 ^ p * e⌋ = j} := by
  rw [cell, Measure.toPMF_apply, Measure.map_apply (measurable_cut p) (measurableSet_singleton j)]; rfl
theorem mean_cells (p : ℕ) (a1 a2 : ℝ) (F : Pair → ℝ≥0∞) :
    mean (cells p a1 a2) F = ∫⁻ e, F (floors p e) ∂(normal 5 a1).prod (normal 6 a2) := by
  rw [← lintegral_map (measurable_of_countable F) (measurable_floors p), lintegral_countable', mean]
  refine tsum_congr fun z => ?_
  have e : floors p ⁻¹' {z} = (Set.univ.pi fun i => {e | ⌊2 ^ p * e⌋ = z.1 i}) ×ˢ Set.univ.pi fun i => {e | ⌊2 ^ p * e⌋ = z.2 i} := by
    ext e; simp [floors, Prod.ext_iff, funext_iff]
  rw [Measure.map_apply (measurable_floors p) (measurableSet_singleton z), e, Measure.prod_prod, normal, normal,
    Measure.pi_pi, Measure.pi_pi, cells, indep₂_apply, mul_comm]
  simp only [cell_apply]
theorem lintegral_std {F : Copy → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ g, F g ∂stdGaussian Copy = ∫⁻ e, F (WithLp.toLp 2 (joined e)) ∂(normal 5 1).prod (normal 6 1) := by
  have m : Measurable (WithLp.toLp 2 : (Place → ℝ) → Copy) := (PiLp.continuous_toLp 2 _).measurable
  rw [← map_pi_eq_stdGaussian, lintegral_map hF m]
  have h := measurePreserving_sumPiEquivProdPi_symm (X := fun _ : Place => ℝ) fun _ => gaussianReal 0 1
  rw [← h.lintegral_comp (f := fun x => F (WithLp.toLp 2 x)) (hF.comp m)]
  simp only [normal, one_pow, Real.toNNReal_one]
  refine lintegral_congr fun e => congrArg (fun x => F (WithLp.toLp 2 x)) (funext fun i => ?_)
  cases i <;> rfl
theorem cut_near (p : ℕ) (x : ℝ) : |(⌊2 ^ p * x⌋ : ℝ) / 2 ^ p - x| ≤ 1 / 2 ^ p := by
  have q : (0 : ℝ) < 2 ^ p := by positivity
  rw [div_sub' q.ne', abs_div, abs_of_pos q]
  refine div_le_div_of_nonneg_right (abs_le.2 ⟨?_, ?_⟩) q.le <;> linarith [Int.floor_le (2 ^ p * x), Int.lt_floor_add_one (2 ^ p * x)]
theorem round_cut {p : ℕ} (hp : 0 < p) (x : ℝ) : round ((⌊2 ^ p * x⌋ : ℝ) / 2 ^ p) = round x := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  have q : (0 : ℝ) < 2 ^ (n + 1) := by positivity
  rw [_root_.round_eq, _root_.round_eq, Int.floor_eq_iff, Nat.succ_eq_add_one]
  have l := Int.floor_le (x + 1 / 2); have r := Int.lt_floor_add_one (x + 1 / 2)
  have a : (⌊2 ^ (n + 1) * x⌋ : ℝ) / 2 ^ (n + 1) ≤ x := by
    rw [div_le_iff₀ q, mul_comm]; exact Int.floor_le _
  have b : 2 ^ n * (2 * ⌊x + 1 / 2⌋ - 1) ≤ ⌊(2 : ℝ) ^ (n + 1) * x⌋ := Int.le_floor.2 (by
    push_cast; rw [pow_succ, mul_assoc]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  have c : (⌊x + 1 / 2⌋ : ℝ) - 1 / 2 ≤ ⌊(2 : ℝ) ^ (n + 1) * x⌋ / 2 ^ (n + 1) := by
    rw [le_div_iff₀ q]
    have : ((2 ^ n * (2 * ⌊x + 1 / 2⌋ - 1) : ℤ) : ℝ) ≤ ⌊(2 : ℝ) ^ (n + 1) * x⌋ := Int.cast_le.2 b
    push_cast at this
    exact le_trans (le_of_eq (by ring)) this
  exact ⟨by linarith, by linarith⟩
theorem grid_near (p : ℕ) (e : Vec 5 ℝ × Vec 6 ℝ) (i : Place) : |joined (gridPoint p (floors p e)) i - joined e i| ≤ 1 / 2 ^ p := by
  cases i <;> exact cut_near p _
theorem frac_near {p : ℕ} (hp : 0 < p) (e : Vec 5 ℝ × Vec 6 ℝ) (i : Place) :
    |joined (fracPart (gridPoint p (floors p e))) i - joined (fracPart e) i| ≤ 1 / 2 ^ p := by
  have k (x : ℝ) : |(⌊2 ^ p * x⌋ : ℝ) / 2 ^ p - round ((⌊2 ^ p * x⌋ : ℝ) / 2 ^ p) - (x - round x)| ≤ 1 / 2 ^ p := by
    rw [round_cut hp, sub_sub_sub_cancel_right]; exact cut_near p x
  cases i <;> exact k _
end Flurry.Bridged
