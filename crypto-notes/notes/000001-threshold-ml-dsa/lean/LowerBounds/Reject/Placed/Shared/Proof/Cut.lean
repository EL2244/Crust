import LowerBounds.Reject.Discrete.Witness.Cut
import Common.Tools.Mean
/-! # A local cut whose moments are bounded in the mean over the data

The error is then counted against the honest pass rate, since the other parties may pass only under unlucky data. -/
noncomputable section
namespace LowerBounds.Reject.Placed.Shared
open MeasureTheory ProbabilityTheory Real Finset Function Common LowerBounds.Reject.Discrete
open Gauss (hell hell_mul hell_cut le_cut_add)
open scoped ENNReal

variable {T R n : ℕ} {D : Type}

/-- A product exceeds another by at most what each factor adds. -/
theorem pow_le_prod_add {ι : Type} (S : Finset ι) {a : ℝ≥0∞} {m e : ι → ℝ≥0∞} (ha : a ≤ 1) (hm : ∀ i, m i ≤ 1)
    (h : ∀ i, a ≤ m i + e i) : a ^ #S ≤ ∏ i ∈ S, m i + ∑ i ∈ S, e i := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    rw [card_insert_of_notMem hi, prod_insert hi, sum_insert hi, pow_succ']
    calc a * a ^ #S ≤ (m i + e i) * a ^ #S := mul_le_mul_left (h i) _
      _ = m i * a ^ #S + e i * a ^ #S := add_mul _ _ _
      _ ≤ m i * (∏ i ∈ S, m i + ∑ i ∈ S, e i) + e i * 1 :=
          add_le_add (mul_le_mul_right ih _) (mul_le_mul_right (pow_le_one' ha _) _)
      _ ≤ m i * ∏ i ∈ S, m i + 1 * ∑ i ∈ S, e i + e i * 1 := by
          rw [mul_add]; exact add_le_add (add_le_add le_rfl (mul_le_mul_left (hm i) _)) le_rfl
      _ = _ := by ring

theorem mean_add_sum (p : PMF D) (f : D → ℝ≥0∞) (e : Fin T → D → ℝ≥0∞) :
    mean p (fun d => f d + ∑ j, e j d) = mean p f + ∑ j, mean p (e j) := by
  simp only [mean, mul_add, ENNReal.tsum_add, mul_sum]
  rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable]

/-- Each party keeps its state with chance `min 1 (f state)`, where the mass of the piece times `f` is free of the key part. -/
theorem meanCut {M : Model T R n D} (h : M.PiecesOk) (f : Fin T → D → State R n → ℝ) (W : Fin T → D → Vec R n → ℝ)
    {a e ε : ℝ} {s : ℕ} (f0 : ∀ j d x, 0 ≤ f j d x) (hs : 0 < s) (hε : 0 ≤ ε) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (he0 : 0 ≤ e)
    (hl : ∀ d x, M.acc d x = ∏ j, min 1 (f j d (x j)))
    (hW : ∀ j d z u, M.mass j (z - M.mul d u) * f j d (u, z - M.mul d u) = W j d z)
    (h1 : ∀ j d, ENNReal.ofReal a ≤ ∫⁻ x, ENNReal.ofReal (f j d x) ∂M.stateDist j)
    (h2 : ∀ j, mean M.data (fun d => ∫⁻ x, ENNReal.ofReal (f j d x ^ (s + 1)) ∂M.stateDist j) ≤ ENNReal.ofReal e)
    (he : e / (exp 1 * s) ^ 2 ≤ ε * (a ^ T - T * e)) :
    M.TestOk ∧ M.KeyFree ε ∧ ENNReal.ofReal (a ^ T - T * e) ≤ M.passHonest := by
  have l0 : ∀ j d x, 0 ≤ min 1 (f j d x) := fun j d x => le_min zero_le_one (f0 j d x)
  have hp : ENNReal.ofReal (a ^ T - T * e) ≤ M.passHonest := by
    rw [ENNReal.ofReal_sub _ (by positivity), tsub_le_iff_right, ENNReal.ofReal_pow ha0]
    have step : ∀ d, ENNReal.ofReal a ^ T ≤ ∫⁻ x, ENNReal.ofReal (M.acc d x) ∂M.playDist (fun _ => honest) d +
        ∑ j, ∫⁻ x, ENNReal.ofReal (f j d x ^ (s + 1)) ∂M.stateDist j := fun d => by
      simp_rw [Model.playDist_honest, hl d, ENNReal.ofReal_prod_of_nonneg fun j _ => l0 j d _]
      rw [Gauss.lintegral_pi_prod M.stateDist (f := fun j x => ENNReal.ofReal (min 1 (f j d x)))
        fun j => measurable_of_countable _]
      have := pow_le_prod_add (univ : Finset (Fin T)) (a := ENNReal.ofReal a)
        (m := fun j => ∫⁻ x, ENNReal.ofReal (min 1 (f j d x)) ∂M.stateDist j)
        (e := fun j => ∫⁻ x, ENNReal.ofReal (f j d x ^ (s + 1)) ∂M.stateDist j) (ENNReal.ofReal_le_one.2 ha1)
        (fun j => lintegral_le_const (c := 1) (ae_of_all _ fun x => ENNReal.ofReal_le_one.2 (min_le_left _ _)))
        fun j => (h1 j d).trans (by
          rw [← lintegral_add_left (measurable_of_countable _)]
          exact lintegral_mono fun x => (ENNReal.ofReal_le_ofReal (le_cut_add (f0 j d x) s)).trans ENNReal.ofReal_add_le)
      rwa [card_univ, Fintype.card_fin] at this
    refine (Gauss.Model.le_mean (p := M.data) step).trans ?_
    rw [mean_add_sum]
    refine add_le_add le_rfl ((sum_le_sum fun j _ => h2 j).trans (le_of_eq ?_))
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg T),
      ENNReal.ofReal_natCast]
  refine ⟨fun d x => ?_, fun j B hB hj => ?_, hp⟩
  · rw [hl]; exact ⟨prod_nonneg fun j _ => l0 j d _, prod_le_one₀ (fun j _ => l0 j d _) fun j _ => min_le_left _ _⟩
  let c : D → (Fin T → State R n) → ℝ := fun d x => ∏ i ∈ univ.erase j, min 1 (f i d (x i))
  have c0 : ∀ d x, 0 ≤ c d x := fun d x => prod_nonneg fun i _ => l0 i d _
  have c1 : ∀ d x, c d x ≤ 1 := fun d x => prod_le_one₀ (fun i _ => l0 i d _) fun i _ => min_le_left _ _
  have ha : ∀ d x y, M.acc d (update x j y) = c d x * min 1 (f j d y) := fun d x y => by
    rw [hl]; exact Gauss.Model.prod_update (fun i y => min 1 (f i d y)) x j y
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have hq : (0 : ℝ) < (exp 1 * s) ^ 2 := by positivity
  have err : ∀ d x, ∫⁻ u, ∑' z, ENNReal.ofReal (hell (M.passMass j d x u z) (c d x * W j d z)) ∂M.keyDist j ≤
      ENNReal.ofReal ((exp 1 * s) ^ 2)⁻¹ * ∫⁻ y, ENNReal.ofReal (f j d y ^ (s + 1)) ∂M.stateDist j := fun d x => by
    rw [M.lintegral_stateDist j d, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun u => ?_
    rw [← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun z => ?_
    have hm := (Model.mass_pos j h (z - M.mul d u)).le
    have hf := f0 j d (u, z - M.mul d u)
    rw [← Model.ofReal_mass, ← ENNReal.ofReal_mul hm, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have e1 : hell (M.passMass j d x u z) (c d x * W j d z) = c d x * M.mass j (z - M.mul d u) *
        hell (min 1 (f j d (u, z - M.mul d u))) (f j d (u, z - M.mul d u)) := by
      rw [← hell_mul (mul_nonneg (c0 d x) hm), Model.passMass, ha, ← hW j d z u, Model.mass]
      congr 1 <;> ring
    rw [e1]
    calc _ ≤ 1 * M.mass j (z - M.mul d u) * (f j d (u, z - M.mul d u) ^ (s + 1) / (exp 1 * s) ^ 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_right (c1 d x) hm) (hell_cut hf hs) (sq_nonneg _) (by positivity)
      _ = _ := by field_simp
  refine ⟨fun d x z => c d x * W j d z, le_trans (Gauss.Model.mean_le_mul (c := ENNReal.ofReal ((exp 1 * s) ^ 2)⁻¹)
    (g := fun d => ∫⁻ y, ENNReal.ofReal (f j d y ^ (s + 1)) ∂M.stateDist j) fun d => ?_) ?_⟩
  · have := Model.prob_play d hB
    exact lintegral_le_const (ae_of_all _ (err d))
  refine (mul_le_mul_right (h2 j) _).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity), ← div_eq_inv_mul]
  refine (ENNReal.ofReal_le_ofReal he).trans ?_
  rw [ENNReal.ofReal_mul hε]
  exact mul_le_mul_right (hp.trans (le_max_left _ _)) _

end LowerBounds.Reject.Placed.Shared
