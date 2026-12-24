import Ml87.Glaze.Common.Tools.GaussShift
import Ml87.Glaze.Common.Tools.StatDistBind
import Ml87.Glaze.Common.Tools.Ring
import Ml87.Glaze.Centred.Statement.Offered
import Ml87.Glaze.Centred.Common.Shift
-- A copy of `Glaze.Centred.Proof.Plants.SpreadMass` at the constants of ML-DSA-87.
/-! # The image of a piece has no likely value, also beside its sum with a noise -/
noncomputable section
namespace Glaze.Game.Generated.Plants.Spreading
open Common hiding Vec
open Common.Gauss Function Classical
open Finset hiding image
open scoped ENNReal

/-- Weights of total at most `γ` bound each guess of the residue of `x` from `x + y`. -/
def Hides (p p' : PMF ℤ) (γ : ℝ≥0∞) : Prop := ∃ W : ℤ × ℤ → ℝ≥0∞, ∑' c, W c ≤ γ ∧ ∀ (τ : ℤ → Fq) (g : ℤ → ℝ≥0∞),
  mean p (fun x => mean p' fun y => ind ((x : Fq) = τ (x + y)) * g (x + y)) ≤ ∑' c, W c * g (c.1 + c.2)
theorem mean_tsum {α β : Type} (p : PMF α) (f : α → β → ℝ≥0∞) : mean p (fun a => ∑' c, f a c) = ∑' c, mean p (f · c) := by
  simp only [mean, ← ENNReal.tsum_mul_left]; exact ENNReal.tsum_comm
theorem Hides.each {p p' γ} (h : Hides p p' γ) (n : ℕ) (τ : (Fin n → ℤ) → Fin n → Fq) :
    mean (each n fun _ => p) (fun x => mean (each n fun _ => p') fun y => ind ((fun i => (x i : Fq)) = τ (x + y))) ≤ γ ^ n := by
  obtain ⟨W, tot, hW⟩ := h
  induction n with
  | zero => exact mean_le _ fun _ _ => mean_le _ fun _ _ => (ind_le_one _).trans (pow_zero γ).ge
  | succ n ih =>
    simp only [each_cons, mean_bind, mean_map]
    have e (a b : ℤ) (x y : Fin n → ℤ) : (Fin.cons a x + Fin.cons b y : Fin (n + 1) → ℤ) = Fin.cons (a + b) (x + y) :=
      funext fun i => by cases i using Fin.cases <;> rfl
    calc _ ≤ mean (Common.each n fun _ => p) fun x => mean (Common.each n fun _ => p') fun y => mean p fun a => mean p' fun b =>
          ind ((a : Fq) = τ (Fin.cons (a + b) (x + y)) 0) * ind ((fun i => (x i : Fq)) = Fin.tail (τ (Fin.cons (a + b) (x + y)))) := by
          rw [mean_comm]
          refine mean_mono _ fun x _ => ?_
          simp only [mean_comm p' (Common.each n fun _ => p')]
          rw [mean_comm]
          refine mean_mono _ fun y _ => mean_mono _ fun a _ => mean_mono _ fun b _ => ?_
          rw [← ind_and, e]
          exact ind_mono fun c => ⟨congrFun c 0, funext fun i => congrFun c i.succ⟩
      _ ≤ mean (Common.each n fun _ => p) fun x => mean (Common.each n fun _ => p') fun y =>
          ∑' c, W c * ind ((fun i => (x i : Fq)) = Fin.tail (τ (Fin.cons (c.1 + c.2) (x + y)))) :=
          mean_mono _ fun x _ => mean_mono _ fun y _ => hW (fun c => τ (Fin.cons c (x + y)) 0) fun c => ind (_ = Fin.tail (τ (Fin.cons c (x + y))))
      _ = ∑' c, W c * mean (Common.each n fun _ => p) fun x => mean (Common.each n fun _ => p') fun y =>
          ind ((fun i => (x i : Fq)) = Fin.tail (τ (Fin.cons (c.1 + c.2) (x + y)))) := by
          simp only [mean_tsum, mean_mul]
      _ ≤ ∑' c, W c * γ ^ n := ENNReal.tsum_le_tsum fun c => mul_le_mul_right (ih fun v => Fin.tail (τ (Fin.cons (c.1 + c.2) v))) _
      _ ≤ _ := by rw [ENNReal.tsum_mul_right, pow_succ']; exact mul_le_mul_left tot _
/-- A step of one up in `x` and one down in `y` keeps the sum and changes the residue. -/
theorem hides {p p' : PMF ℤ} {e : ℝ≥0∞} (h : Common.excess (p.map (· + -1)) p ≤ e) (h' : Common.excess (p'.map (· + 1)) p' ≤ e) : Hides p p' ((1 + 2 * e) / 2) := by
  let μ : PMF (ℤ × ℤ) := p.bind fun a => p'.map (a, ·)
  let μ' : PMF (ℤ × ℤ) := (p.map (· + -1)).bind fun a => (p'.map (· + 1)).map (a, ·)
  refine ⟨fun c => (μ c + (μ' c - μ c)) / 2, ?_, fun τ g => ?_⟩
  · simp only [div_eq_mul_inv, ENNReal.tsum_mul_right, ENNReal.tsum_add, PMF.tsum_coe]
    gcongr
    exact (excess_bind_le_add _ _ fun _ _ => (excess_map ..).trans h').trans (by rw [two_mul]; gcongr)
  · let f (c : ℤ × ℤ) := ind ((c.1 : Fq) = τ (c.1 + c.2)) * g (c.1 + c.2)
    have a : mean p (fun x => mean p' fun y => f (x, y)) = mean μ f := by simp [μ]
    have b : mean μ f = mean μ' fun c => f (c.1 + 1, c.2 + -1) := by simp [μ, μ']
    have one (c : ℤ × ℤ) : f c + f (c.1 + 1, c.2 + -1) ≤ g (c.1 + c.2) := by
      simp only [f, show c.1 + 1 + (c.2 + -1) = c.1 + c.2 by ring, ← add_mul]
      refine mul_le_of_le_one_left' ?_
      by_cases x : (c.1 : Fq) = τ (c.1 + c.2)
      · rw [ind_pos x, ind_neg fun y => by rw [← x] at y; simp at y, add_zero]
      · rw [ind_neg x, zero_add]; exact ind_le_one _
    refine a.trans_le ?_
    simp only [div_eq_mul_inv, mul_right_comm _ _ (g _), ENNReal.tsum_mul_right]
    rw [← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (by simp) (by simp), mul_two]
    nth_rewrite 2 [b]
    rw [mean, mean, ← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun c => le_trans ?_ (mul_le_mul_right (one c) _)
    rw [mul_add]
    exact add_le_add (mul_le_mul_left le_self_add _) (mul_le_mul_left le_add_tsub _)
theorem step {c : ℚ} (h : 4 ≤ c) {t : ℤ} (ht : (t : ℝ) ^ 2 = 1) : Common.excess ((gauss √c).map (· + t)) (gauss √c) ≤ 3 / 10 := by
  have h : (4 : ℝ) ≤ c := by exact_mod_cast h
  have s : √(c : ℝ) ≠ 0 := (Real.sqrt_pos.2 (by linarith)).ne'
  have r := renyi_gauss_int s 2 t 0
  rw [Real.sq_sqrt (by linarith), Int.cast_zero, sub_zero, ht] at r
  rw [gauss_map_add s, zero_add]
  refine (excess_le_ofReal (statDist_le_sqrt _ _ (fun x => (gauss_pos s _ x).ne') (R := 34 / 25) (by norm_num) (r.trans (ENNReal.ofReal_le_ofReal ?_)))).trans ?_
  · refine (Real.exp_le_exp.2 (show _ ≤ 1 / 4 by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith)).trans ?_
    exact (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)
  · rw [show (34 / 25 - 1 : ℝ) = (3 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num), show (3 / 5 / 2 : ℝ) = 3 / 10 by norm_num,
      ENNReal.ofReal_div_of_pos (by norm_num)]
    simp
theorem wide_mass {ρ : Row} {v v' : ℚ → ℚ} (h : 4 ≤ v ρ.width.2) (h' : 4 ≤ v' ρ.width.2) (A : Mat) (τ : Pair → Common.Vec 8 Fq) :
    mean (wide ρ v) (fun a => mean (wide ρ v') fun b => ind (image A a = τ (a + b))) ≤ 1 / 2 ^ 600 := by
  simp only [wide, mean_gauss₂]
  refine mean_le _ fun a _ => ?_
  rw [mean_comm]
  refine mean_le _ fun b _ => le_trans (mean_mono _ fun x _ => mean_mono _ fun y _ => ind_mono fun c => ?_)
    (((hides (step h (by simp)) (step h' (by simp))).each _ fun w => τ (a + b, w) - A.app (modq a)).trans ?_)
  · exact eq_sub_of_add_eq' c
  · have e : ((1 + 2 * (3 / 10)) / 2 : ℝ≥0∞) = .ofReal (4 / 5) := by
      rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by simp), ENNReal.toReal_div, ENNReal.toReal_add (by simp) (by finiteness)]
      norm_num
    rw [e, ← ENNReal.ofReal_pow (by norm_num), show (1 / 2 ^ 600 : ℝ≥0∞) = .ofReal (1 / 2 ^ 600) by
      rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num)]; simp]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [show 8 * 256 = 16 * 128 from rfl, pow_mul, show (1 / 2 ^ 600 : ℝ) = (1 / 32) ^ 120 by rw [one_div_pow, show (32 : ℝ) = 2 ^ 5 by norm_num, ← pow_mul]]
    exact (pow_le_pow_left₀ (by positivity) (by norm_num) _).trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by norm_num))
theorem rows_wide : ∀ ρ ∈ rows, ρ.T < ρ.N → 4 ≤ ρ.piece ρ.width.2 ∧ ∀ a ∈ ρ.α₀, 4 ≤ ρ.variance ρ.width.2 (a / ρ.m) := by decide +kernel
/-- **The bound on masses.** All that is used of the laws of a piece and of a noise beside their being distributions. -/
theorem mass {ρ : Row} (row : ρ ∈ rows) (lt : ρ.T < ρ.N) (A : Mat) (τ : Pair → Common.Vec 8 Fq) :
    mean (wide ρ ρ.piece) (fun a => mean (ownNoise ρ) fun b => ind (image A a = τ (if ρ.α₀ = none then 0 else a + b))) ≤ 1 / 2 ^ 600 := by
  obtain ⟨h, h'⟩ := rows_wide ρ row lt
  rcases e : ρ.α₀ with _ | x
  · simpa only [if_true, mean_const] using wide_mass h h A fun _ => τ 0
  · simpa only [ownNoise, e, Option.elim_some, reduceCtorEq, if_false] using wide_mass (v' := (ρ.variance · (x / ρ.m))) h (h' x e) A τ

end Glaze.Game.Generated.Plants.Spreading
