import Flurry.Statement.OneSample
import Flurry.Proof.HintStep
import Common.Tools.GaussHintOne
import Common.Laws
import Common.Dist
import Common.MLDSA
import Common.Tools.GaussMeasure
import Common.Prog
import Common.Tools.GaussVec
import Common.Tools.GaussMass
import Common.Hardness
import Common.Basic
import Common.Oracle
import Common.Tools.Mean

/-! # The bridge: means over any distribution, rounding on both parts, and the machine's value -/

noncomputable section
open MeasureTheory ProbabilityTheory Matrix Classical Function
open scoped ENNReal

open Common
namespace Flurry.Bridged
open Common.Gauss

variable {α X : Type}

theorem mean_support (p : PMF α) (f : α → ℝ≥0∞) : mean p f = ∑' b : p.support, p b * f b := by
  refine (tsum_subtype_eq_of_support_subset (f := fun b => p b * f b) fun b hb => ?_).symm
  exact fun h => hb (by simp [h])
theorem measurable_mean [MeasurableSpace X] (p : PMF α) {g : X → α → ℝ≥0∞} (hg : ∀ a, Measurable fun e => g e a) :
    Measurable fun e => mean p (g e) := by
  have := p.support_countable.to_subtype
  simp_rw [mean_support]
  exact Measurable.tsum fun a => (hg a).const_mul _
theorem lintegral_mean [MeasurableSpace X] (μ : Measure X) (p : PMF α) {g : X → α → ℝ≥0∞}
    (hg : ∀ a, Measurable fun e => g e a) : ∫⁻ e, mean p (g e) ∂μ = mean p fun a => ∫⁻ e, g e a ∂μ := by
  have := p.support_countable.to_subtype
  simp_rw [mean_support]
  rw [lintegral_tsum (f := fun (a : p.support) e => p a * g e a) fun a => ((hg a).const_mul _).aemeasurable]
  exact tsum_congr fun a => lintegral_const_mul _ (hg a)

def pair (z : Place → ℤ) : Pair := (fun i => z (.inl i), fun i => z (.inr i))
def flat (s : Pair) : E Place := WithLp.toLp 2 fun i => ((Sum.elim s.1 s.2 i : ℤ) : ℝ)

theorem mean_around' (σ u : Place → ℝ) (G : Pair → ℝ≥0∞) : mean (around σ u) G =
    mean (each _ fun i => gauss (σ (.inl i)) (u (.inl i))) fun a =>
      mean (each _ fun i => gauss (σ (.inr i)) (u (.inr i))) fun b => G (a, b) := by
  simp [around]
theorem mean_around {σ : Place → ℝ} (hσ : ∀ i, σ i ≠ 0) (u : Place → ℝ) (G : Pair → ℝ≥0∞) :
    mean (around σ u) G = ∫⁻ z, G (pair z) ∂D σ u := by
  rw [mean_around', lintegral_countable', ← (Equiv.sumArrowEquivProdArrow _ _ ℤ).symm.tsum_eq, ENNReal.tsum_prod']
  unfold mean
  refine tsum_congr fun a => ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun b => ?_
  rw [D_singleton, ENNReal.ofReal_prod_of_nonneg fun i _ => dpm_nonneg _ _ _, Fintype.prod_sum_type, each_eq, each_eq]
  simp only [ofReal_dpm (hσ _)]
  have : pair ((Equiv.sumArrowEquivProdArrow _ _ ℤ).symm (a, b)) = (a, b) := rfl
  rw [this, ← mul_assoc, mul_comm]
  rfl

theorem times_mulVec {n : ℕ} (c : Fin 256 → ℤ) (y : Vec n ℝ) : times n c *ᵥ y = scale c y := by
  funext p
  simp only [mulVec, dotProduct, times, Matrix.of_apply, scale, ringMul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
  rw [Finset.sum_ite_eq]
  simp
theorem times₂_mulVec (c : Fin 256 → ℤ) (y : Place → ℝ) :
    times₂ c *ᵥ y = Sum.elim (scale c fun i => y (.inl i)) (scale c fun i => y (.inr i)) := by
  rw [times₂, fromBlocks_mulVec]
  simp only [zero_mulVec, add_zero, zero_add, times_mulVec]
  rfl
theorem scale_cast' {n : ℕ} (c : Fin 256 → ℤ) (s : Vec n ℤ) (k : Fin (n * 256)) :
    scale c (fun k => (s k : ℝ)) k = ((scale c s k : ℤ) : ℝ) := by
  simp only [scale, ringMul]
  push_cast
  refine Finset.sum_congr rfl fun e _ => ?_
  split_ifs <;> ring
theorem app_flat (c : Fin 256 → ℤ) (s : Pair) : app (times₂ c) (flat s) = flat (scale₂ c s) := by
  ext i
  rcases i with i | i <;> simp [app, flat, times₂_mulVec, scale₂, scale_cast']

theorem mean_each_shift {m : ℕ} {s : ℝ} (hs : s ≠ 0) (t : Fin m → ℤ) (G : (Fin m → ℤ) → ℝ≥0∞) :
    mean (each m fun _ => gauss s) (fun r => G (t + r)) = mean (each m fun k => gauss s (t k)) G := by
  unfold mean
  rw [← (Equiv.addLeft t).tsum_eq fun z => (each m fun k => gauss s (t k) : PMF _) z * G z]
  refine tsum_congr fun r => ?_
  simp only [each_eq, Equiv.coe_addLeft, Pi.add_apply, ← gauss_shift hs, add_sub_cancel_left]
theorem mean_gauss₂_shift {s1 s2 : ℝ} (h1 : s1 ≠ 0) (h2 : s2 ≠ 0) (t : Pair) (G : Pair → ℝ≥0∞) :
    mean (gauss₂ s1 s2) (fun r => G (t + r)) = mean (around (perBlock s1 s2) (flat t)) G := by
  rw [Gauss.mean_gauss₂, mean_around']
  refine Eq.trans ?_ (mean_each_shift h1 t.1 fun a => mean (each _ fun k => gauss s2 (t.2 k)) fun b => G (a, b))
  exact congrArg _ (funext fun a => mean_each_shift h2 t.2 fun b => G (t.1 + a, b))

abbrev Pl := Beside (fun _ : Ask => Option Pair) Prop
abbrev Tab := Bytes → Option Out
variable (M : Machine)
/-- The widths of a sum of k nonces. -/
def wid (x : Ask) : Place → ℝ := perBlock ((M.row x.T).σ1 * √x.k) ((M.row x.T).σ2 * √x.k)
/-- The probability that a player accepts against the machine with the secret s. -/
def value (s : Pair) : Pl → Tab → Precision → ℝ≥0∞
  | .ret a, _, _ => if a then 1 else 0
  | .draw p k, T, b => mean p fun x => value s (k x) T b
  | .ask (.inl y) k, T, b => match T y with
    | some o => value s (k o) T b
    | none => mean (unif Out) fun o => value s (k o) (update T y (some o)) b
  | .ask (.inr x) k, T, b => if M.Takes x b then
      mean (around (wid M x) (flat (scale₂ x.c s))) fun z => value s (k (some z)) T (M.less x b)
    else value s (k none) T b

theorem wid_ne (h : ∀ T, 2 < (M.row T).σ1 ∧ 2 < (M.row T).σ2) {x : Ask} (hx : 0 < x.k) :
    (M.row x.T).σ1 * √x.k ≠ 0 ∧ (M.row x.T).σ2 * √x.k ≠ 0 := by
  have h0 : (0 : ℝ) < √x.k := Real.sqrt_pos.2 (by exact_mod_cast hx)
  have := h x.T
  exact ⟨(mul_pos (by linarith) h0).ne', (mul_pos (by linarith) h0).ne'⟩

theorem law_beside (h : ∀ T, 2 < (M.row T).σ1 ∧ 2 < (M.row T).σ2) (s : Pair) (p : Pl) :
    ∀ T b, law (beside (M.hint s) p b) T True = value M s p T b := by
  induction p with
  | ret a =>
    intro T b
    change (PMF.pure a) True = if a then 1 else 0
    by_cases ha : a <;> simp [PMF.pure_apply, ha]
  | draw p k ih =>
    intro T b
    change (p.bind fun x => law (beside (M.hint s) (k x) b) T) True = _
    simp only [PMF.bind_apply, ih _ T b]; rfl
  | ask x k ih =>
    intro T b
    rcases x with y | x
    · change law (.ask y fun o => beside (M.hint s) (k o) b) T True = _
      rw [law, value]
      cases hT : T y with
      | some o => exact ih o T b
      | none => simp only [PMF.bind_apply, ih _ _ b]; rfl
    · change ((M.hint s x b).bind fun r => law (beside (M.hint s) (k r.1) r.2) T) True = _
      rw [PMF.bind_apply, value]
      change mean (M.hint s x b) (fun r => law (beside (M.hint s) (k r.1) r.2) T True) = _
      unfold Machine.hint
      split_ifs with hx
      · rw [mean_map']
        refine Eq.trans (congrArg _ (funext fun r => ih _ T (M.less x b))) ?_
        exact mean_gauss₂_shift (wid_ne M h hx.1).1 (wid_ne M h hx.1).2 _
          fun z => value M s (k (some z)) T (M.less x b)
      · rw [mean_pure']; exact ih none T b

theorem value_le_one (s : Pair) (p : Pl) : ∀ T b, value M s p T b ≤ 1 := by
  induction p with
  | ret a => intro T b; rw [value]; split_ifs <;> simp
  | draw p k ih => intro T b; exact mean_le _ fun x _ => ih x T b
  | ask x k ih =>
    intro T b
    rcases x with y | x
    · rw [value]
      cases hT : T y with
      | some o => exact ih o T b
      | none => exact mean_le _ fun o _ => ih o _ b
    · rw [value]
      split_ifs with hx
      · exact mean_le _ fun z _ => ih _ _ _
      · exact ih none T b

end Flurry.Bridged
