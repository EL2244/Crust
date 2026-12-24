import Flurry.Proof.HintValue
import Common.MLDSA
import Common.Tools.GaussMeasure
import Common.Dist
import Common.Hardness
import Common.Oracle
import Common.Prog
import Common.Tools.GaussBand
import Common.Tools.GaussTheta
import Common.Tools.GaussRound
import Common.Tools.Mean
import Common.Basic

/-! # The bridge: the simulator's value, averaged over its state, is within a factor of the machine's -/

noncomputable section
open MeasureTheory ProbabilityTheory Matrix Classical Function
open scoped ENNReal

open Common
namespace Flurry.Bridged
open Common.Gauss

theorem measurable_round {X : Type} [MeasurableSpace X] {α : ℝ} (hα : α ≠ 0) {H : Pair → X → ℝ≥0∞}
    (hH : ∀ z, Measurable (H z)) :
    Measurable fun p : E Place × X => mean (around (fun _ => α) p.1) fun z => H z p.2 := by
  simp_rw [mean_around fun _ => hα, lintegral_countable', D_singleton]
  refine Measurable.tsum fun z => ((hH _).comp measurable_snd).mul ?_
  exact ENNReal.measurable_ofReal.comp (Finset.measurable_prod _ fun i _ => (measurable_dpm _ _).comp (by fun_prop))

variable (M : Machine)

theorem root_pos {x : Ask} (hx : 0 < x.k) : (1 : ℝ) ≤ √x.k := Real.one_le_sqrt.2 (by exact_mod_cast hx)

/-- What follows a hint, as a function of the draw u and of the new state. -/
def next (k : Option Pair → Pl) (T : Tab) (b : Precision) (x : Ask) (p : E Place × E Place) : ℝ≥0∞ :=
  mean (around (fun _ => 2 * √x.k) p.1) fun z => bridged M (k (some z)) T (M.less x b) p.2

theorem bridged_hint (k : Option Pair → Pl) (T b V) (x : Ask) : bridged M (.ask (.inr x) k) T b V =
    if M.Takes x b then ∫⁻ u, next M k T b x (u, V - app ((times₂ x.c)ᵀ * diagonal (M.noise x)⁻¹) u)
        ∂N (app (times₂ x.c * b⁻¹) V) (diagonal (M.noise x) - times₂ x.c * b⁻¹ * (times₂ x.c)ᵀ)
    else bridged M (k none) T b V := by
  rw [bridged]; rfl

theorem measurable_draw (A B S : Matrix Place Place ℝ) {F : E Place × E Place → ℝ≥0∞} (hF : Measurable F) :
    Measurable fun V => ∫⁻ u, F (u, V - app A u) ∂N (app B V) S := by
  have e : ∀ V, ∫⁻ u, F (u, V - app A u) ∂N (app B V) S = ∫⁻ u, F (app B V + u, V - app A (app B V + u)) ∂N 0 S :=
    fun V => lintegral_shift _ _ (F := fun u => F (u, V - app A u))
      (hF.comp (measurable_id.prodMk (measurable_const.sub (continuous_app _).measurable)))
  simp_rw [e]
  have c : Continuous fun p : E Place × E Place => app B p.1 + p.2 :=
    ((continuous_app B).comp continuous_fst).add continuous_snd
  exact Measurable.lintegral_prod_right' (f := fun p : E Place × E Place =>
    F (app B p.1 + p.2, p.1 - app A (app B p.1 + p.2)))
    (hF.comp (c.prodMk (continuous_fst.sub ((continuous_app A).comp c))).measurable)

theorem measurable_bridged (p : Pl) : ∀ T b, Measurable (bridged M p T b) := by
  induction p with
  | ret a => intro T b; exact measurable_const
  | draw p k ih => intro T b; exact measurable_mean p fun x => ih x T b
  | ask x k ih =>
    intro T b
    rcases x with y | x
    · cases hT : T y with
      | some o =>
        have : bridged M (.ask (.inl y) k) T b = bridged M (k o) T b := funext fun V => by rw [bridged, hT]
        rw [this]; exact ih o T b
      | none =>
        have : bridged M (.ask (.inl y) k) T b = fun V => mean (unif Out) fun o =>
          bridged M (k o) (update T y (some o)) b V := funext fun V => by rw [bridged, hT]
        rw [this]; exact measurable_mean _ fun o => ih o _ b
    · rw [funext fun V => bridged_hint M k T b V x]
      by_cases hx : M.Takes x b
      · simp only [if_pos hx]
        exact measurable_draw _ _ _ (measurable_round (by linarith [root_pos hx.1]) fun z => ih _ _ _)
      · simp only [if_neg hx]; exact ih none T b

theorem measurable_next (k : Option Pair → Pl) (T b) {x : Ask} (hx : 0 < x.k) : Measurable (next M k T b x) :=
  measurable_round (by linarith [root_pos hx]) fun _ => measurable_bridged M _ _ _

theorem r0_anti {α : ℝ} (hα : 2 ≤ α) (m : ℕ) : logBand α m ≤ logBand 2 m := by
  have h1 := delta_antitone two_pos hα
  have h2 := one_sub_delta_pos (α := 2) (by norm_num)
  have h3 := delta_nonneg α
  unfold logBand
  refine mul_le_mul_of_nonneg_left (Real.log_le_log (div_pos (by linarith) (by linarith)) ?_) (Nat.cast_nonneg _)
  exact div_le_div₀ (by linarith) (by linarith) h2 (by linarith)

theorem card_place : Fintype.card Place = 2816 := by simp [Place]

/-- Rounding a continuous draw against a discrete Gaussian draw, both ways. -/
theorem round_within (h : ∀ T, 2 < (M.row T).σ1 ∧ 2 < (M.row T).σ2) {x : Ask} (hx : 0 < x.k) (μ : E Place)
    (H : Pair → ℝ≥0∞) : let c := ENNReal.ofReal (Real.exp (logBand 2 2816))
    let l := mean (around (wid M x) μ) H
    let r := ∫⁻ u, mean (around (fun _ => 2 * √x.k) u) H ∂N μ (diagonal (M.noise x))
    l ≤ c * r ∧ r ≤ c * l := by
  intro c l r
  have h1 := root_pos hx
  have hk : √(x.k : ℝ) ^ 2 = x.k := Real.sq_sqrt (Nat.cast_nonneg _)
  have hw : ∀ i, 2 * √x.k ≤ wid M x i := by
    rintro (i | i) <;> simp only [wid, perBlock, Sum.elim_inl, Sum.elim_inr] <;> nlinarith [h x.T]
  have hs := discrete_near_rounded (α := 2 * √x.k) (sg := wid M x) (by linarith) hw μ
  have hd : (fun i => wid M x i ^ 2 - (2 * √x.k) ^ 2) = M.noise x := by
    funext i
    rcases i with i | i <;> simp only [wid, perBlock, Machine.noise, Sum.elim_inl, Sum.elim_inr, mul_pow, hk] <;> ring
  rw [hd] at hs
  have hl : l = ∫⁻ z, H (pair z) ∂Dz (wid M x) μ := mean_around (fun i => by linarith [hw i]) _ _
  have hr : r = ∫⁻ z, H (pair z) ∂(RR (2 * √x.k) ∘ₘ N μ (diagonal (M.noise x))) := by
    rw [Measure.lintegral_bind (RR _).measurable.aemeasurable (measurable_of_countable _).aemeasurable]
    exact lintegral_congr fun u => mean_around (fun _ => by linarith) _ _
  have hc : ENNReal.ofReal (Real.exp (logBand (2 * √x.k) (Fintype.card Place))) ≤ c :=
    ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (card_place ▸ r0_anti (by linarith) _))
  rw [hl, hr]
  exact ⟨((lintegral_mono' hs.1 le_rfl).trans_eq (lintegral_smul_measure _ _)).trans (mul_le_mul_left hc _),
    ((lintegral_mono' hs.2 le_rfl).trans_eq (lintegral_smul_measure _ _)).trans (mul_le_mul_left hc _)⟩

/-- The cost of rounding n hints. -/
def cost (n : ℕ) : ℝ≥0∞ := .ofReal (Real.exp (logBand 2 2816 * n))

theorem cost_step (n : ℕ) : ENNReal.ofReal (Real.exp (logBand 2 2816)) * cost n = cost (n + 1) := by
  rw [cost, cost, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  push_cast; congr 2; ring
theorem cost_mono {n m : ℕ} (h : n ≤ m) : cost n ≤ cost m := ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2
  (mul_le_mul_of_nonneg_left (by exact_mod_cast h) (logBand_nonneg (by norm_num) _)))

theorem noise_pos (h : ∀ T, 2 < (M.row T).σ1 ∧ 2 < (M.row T).σ2) {x : Ask} (hx : 0 < x.k) (i : Place) :
    0 < M.noise x i := by
  have hk : (0 : ℝ) < x.k := by exact_mod_cast hx
  rcases i with i | i <;> simp only [Machine.noise, perBlock, Sum.elim_inl, Sum.elim_inr] <;>
    exact mul_pos hk (by nlinarith [h x.T])

theorem within (h : ∀ T, 2 < (M.row T).σ1 ∧ 2 < (M.row T).σ2) (s : Pair) (p : Pl) :
    ∀ (n : ℕ) T (b : Precision), b.PosDef → Law.Calls Sum.isRight p n →
    value M s p T b ≤ cost n * ∫⁻ V, bridged M p T b V ∂N (app b (flat s)) b ∧
    ∫⁻ V, bridged M p T b V ∂N (app b (flat s)) b ≤ cost n * value M s p T b := by
  induction p with
  | ret a =>
    intro n T b _ _
    have h1 : 1 ≤ cost n := ENNReal.one_le_ofReal.2 (Real.one_le_exp
      (mul_nonneg (logBand_nonneg (by norm_num) _) (Nat.cast_nonneg _)))
    simp only [value, bridged, lintegral_const, measure_univ, mul_one]
    exact ⟨le_mul_of_one_le_left' h1, le_mul_of_one_le_left' h1⟩
  | draw p k ih =>
    intro n T b hb hn
    simp only [value, bridged]
    rw [lintegral_mean _ _ fun x => measurable_bridged M _ _ _, ← mean_mul, ← mean_mul]
    exact ⟨mean_mono _ fun x hx => (ih x n T b hb (hn x hx)).1, mean_mono _ fun x hx => (ih x n T b hb (hn x hx)).2⟩
  | ask x k ih =>
    intro n T b hb hn
    rcases x with y | x
    · simp only [value, bridged]
      cases hT : T y with
      | some o => exact ih o n T b hb (hn.2 o)
      | none =>
        simp only []
        rw [lintegral_mean _ _ fun x => measurable_bridged M _ _ _, ← mean_mul, ← mean_mul]
        exact ⟨mean_mono _ fun x _ => (ih x n _ b hb (hn.2 x)).1, mean_mono _ fun x _ => (ih x n _ b hb (hn.2 x)).2⟩
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := Nat.exists_eq_add_of_le' hn.1
      have hm : ∀ r, Law.Calls Sum.isRight (k r) m := hn.2
      simp only [bridged_hint]
      rw [value]
      by_cases hx : M.Takes x b
      · simp only [if_pos hx]
        have ho := hx.2
        rw [step hb _ (noise_pos M h hx.1) ho.posSemidef _ (measurable_next M k T b hx.1), app_flat]
        have e : ∀ u, ∫⁻ V, next M k T b x (u, V) ∂N (app (M.less x b) (flat s)) (M.less x b) =
            mean (around (fun _ => 2 * √x.k) u) fun z => ∫⁻ V, bridged M (k (some z)) T
              (M.less x b) V ∂N (app (M.less x b) (flat s)) (M.less x b) :=
          fun u => lintegral_mean _ (around (fun _ => 2 * √x.k) u) (g := fun V z => bridged M (k (some z)) T
            (M.less x b) V) fun z => measurable_bridged M _ _ _
        refine Eq.mpr (congrArg (fun y => _ ≤ _ * y ∧ y ≤ _) (lintegral_congr e)) ?_
        have r := round_within M h hx.1 (flat (scale₂ x.c s)) fun z => ∫⁻ V, bridged M (k (some z)) T
              (M.less x b) V ∂N (app (M.less x b) (flat s)) (M.less x b)
        rw [← cost_step]
        constructor
        · refine (mean_mono _ fun z _ => (ih (some z) m T _ ho (hm _)).1).trans ?_
          rw [mean_mul]
          refine (mul_le_mul_right r.1 _).trans ?_
          rw [← mul_assoc, mul_comm (cost m)]
        · refine r.2.trans ?_
          refine (mul_le_mul_right (mean_mono _ fun z _ => (ih (some z) m T _ ho (hm _)).2) _).trans ?_
          rw [mean_mul, ← mul_assoc]
      · simp only [if_neg hx]
        have := ih none m T b hb (hm _)
        exact ⟨this.1.trans (mul_le_mul_left (cost_mono m.le_succ) _), this.2.trans (mul_le_mul_left (cost_mono m.le_succ) _)⟩

end Flurry.Bridged
