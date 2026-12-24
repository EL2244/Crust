import LowerBounds.Reject.Talk.Proof.Error
import LowerBounds.Reject.Talk.Proof.Linear
import LowerBounds.Reject.Talk.Proof.Sum
import LowerBounds.Reject.Talk.Calls.Proof.Mix
/-! # Chances of views given one party's state -/
noncomputable section
namespace LowerBounds.Reject.Talk
open MeasureTheory ProbabilityTheory Real Function Finset
open LowerBounds.Reject.Gauss (Vec State hell Weights level gain discount rarity)
open scoped ENNReal NNReal

variable {T R n J : ℕ} {D Ω Msg C Γ : Type} [MeasurableSpace D] [MeasurableSpace Ω] [MeasurableSpace Γ]

namespace Setting
variable (S : Setting T R n J D Ω)

/-- The chance of a view given party `j`'s state and the others' holdings, as a mean over `j`'s coins. -/
def given (j : Fin T) (t : (Fin T → Hold R n Ω) → ℝ≥0∞) (x : Fin T → Hold R n Ω) (s : State R n) : ℝ≥0∞ :=
  ∫⁻ ω, t (update x j (s, ω)) ∂S.coins j

variable {S}

theorem measurable_given (hS : S.Ok) (j : Fin T) {t : (Fin T → Hold R n Ω) → ℝ≥0∞} (ht : Measurable t) :
    Measurable fun p : (Fin T → Hold R n Ω) × State R n => S.given j t p.1 p.2 := by
  have := hS.2.1 j
  have h : Measurable fun p : ((Fin T → Hold R n Ω) × State R n) × Ω => t (update p.1.1 j (p.1.2, p.2)) :=
    ht.comp (measurable_update'.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)))
  exact h.lintegral_prod_right'

theorem measurable_density (hS : S.Ok) (j : Fin T) (c : Matrix (Fin n) (Fin n) ℝ) {t : (Fin T → Hold R n Ω) → ℝ≥0∞}
    (ht : Measurable t) : Measurable fun p : ((Fin T → Hold R n Ω) × Vec R n) × Vec R n =>
      S.density j c (S.given j t p.1.1) p.1.2 p.2 := by
  have h0 : Measurable fun p : ((Fin T → Hold R n Ω) × Vec R n) × Vec R n => (p.2, p.1.2) :=
    measurable_snd.prodMk measurable_fst.snd
  have hb : Measurable fun p : ((Fin T → Hold R n Ω) × Vec R n) × Vec R n => (p.1.2, p.2 - S.gauss.mul c p.1.2) :=
    (S.gauss.measurable_back c).comp h0
  exact ((S.gauss.measurable_pieceDensity j).comp hb.snd).mul
    ((measurable_given hS j ht).comp (measurable_fst.fst.prodMk hb)).ennreal_toReal

theorem ofReal_density (hS : S.Ok) (j : Fin T) (c : Matrix (Fin n) (Fin n) ℝ) {t : (Fin T → Hold R n Ω) → ℝ≥0∞}
    (ht : ∀ x, t x ≤ 1) (x : Fin T → Hold R n Ω) (u z : Vec R n) :
    ENNReal.ofReal (S.density j c (S.given j t x) u z) =
      ENNReal.ofReal (S.gauss.pieceDensity j (z - S.gauss.mul c u)) * S.given j t x (u, z - S.gauss.mul c u) := by
  have := hS.2.1 j
  rw [density, ENNReal.ofReal_mul (S.gauss.pieceDensity_nonneg j _), ENNReal.ofReal_toReal]
  exact ne_top_of_le_ne_top ENNReal.one_ne_top ((lintegral_mono fun ω => ht _).trans (by simp))

theorem measurable_err (hS : S.Ok) (j : Fin T) (c : Matrix (Fin n) (Fin n) ℝ) {t : (Fin T → Hold R n Ω) → ℝ≥0∞}
    (ht : Measurable t) {G : (Fin T → Hold R n Ω) × Vec R n → ℝ} (hG : Measurable G) :
    Measurable fun p : ((Fin T → Hold R n Ω) × Vec R n) × Vec R n =>
      ENNReal.ofReal (hell (S.density j c (S.given j t p.1.1) p.1.2 p.2) (G (p.1.1, p.2))) :=
  Gauss.measurable_hell (measurable_density hS j c ht) (hG.comp (measurable_fst.fst.prodMk measurable_snd))

theorem prob_hold (hS : S.Ok) (i : Fin T) : IsProbabilityMeasure ((S.gauss.stateDist i).prod (S.coins i)) := by
  have := hS.2.1 i; infer_instance

theorem lintegral_hold (hS : S.Ok) (i : Fin T) {r : Hold R n Ω → ℝ≥0∞} (hr : Measurable r) :
    ∫⁻ y, r y ∂(S.gauss.stateDist i).prod (S.coins i) = ∫⁻ s, ∫⁻ ω, r (s, ω) ∂S.coins i ∂S.gauss.stateDist i := by
  have := hS.2.1 i; exact lintegral_prod _ hr.aemeasurable

/-- The mean of a product over `I`, given the state of one member. -/
theorem mean_given (hS : S.Ok) {I : Finset (Fin T)} (j : I) {q : (Fin T → Hold R n Ω) → ℝ≥0∞}
    {r : Fin T → Hold R n Ω → ℝ≥0∞} (hr : ∀ i, Measurable (r i)) (hq : ∀ x, q x = ∏ i ∈ I, r i (x i)) (s : State R n) :
    ∫⁻ x, S.given j q x s ∂S.play = (∏ i ∈ univ.erase j, ∫⁻ s, ∫⁻ ω, r i (s, ω) ∂S.coins i ∂S.gauss.stateDist i) *
      ∫⁻ ω, r j (s, ω) ∂S.coins j := by
  have := prob_hold hS
  have e : ∀ x y, q (update x j y) = (∏ i ∈ (univ : Finset I).erase j, r i (x i)) * r j y := fun x y => by
    rw [hq, ← prod_coe_sort I, ← prod_erase_mul _ _ (mem_univ j), update_self]
    refine congrArg (· * _) (prod_congr rfl fun i hi => ?_)
    rw [update_of_ne fun h => ne_of_mem_erase hi (Subtype.ext h)]
  have hj : Measurable fun ω => r j (s, ω) := (hr j).comp measurable_prodMk_left
  simp_rw [given, e, lintegral_const_mul _ hj]
  have hp : Measurable fun x : Fin T → Hold R n Ω => ∏ i ∈ (univ : Finset I).erase j, r i (x i) :=
    Finset.measurable_prod _ fun (i : I) _ => (hr i).comp (measurable_pi_apply (i : Fin T))
  rw [lintegral_mul_const _ hp, play, lintegral_prod_sub _ _ hr]
  simp_rw [fun i => lintegral_hold hS i (hr i)]

/-- The chances given the states of the members of `I` alone sum to at most 1. -/
theorem sum_states (hS : S.Ok) {I : Finset (Fin T)} {W : Type} [Countable W] {q : W → (Fin T → Hold R n Ω) → ℝ≥0∞}
    (hq1 : ∀ x, ∑' a, q a x ≤ 1) {r : W → Fin T → Hold R n Ω → ℝ≥0∞} (hr : ∀ a i, Measurable (r a i))
    (hq : ∀ a x, q a x = ∏ i ∈ I, r a i (x i)) (s : I → State R n) :
    ∑' a, 1 * ∏ i : I, ∫⁻ ω, r a i (s i, ω) ∂S.coins i ≤ 1 := by
  have := hS.2.1
  let s' : Fin T → State R n := fun i => if h : i ∈ I then s ⟨i, h⟩ else 0
  have hs : ∀ i : I, s i = s' i := fun i => by simp [s', i.2]
  have hm : ∀ a i, Measurable fun ω => r a i (s' i, ω) := fun a i => (hr a i).comp measurable_prodMk_left
  have e : ∀ a, ∏ i : I, ∫⁻ ω, r a i (s i, ω) ∂S.coins i = ∫⁻ ω, ∏ i ∈ I, r a i (s' i, ω i) ∂Measure.pi S.coins :=
    fun a => by
      rw [lintegral_prod_on S.coins I (hm a), ← prod_coe_sort I]; simp_rw [hs]
  simp_rw [one_mul, e]
  have hp : ∀ a, Measurable fun ω : Fin T → Ω => ∏ i ∈ I, r a i (s' i, ω i) := fun a =>
    Finset.measurable_prod _ fun i _ => (hm a i).comp (measurable_pi_apply i)
  rw [← lintegral_tsum fun a => (hp a).aemeasurable]
  refine (lintegral_mono fun ω => ?_).trans (le_of_eq (lintegral_one.trans measure_univ))
  simpa only [hq] using hq1 fun i => (s' i, ω i)

theorem measurable_density_left (hS : S.Ok) (j : Fin T) (c : Matrix (Fin n) (Fin n) ℝ)
    {t : (Fin T → Hold R n Ω) → ℝ≥0∞} (ht : Measurable t) (u z : Vec R n) :
    Measurable fun x => S.density j c (S.given j t x) u z :=
  measurable_const.mul ((measurable_given hS j ht).comp measurable_prodMk_right).ennreal_toReal

theorem measurable_mean_err (hS : S.Ok) (j : Fin T) (c : Matrix (Fin n) (Fin n) ℝ) {t : (Fin T → Hold R n Ω) → ℝ≥0∞}
    (ht : Measurable t) {G : (Fin T → Hold R n Ω) × Vec R n → ℝ} (hG : Measurable G) :
    Measurable fun y : Vec R n × Vec R n =>
      ∫⁻ x, ENNReal.ofReal (hell (S.density j c (S.given j t x) y.2 y.1) (G (x, y.1))) ∂S.play := by
  have := prob_play hS
  have h0 : Measurable fun p : (Vec R n × Vec R n) × (Fin T → Hold R n Ω) => ((p.2, p.1.2), p.1.1) :=
    (measurable_snd.prodMk measurable_fst.snd).prodMk measurable_fst.fst
  have h1 := (measurable_err hS j c ht hG).comp h0
  exact h1.lintegral_prod_right'

/-- The densities of the finer views above one view, averaged over the others' holdings. -/
theorem sum_density (hS : S.Ok) {I : Finset (Fin T)} (j : I) (c : Matrix (Fin n) (Fin n) ℝ) {V : Type} [Countable V]
    {q : (Fin T → Hold R n Ω) → ℝ≥0∞} {r : Fin T → Hold R n Ω → ℝ≥0∞} (hr : ∀ i, Measurable (r i))
    (hq : ∀ x, q x = ∏ i ∈ I, r i (x i)) {t : V → (Fin T → Hold R n Ω) → ℝ≥0∞} (ht : ∀ v, Measurable (t v))
    (ht1 : ∀ v x, t v x ≤ 1) (p : V → Prop) [DecidablePred p] (hqt : ∀ x, q x = ∑' v, if p v then t v x else 0)
    (z u : Vec R n) :
    (1 * ∏ i ∈ univ.erase j, ∫⁻ s, ∫⁻ ω, r i (s, ω) ∂S.coins i ∂S.gauss.stateDist i) *
      (ENNReal.ofReal (S.gauss.pieceDensity j (z - S.gauss.mul c u)) *
        ∫⁻ ω, r j ((u, z - S.gauss.mul c u), ω) ∂S.coins j) =
      ∑' v, if p v then ∫⁻ x, ENNReal.ofReal (S.density j c (S.given j (t v) x) u z) ∂S.play else 0 := by
  rw [one_mul, mul_left_comm, ← mean_given hS j hr hq]
  simp_rw [fun v => ofReal_density hS j c (ht1 v)]
  generalize (u, z - S.gauss.mul c u) = s
  generalize S.gauss.pieceDensity j (z - S.gauss.mul c u) = b
  have h1 : ∀ v, Measurable fun x => if p v then t v x else 0 := fun v => by
    split_ifs; exacts [ht v, measurable_const]
  have h2 : ∀ x, S.given j q x s = ∑' v, S.given j (fun x => if p v then t v x else 0) x s := fun x => by
    have h0 : Measurable fun ω : Ω => update x j (s, ω) := (measurable_update x).comp measurable_prodMk_left
    simp only [given, hqt]
    exact lintegral_tsum fun v => ((h1 v).comp h0).aemeasurable
  have h3 : ∀ v, Measurable fun x => S.given j (fun x => if p v then t v x else 0) x s := fun v =>
    (measurable_given hS j (h1 v)).comp measurable_prodMk_right
  simp_rw [h2]
  rw [lintegral_tsum fun v => (h3 v).aemeasurable, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun v => ?_
  split_ifs with hv
  · exact (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
  · simp [given]

end Setting

end LowerBounds.Reject.Talk
