import Ml87.Glaze.SetCounts.Proof.Key.Apart
import Ml87.Glaze.SetCounts.Proof.Base
-- A copy of `Glaze.SetCounts.Proof.Key.Copies` at the constants of ML-DSA-87.
/-! # The step on errors -/
set_option maxRecDepth 2000
noncomputable section
namespace SetCounts.Keys
open Common Common.Gauss Common.Subgaussian Real Classical Function Glaze.Game.Joined.Groups Key MeasureTheory ProbabilityTheory
open Glaze.Game (indep_eq_pi)
open JointTest (mix)
open JointTest.Proof (mix_apply mean_mix)
open Finset hiding pi
open scoped ENNReal

section
variable {K I : Type} [Fintype K] [Fintype I]
theorem option_law (μ : Option I → Measure ℝ) [∀ x, IsProbabilityMeasure (μ x)] :
    MeasurePreserving (fun y : Option I → ℝ => (fun x => y (some x), y none)) (.pi μ) ((Measure.pi fun x => μ (some x)).prod (μ none)) :=
  MeasurePreserving.symm (MeasurableEquiv.piOptionEquivProd fun _ => ℝ).symm ⟨(MeasurableEquiv.piOptionEquivProd fun _ => ℝ).symm.measurable, Measure.pi_map_piOptionEquivProd μ⟩
/-- Errors and draws give independent normal points, at all places. -/
theorem points_law {a b s : K → ℝ} {V : K → Option I → ℝ} (hV : ∀ k x, 0 < V k x) (ha : ∀ k, 0 ≤ a k) (hb : ∀ k, 0 ≤ b k) (sum : ∀ k, a k + b k = s k) (one : ∀ k, s k * ∑ x, 1 / V k x = 1) :
    MeasurePreserving (fun p : (K → ℝ) × (K → ℝ × (Option I → ℝ)) => (fun k x => spreadOut (V k) (s k) (p.1 k, p.2 k) (some x), fun k => spreadOut (V k) (s k) (p.1 k, p.2 k) none))
      ((Measure.pi fun k => gaussianReal 0 (a k).toNNReal).prod (.pi fun k => (gaussianReal 0 (b k).toNNReal).prod (.pi fun x => gaussianReal 0 (V k x).toNNReal)))
      ((Measure.pi fun k => .pi fun x => gaussianReal 0 (V k (some x)).toNNReal).prod (.pi fun k => gaussianReal 0 (V k none).toNNReal)) :=
  (measurePreserving_arrowProdEquivProdArrow _ _ K _ _).comp ((measurePreserving_pi _ _ fun k => (option_law fun x => gaussianReal 0 (V k x).toNNReal).comp
    ⟨(spreadOut (V k) (s k)).continuous.measurable, map_spreadOut (hV k) (ha k) (hb k) (sum k) (one k)⟩).comp
      ((measurePreserving_arrowProdEquivProdArrow _ _ K _ _).symm _))
theorem measurable_all (c : I → ℤ) : Measurable fun z : I → ℝ => (pi fun x => gauss 2 (32 * z x)) c :=
  Finset.measurable_prod _ fun x _ => (measurable_round _).comp (measurable_pi_apply x)
/-- Rounded normal values lie near true copies. -/
theorem rounds_near {V : I → ℝ} (hV : ∀ x, 4 < V x) : let p := mix (Measure.pi fun x => gaussianReal 0 ((V x - 4) / 1024).toNNReal) fun z => pi fun x => gauss 2 (32 * z x)
    RatioLe (.ofReal (Glaze.Game.Joined.Groups.band ^ Fintype.card I)) (pi fun x => gauss √(V x)) p ∧ RatioLe (.ofReal (Glaze.Game.Joined.Groups.band ^ Fintype.card I)) p (pi fun x => gauss √(V x)) := by
  intro p
  have mass (c : I → ℤ) : p c = ∏ x, ∫⁻ y, gauss 2 (32 * y) (c x) ∂gaussianReal 0 ((V x - 4) / 1024).toNNReal := by
    rw [← lintegral_all _ fun x => measurable_round (c x), mix_apply _ measurable_all]; rfl
  rw [ENNReal.ofReal_pow (zero_le_one.trans one_le_band), ← card_univ, ← prod_const]
  refine ⟨fun n => ?_, fun n => ?_⟩ <;> rw [mass, pi_apply, ← prod_mul_distrib] <;> refine prod_le_prod' fun x _ => ?_
  exacts [(rounded_near (hV x) _).1, (rounded_near (hV x) _).2]
end

variable {n r : ℕ} [Fact r.Prime] {κ : Key n} {U : Finset κ.Party} {P : Vec n ℝ}
/-- The copy is `Π₀ (s - n₀)` for a normal `n₀` of variance `1/Π₀`. -/
theorem copy_law (hP : ∀ k, 0 < P k) (s : Vec n ℤ) : MeasurePreserving (fun y : Vec n ℝ => (WithLp.toLp 2 fun k => P k * (s k - y k) : Space n))
    (.pi fun k => gaussianReal 0 (P k)⁻¹.toNNReal) (copyOf P s) := by
  have one (k) : MeasurePreserving (fun y : ℝ => P k * (s k - y)) (gaussianReal 0 (P k)⁻¹.toNNReal) (gaussianReal (P k * s k) (sq0 √(P k))) := ⟨by fun_prop, by
    rw [show (fun y : ℝ => P k * (s k - y)) = (P k * ·) ∘ (s k - ·) from rfl, ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_sub, gaussianReal_map_const_mul, sub_zero]
    congr 1
    refine NNReal.eq ?_
    have := hP k
    change P k ^ 2 * ((P k)⁻¹.toNNReal : ℝ) = √(P k) ^ 2
    rw [coe_toNNReal _ (inv_pos.2 this).le, sq_sqrt this.le]
    field_simp⟩
  have e : copyOf P s = (Measure.pi fun k => gaussianReal (P k * s k) (sq0 √(P k))).map (WithLp.toLp 2) := by
    have := N_diag_eq_map (onto (.diagonal P) (WithLp.toLp 2 fun i => (s i : ℝ))) fun k => √(P k)
    simp only [sq_sqrt (hP _).le] at this
    refine this.trans ?_
    simp only [Gd, onto, Matrix.mulVec_diagonal]
  exact MeasurePreserving.comp (g := WithLp.toLp 2) ⟨by fun_prop, e.symm⟩ (measurePreserving_pi _ _ one)

variable (U) in
/-- The values of the reduction at one place, from the points `v` of the inner copies. -/
def cell (v : Inner U → ℝ) : PMF (Cell U) := oneMade κ.m (ownOf U) (pi fun x => gauss 2 (32 * v x))
theorem measurable_cell (z : Cell U) : Measurable (cell U · z) := by
  simp only [cell, oneMade, PMF.bind_apply]
  exact Measurable.tsum fun c => (measurable_all c).mul_const _
theorem mix_cell (μ : Measure (Inner U → ℝ)) [IsProbabilityMeasure μ] (z : Cell U) :
    ∫⁻ y, cell U y z ∂μ = oneMade κ.m (ownOf U) (mix μ fun v => pi fun x => gauss 2 (32 * v x)) z :=
  (mean_mix μ measurable_all fun c => ((drawn κ.m fun i => c (ownOf U i)).map (closing c)) z).symm
/-- An integer added to the points is added to the hidden value alone. -/
theorem cell_add (c : Fine κ U) (v : Inner U → ℝ) (t : ℤ) : cell U (fun x => v x + t) = (cell U v).map fun z => (z.1, z.2 + t) := by
  have a : (pi fun x => gauss 2 (32 * (v x + t))) = (pi fun x => gauss 2 (32 * v x)).map (· + fun _ => 32 * t) := by
    refine .trans (congrArg pi (funext fun x => ?_)) (pi_map _ fun _ y => y + 32 * t)
    rw [gauss_map_add two_ne_zero]; push_cast; rw [mul_add]
  have m : (κ.m : ℝ) ≠ 0 := (Nat.cast_pos.2 (m_pos κ)).ne'
  simp only [cell, oneMade, a, drawn, PMF.bind_map, PMF.map_bind, PMF.map_comp, comp_def]
  refine congrArg _ (funext fun n => congrArg _ (funext fun r => ?_))
  rw [show (32 * κ.m : ℝ)⁻¹ * (∑ i, ((n + fun _ => 32 * t : Inner U → ℤ) (ownOf U i) - r i) : ℤ) = (32 * κ.m : ℝ)⁻¹ * (∑ i, (n (ownOf U i) - r i) : ℤ) + t by
    simp only [Pi.add_apply, add_sub_right_comm, sum_add_distrib, sum_const, card_univ, card_out c, nsmul_eq_mul]; push_cast; field_simp,
    ← gauss_map_add (by positivity), PMF.map_comp]
  exact congrArg (PMF.map · _) (funext fun s => Prod.ext (Prod.ext (funext fun x => by simp only [closing, comp_apply, Pi.add_apply]; ring) rfl) rfl)

variable (P) (Φ : Reader κ r)
/-- The mean on the values `z` and the further points `y`, and on all points. -/
def onCells (z : Fin (n * 256) → Cell U) (y : Vec n ℝ) : ℝ≥0∞ := mean (deal κ r) fun d =>
  Φ (patch z (known U d)).1 (fun k => (z k).2) (WithLp.toLp 2 fun k => P k * ((z k).2 - y k))
def onPoints (p : (Fin (n * 256) → Inner U → ℝ) × Vec n ℝ) : ℝ≥0∞ := mean (pi fun k => cell U (p.1 k)) fun z => onCells P Φ z p.2
theorem sample_eq (b : Vec n ℝ) : onSample U P Φ b = ∫⁻ ω, onPoints P Φ (fun k x => spreadOut (spread U P k) (pooled U P k) (b k, ω k) (some x),
    fun k => spreadOut (spread U P k) (pooled U P k) (b k, ω k) none) ∂reals U P := by
  refine lintegral_congr fun ω => ?_
  rw [indep_swap fun k (x : Inner U) => gauss 2 (32 * points U P b ω (some x) k), mean_map]
  simp only [mean_opened]
  rw [← mean_bind, ← pi_bind _ fun _ c => (drawn κ.m fun i => c (ownOf U i)).map (closing c)]
  rfl
variable {Φ} (hΦ : ∀ o s, Measurable (Φ o s))
include hΦ
theorem measurable_onCells (z : Fin (n * 256) → Cell U) : Measurable (onCells P Φ z) :=
  Flurry.Bridged.measurable_mean _ fun _ => (hΦ _ _).comp (by fun_prop)
omit [Fact r.Prime] hΦ in
theorem measurable_cells (z : Fin (n * 256) → Cell U) : Measurable fun v : Fin (n * 256) → Inner U → ℝ => (pi fun k => cell U (v k)) z := by
  simp only [pi_apply]; exact Finset.measurable_prod _ fun k _ => (measurable_cell (z k)).comp (measurable_pi_apply k)
theorem measurable_onPoints : Measurable (onPoints (U := U) P Φ) :=
  Measurable.tsum fun z => ((measurable_cells z).comp measurable_fst).mul ((measurable_onCells P hΦ z).comp measurable_snd)
theorem measurable_spread : Measurable fun p : Vec n ℝ × (Fin (n * 256) → ℝ × (Option (Inner U) → ℝ)) => onPoints P Φ
    (fun k x => spreadOut (spread U P k) (pooled U P k) (p.1 k, p.2 k) (some x), fun k => spreadOut (spread U P k) (pooled U P k) (p.1 k, p.2 k) none) :=
  (measurable_onPoints P hΦ).comp (by simp only [spreadOut_apply]; fun_prop)
omit hΦ in
instance : IsProbabilityMeasure (reals U P) := by unfold reals; infer_instance
theorem measurable_onSample : Measurable (onSample U P Φ) := by
  simp only [funext (sample_eq P Φ)]; exact (measurable_spread P hΦ).lintegral_prod_right'
omit hΦ
theorem sample_add (c : Fine κ U) (e : Vec n ℝ) (t : Vec n ℤ) : onSample U P Φ (fun k => e k + t k) = onSample U P (fun o s => Φ o (s + t)) e := by
  rw [sample_eq, sample_eq]
  refine lintegral_congr fun ω => ?_
  have move (k x) : spreadOut (spread U P k) (pooled U P k) (e k + t k, ω k) x = spreadOut (spread U P k) (pooled U P k) (e k, ω k) x + t k := by
    simp only [spreadOut_apply]; ring
  simp only [onPoints, move, cell_add c]
  rw [pi_map, mean_map]
  refine congrArg _ (funext fun z => congrArg _ (funext fun d => congrArg₂ (Φ · _ ·) rfl ?_))
  simp only [Int.cast_add, add_sub_add_right_eq_sub]

variable (U Φ) in
/-- The mean over the further points. -/
def closed (z : Fin (n * 256) → Cell U) : ℝ≥0∞ := ∫⁻ y, onCells P Φ z y ∂.pi fun k => gaussianReal 0 (P k)⁻¹.toNNReal
variable (U) in
def trueCells : PMF (Fin (n * 256) → Cell U) := pi fun k => oneTrue κ.m (ownOf U) (var U k)
variable (U) in
def madeCells : PMF (Fin (n * 256) → Cell U) := pi fun k => oneMade κ.m (ownOf U)
  (mix (Measure.pi fun x => gaussianReal 0 ((var U k x - 4) / 1024).toNNReal) fun v => pi fun x => gauss 2 (32 * v x))
variable {P}
include hΦ
theorem deal_eq (c : Fine κ U) (hr : κ.N < r) (hP : ∀ k, 0 < P k) : onDeal U P Φ = mean (trueCells U) (closed U P Φ) := by
  refine (mean_shown c hr fun x => ∫⁻ V, Φ x.1 x.2 V ∂copyOf P x.2).trans (congrArg _ (funext fun z => ?_))
  rw [closed]; unfold onCells
  refine .trans ?_ (Flurry.Bridged.lintegral_mean _ _ fun _ => (hΦ _ _).comp (by fun_prop)).symm
  exact congrArg _ (funext fun d => ((copy_law hP _).lintegral_comp (hΦ _ _)).symm)
theorem errors_eq (c : Fine κ U) (b : Budget U P) : ∫⁻ e, onSample U P Φ e ∂errors κ = mean (madeCells U) (closed U P Φ) := by
  have pos (k) : 0 < precision U 4 k + P k := add_pos_of_nonneg_of_pos (sum_nonneg fun x _ => div_nonneg (by norm_num) (sub_pos.2 (var_gt c k x)).le) (b k).1
  have law := points_law (K := Fin (n * 256)) (a := fun k => (κ.ρ k : ℝ) ^ 2) (b := fun k => pooled U P k - κ.ρ k ^ 2) (s := pooled U P) (V := spread U P)
    (fun k x => by
      cases x with
      | none => exact inv_pos.2 (b k).1
      | some x => exact div_pos (sub_pos.2 (var_gt c k x)) (by norm_num))
    (fun _ => sq_nonneg _) (fun k => sub_nonneg.2 (by
      have ρ : (0 : ℝ) < κ.ρ k := by exact_mod_cast (b k).2.2
      rw [pooled, le_inv_comm₀ (by positivity) (pos k), ← one_div]; exact (b k).2.1)) (fun _ => add_sub_cancel ..) fun k => by
      rw [Fintype.sum_option]
      simp only [spread, Option.elim, one_div, inv_inv, inv_div]
      rw [add_comm (P k)]; exact inv_mul_cancel₀ (pos k).ne'
  simp only [sample_eq]
  rw [errors, ← lintegral_prod _ (measurable_spread P hΦ).aemeasurable]
  refine (law.lintegral_comp (measurable_onPoints P hΦ)).trans ?_
  unfold onPoints mean
  refine (lintegral_tsum fun z => (((measurable_cells z).comp measurable_fst).mul ((measurable_onCells P hΦ z).comp measurable_snd)).aemeasurable).trans (tsum_congr fun z => ?_)
  refine (lintegral_prod_mul (measurable_cells z).aemeasurable (measurable_onCells P hΦ z).aemeasurable).trans (congrArg₂ _ ?_ rfl)
  simp only [madeCells, pi_apply, ← mix_cell]
  exact lintegral_all _ fun k => measurable_cell _
omit hΦ
/-- The factor in each direction. -/
def half (κ : Key n) : ℝ := Glaze.Game.Joined.Groups.band ^ (n * 256 * (κ.inner + κ.m))
theorem cells_near (c : Fine κ U) : RatioLe (.ofReal (half κ)) (trueCells U) (madeCells U) ∧ RatioLe (.ofReal (half κ)) (madeCells U) (trueCells U) := by
  have b0 := zero_le_one.trans one_le_band
  have one (k) := one_near (e := ownOf U) (m_pos κ) (card_out c) (rounds_near (var_gt c k))
  have k : ∏ _ : Fin (n * 256), ENNReal.ofReal (Glaze.Game.Joined.Groups.band ^ Fintype.card (Inner U)) * .ofReal (Glaze.Game.Joined.Groups.band ^ κ.m) = .ofReal (half κ) := by
    rw [prod_const, ← ENNReal.ofReal_mul (pow_nonneg b0 _), ← ENNReal.ofReal_pow (by positivity), ← pow_add, ← pow_mul, card_inner c, card_univ, Fintype.card_fin, mul_comm, half]
  rw [← k]
  refine ⟨fun z => ?_, fun z => ?_⟩ <;> simp only [trueCells, madeCells, pi_apply, ← prod_mul_distrib] <;> refine prod_le_prod' fun k _ => ?_
  exacts [(one k).1 _, (one k).2 _]
theorem half_le (κ : Key n) : half κ ≤ exp (loss κ) := by
  rw [show loss κ = (256 * n * (κ.inner + 2 * κ.m) : ℕ) * iota by rw [loss]; push_cast; ring, exp_iota]
  exact pow_le_pow_right₀ one_le_band (by rw [mul_comm n]; exact Nat.mul_le_mul_left _ (by omega))
theorem both (c : Fine κ U) (hr : κ.N < r) (b : Budget U P) (hΦ : ∀ o s, Measurable (Φ o s)) :
    onDeal U P Φ ≤ .ofReal (half κ) * ∫⁻ e, onSample U P Φ e ∂errors κ ∧ ∫⁻ e, onSample U P Φ e ∂errors κ ≤ .ofReal (half κ) * onDeal U P Φ := by
  rw [deal_eq hΦ c hr fun k => (b k).1, errors_eq hΦ c b]
  exact ⟨(cells_near c).1.mean_le _, (cells_near c).2.mean_le _⟩
theorem copies : Copies := fun _ κ _ _ _ c hr hU P _ b hΦ =>
  have h := both ⟨c, hU⟩ hr b hΦ
  have k := ENNReal.ofReal_le_ofReal (half_le κ)
  ⟨⟨h.1.trans (mul_le_mul_left k _), h.2.trans (mul_le_mul_left k _)⟩, measurable_onSample P hΦ, sample_add P ⟨c, hU⟩⟩

end SetCounts.Keys
