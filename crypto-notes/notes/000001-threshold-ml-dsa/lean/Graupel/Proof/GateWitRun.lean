import Graupel.Proof.GLawGLInterProc
import Graupel.Proof.GateWitSpec
open Graupel.Rejection.Abstract
noncomputable section
namespace Graupel.Proof.Gate.Wit
open MeasureTheory ProbabilityTheory Finset Mldsa Mldsa.LawG Mldsa.LawG.Lb
open Graupel.Rejection.Abstract (Layout Move)
open scoped ENNReal
set_option synthInstance.maxSize 2048
variable {Ξ : Type} [Fintype Ξ] (Y : Layout Co (Fin 7)) (S : Source Ξ Co)

theorem legal : Legal once := fun t h B j a hc => by
  rcases t with _ | t
  · simp [used]
  · simp [once] at hc
theorem capped (h) : #(used once 1 h) ≤ 1 := by simp [used, once]
theorem shown_meas (T : Finset Co) (y : Co → ℝ) (c : ℝ) : Measurable fun z : Co → ℝ => Rejection.Abstract.restrict T (y + c • z) := by
  refine Measurable.of_eval fun a => ?_
  by_cases h : a ∈ T
  · simp only [Rejection.Abstract.restrict, h, if_true]; fun_prop
  · simp only [Rejection.Abstract.restrict, h, if_false]; exact measurable_const
instance : MeasurableSingletonClass (Past Unit Bool Co 0) := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
def Seen (D : Set (Co → ℝ)) : Set (Shown Bool Co) := {o | o.1 = (some true : Option Bool) ∧ o.2.1 = true ∧ o.2.2 ∈ D}
theorem seen_meas {D} (hD : MeasurableSet D) : MeasurableSet (Seen D) :=
  (measurable_fst (MeasurableSpace.measurableSet_top (s := {(some true : Option Bool)}))).inter
    ((measurable_snd.fst (measurableSet_singleton true)).inter (measurable_snd.snd hD))
def After (D : Set (Co → ℝ)) : Set (Past Unit Bool Co 1) := {h | (h : Past Unit Bool Co 0 × Shown Bool Co).2 ∈ Seen D}
theorem after_meas {D} (hD : MeasurableSet D) : MeasurableSet (After D) := measurable_snd (seen_meas hD)
theorem total : ∑ ξ : Unit → Ξ, ENNReal.ofReal (∏ B, S.w (ξ B)) = 1 := by
  rw [← ENNReal.ofReal_sum_of_nonneg fun ξ _ => prod_nonneg fun B _ => S.w_nonneg _, ← Fintype.piFinset_univ,
    ← prod_univ_sum]
  simp [S.sum_w]

theorem proc_seen (t : ℝ) {pa pr : Bool → ℝ} (h0 : ∀ l, 0 ≤ pa l ∧ 0 ≤ pr l) (h1 : ∑ l, (pa l + pr l) = 1) {D}
    (hD : MeasurableSet D) : process S rho (fixed Y t pa pr) (.dirac ()) once (fun _ => measurable_const) 1
      (After D) = ∑ ξ : Unit → Ξ, ENNReal.ofReal (∏ B, S.w (ξ B)) * (.ofReal (pa true) *
        gaussian Co {z | Rejection.Abstract.restrict (Y.I 0) (S.x (ξ ()) + Pi.single (Y.rep 0) t + √(1 - rho ^ 2) • z) ∈ D}) := by
  unfold process
  rw [Measure.finsetSum_apply]
  refine sum_congr rfl fun ξ _ => ?_
  have := Inter.R_finite (S := S) (ρ := rho) (A := fixed Y t pa pr) (fun _ _ l _ => (h0 l).1) (fun _ _ l _ => (h0 l).2)
    (fun _ _ _ => h1) ξ once (fun _ => measurable_const) 0
  rw [Measure.smul_apply, smul_eq_mul]
  refine congrArg _ ((Measure.dirac_compProd_apply (α := Past Unit Bool Co 0) (measurable_snd (seen_meas hD))).trans ?_)
  show attempt S rho (fixed Y t pa pr) 0 () (ξ ()) (Seen D) = _
  have m (l : Bool) : Measurable fun z : Co → ℝ => (((some l : Option Bool), (true, Rejection.Abstract.restrict (Y.I 0)
      (S.x (ξ ()) + (fixed (Ξ := Ξ) Y t pa pr).v 0 () + √(1 - rho ^ 2) • z))) : Shown Bool Co) :=
    measurable_const.prodMk (measurable_const.prodMk (shown_meas ..))
  rw [attempt, Measure.finsetSum_apply, Fintype.sum_bool]
  simp only [Measure.add_apply, Measure.smul_apply, Measure.map_apply (m _) (seen_meas hD),
    Measure.dirac_apply' _ (seen_meas hD), smul_eq_mul]
  have no : (@Eq (Label Bool) (some false : Option Bool) (some true : Option Bool)) = False := eq_false (by rintro ⟨⟩)
  have yes : (@Eq (Label Bool) (some true : Option Bool) (some true : Option Bool)) = True := eq_true rfl
  simp [Seen, fixed, Set.preimage, no, yes]

omit [Fintype Ξ] in
theorem sim_fixed (t pa pr) : (fixed (Ξ := Ξ) Y t pa pr).simulated = fixed Y 0 (fun _ => 1 / 4) fun _ => 1 / 4 := by
  simp only [Tests.simulated, fixed, Pi.single_zero]; norm_num; rfl

theorem far (i : Co) : gaussian Co {z | 10 ≤ |z i|} ≤ .ofReal (1 / 100) := by
  have hm : MeasurableSet {z : ℝ | 10 ≤ |z|} := measurableSet_le measurable_const (by fun_prop)
  refine (le_of_eq ((measurePreserving_eval (fun _ : Co => gaussian₁) i).measure_preimage hm.nullMeasurableSet)).trans ?_
  have h := meas_ge_le_variance_div_sq (μ := gaussian₁) (X := id) (memLp_id_gaussianReal 2) (c := 10) (by norm_num)
  have e : ∫ x, id x ∂gaussian₁ = 0 := by simp
  rw [variance_id_gaussianReal, e] at h
  simpa [show (10 : ℝ) ^ 2 = 100 by norm_num] using h
end Graupel.Proof.Gate.Wit
