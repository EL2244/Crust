import Rime.Mldsa87.Proof.Commitments.Base
import Rime.Mldsa87.Proof.Lemmas.ChalCol
import Rime.Mldsa87.Proof.Lemmas.Part3TokGaHint
open Rime.Lemmas.Binding Rime.Lemmas.Tokens
noncomputable section
namespace Rime.Lemmas.OneRound.Lat
open Classical MeasureTheory Function
open scoped ENNReal
open Rime.Lemmas.Hints
open Rime.Lemmas.Hints.H3 (toE dsq)
open Rime.Lemmas.Binding (Ex Ex_eq_lintegral Ex_map Ex_bind Ex_mono Ex_mul_left flat piPMF_toMeasure)
open Rime.Lemmas.GadgetBinding (piPMF piPMF_apply)
open Rime.Lemmas.Hybrids (DG)
open Rime.Lemmas.Tokens (Wd hkL resid2 hintK2 hint_within2)
open Rime.Lemmas.OneRound.Tok (unif)
set_option linter.unusedSectionVars false
variable {ι G Kt U : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup G] [Fintype G] [MeasurableSpace G]
  [MeasurableSingletonClass G] [Fintype Kt] [DecidableEq Kt] {m n : ℕ} (Ab : (ι → ℤ) →+ G) (w : Wd ι) (a₀ : ι → ℝ)
  (mul : U → Fin m → Matrix ι ι ℤ) (ok : (Kt → U) → Prop) (gad : Fin m → G) (q : Fin n → (Fin m → ι → ℤ) × (Kt → U))

def hintAt (c : Fin m → G × (ι → ℝ)) (θ : Fin n) : PMF (Kt → ι → ℤ) :=
  if ok (q θ).2 then hkL w mul (fun j => WithLp.toLp 2 (c j).2) (q θ).1 (q θ).2 else PMF.pure 0
def shownAt (c : Fin m → G × (ι → ℝ)) : PMF ((Fin m → G) × (Fin n → Kt → ι → ℤ)) :=
  (piPMF (hintAt w mul ok q c)).map fun h => (fun j => (c j).1 + gad j, h)

theorem measurable_lp : Measurable fun (c : Fin m → G × (ι → ℝ)) j => (WithLp.toLp 2 (c j).2 : E ι) :=
  Measurable.of_eval fun j => (WithLp.measurable_toLp 2 _).comp (measurable_snd.comp (measurable_pi_apply j))
theorem measurable_cols : Measurable fun (c : Fin m → G × (ι → ℝ)) j => (c j).1 + gad j :=
  Measurable.of_eval fun j =>
    (measurable_of_countable fun t : G => t + gad j).comp (measurable_fst.comp (measurable_pi_apply j))
theorem measurable_hintAt (θ : Fin n) (h : Kt → ι → ℤ) :
    Measurable fun c : Fin m → G × (ι → ℝ) => hintAt w mul ok q c θ h := by
  unfold hintAt
  split_ifs
  · exact (meas_hint w mul _ _ h).comp measurable_lp
  · exact measurable_const
theorem measurable_shownAt (t : (Fin m → G) × (Fin n → Kt → ι → ℤ) → ℝ≥0∞) :
    Measurable fun c => Ex (shownAt w mul ok gad q c) t := by
  simp only [shownAt, Ex_map]
  unfold Ex
  refine Measurable.ennreal_tsum fun h => Measurable.mul ?_ ?_
  · simp only [piPMF_apply]
    exact Finset.measurable_prod _ fun θ _ => measurable_hintAt w mul ok q θ (h θ)
  · exact (measurable_of_countable fun D : Fin m → G => t (D, h)).comp (measurable_cols gad)
theorem measurable_mass (b : (Fin m → G) × (Fin n → Kt → ι → ℤ)) :
    Measurable fun c => shownAt w mul ok gad q c b := by
  simp only [← Ex_single _ b]
  exact measurable_shownAt w mul ok gad q _
theorem Ex_challenge (y : Fin m → G) (t : (Fin m → G) × (Fin n → Kt → ι → ℤ) → ℝ≥0∞) :
    Ex (challenge Ab w a₀ mul ok gad y q) t =
      ∫⁻ c, Ex (shownAt w mul ok gad q c) t ∂Measure.pi fun j => column Ab w a₀ (y j) :=
  letI : Inhabited G := ⟨0⟩
  Ex_mean _ (measurable_mass w mul ok gad q) t

theorem challenge_add (y : Fin m → G) : challenge Ab w a₀ mul ok gad y q = challenge Ab w a₀ mul ok 0 (gad + y) q := by
  refine pmf_ext fun t => ?_
  have e : (fun j => column Ab w a₀ ((gad + y) j)) =
      fun j => (column Ab w a₀ (y j)).map fun x => (x.1 + gad j, x.2) :=
    funext fun j => by rw [Pi.add_apply, add_comm, column_add]
  have hp : ∀ j, IsProbabilityMeasure ((column Ab w a₀ (y j)).map fun x => (x.1 + gad j, x.2)) := fun j =>
    (Measure.isProbabilityMeasure_map_iff (measurable_shift (gad j)).aemeasurable).2 inferInstance
  have hs : Measurable fun (x : Fin m → G × (ι → ℝ)) i => ((x i).1 + gad i, (x i).2) :=
    Measurable.of_eval fun j => (measurable_shift (gad j)).comp (measurable_pi_apply j)
  rw [Ex_challenge, Ex_challenge, e, ← Measure.pi_map_pi fun j => (measurable_shift (gad j)).aemeasurable,
    lintegral_map (measurable_shownAt w mul ok 0 q t) hs]
  refine lintegral_congr fun c => ?_
  simp only [shownAt, Ex_map, Pi.zero_apply, add_zero]
  rfl

variable (θ : Fin n) (t : (Fin m → G) × (Kt → ι → ℤ) → ℝ≥0∞)
def seen (c : Fin m → G × (ι → ℝ)) : ℝ≥0∞ := Ex (hintAt w mul ok q c θ) fun h => t (fun j => (c j).1 + gad j, h)
theorem seen_eq (c : Fin m → G × (ι → ℝ)) :
    Ex (shownAt w mul ok gad q c) (fun p => t (p.1, p.2 θ)) = seen w mul ok gad q θ t c := by
  rw [shownAt, Ex_map]
  exact Ex_pi_one _ θ fun h => t (fun j => (c j).1 + gad j, h)
theorem measurable_seen : Measurable (seen w mul ok gad q θ t) := by
  have h := measurable_shownAt w mul ok gad q fun p => t (p.1, p.2 θ)
  simp only [seen_eq] at h
  exact h
theorem made_eq : Ex (((piPMF fun _ => (DG a₀ 0).map Ab).bind fun y => challenge Ab w a₀ mul ok gad y q).map
      fun p => (p.1, p.2 θ)) t =
    ∫⁻ c, seen w mul ok gad q θ t c ∂Measure.pi fun _ => ((DG a₀ 0).map Ab).toMeasure.bind (column Ab w a₀) := by
  rw [pi_bind, Measure.lintegral_bind (measurable_of_countable _).aemeasurable
    (measurable_seen w mul ok gad q θ t).aemeasurable, ← Ex_eq_lintegral, Ex_map, Ex_bind]
  simp only [Ex_challenge, seen_eq]
theorem real_eq (hok : ok (q θ).2) :
    ∫⁻ c, seen w mul ok gad q θ t c ∂(Measure.pi fun _ => (DG w.sS 0).toMeasure.bind (trueColumn Ab w)) =
    Ex (piPMF fun _ : Fin m => DG w.sS 0) fun R => ∫⁻ e, ∫⁻ z, t (fun j => Ab (R j) + gad j, fun a i => z (a, i))
      ∂(hintK2 w mul (q θ).2 (Binding.flat fun i => toE ((R + (q θ).1) i) + e i))
      ∂(Measure.pi fun _ : Fin m => N (0 : E ι) (dsq w.sh)) := by
  rw [pi_bind, Measure.lintegral_bind (measurable_of_countable _).aemeasurable
    (measurable_seen w mul ok gad q θ t).aemeasurable, ← Ex_eq_lintegral]
  refine congrArg (Ex _) (funext fun R => ?_)
  have hp : ∀ j, IsProbabilityMeasure ((Gd 0 w.sh).map fun e => (Ab (R j), fun i => (R j i : ℝ) + e i)) := fun j =>
    (Measure.isProbabilityMeasure_map_iff (measurable_true Ab (R j)).aemeasurable).2 inferInstance
  have hN : N (0 : E ι) (dsq w.sh) = (Gd 0 w.sh).map (WithLp.toLp 2) := N_diag_eq_map 0 w.sh
  have hq : ∀ _ : Fin m, IsProbabilityMeasure ((Gd 0 w.sh).map (WithLp.toLp 2 : (ι → ℝ) → E ι)) := fun _ =>
    (Measure.isProbabilityMeasure_map_iff (WithLp.measurable_toLp 2 _).aemeasurable).2 inferInstance
  have e : ∀ x : Fin m → E ι, ∫⁻ z, t (fun j => Ab (R j) + gad j, fun a i => z (a, i))
      ∂(hintK2 w mul (q θ).2 (Binding.flat fun i => toE ((R + (q θ).1) i) + x i)) =
      Ex (hkL w mul (fun j => toE (R j) + x j) (q θ).1 (q θ).2) fun h => t (fun j => Ab (R j) + gad j, h) := fun x => by
    rw [Ex_hint]
    congr 3
    funext i
    ext k
    simp only [toE, Pi.add_apply, PiLp.add_apply, Int.cast_add]
    ring
  have hm : Measurable fun x : Fin m → E ι =>
      Ex (hkL w mul (fun j => toE (R j) + x j) (q θ).1 (q θ).2) fun h => t (fun j => Ab (R j) + gad j, h) :=
    Measurable.ennreal_tsum fun h => ((meas_hint w mul _ _ h).comp
      (Measurable.of_eval fun j => (measurable_pi_apply j).const_add _)).mul_const _
  have m1 : Measurable fun (x : Fin m → ι → ℝ) j => (Ab (R j), fun i => (R j i : ℝ) + x j i) :=
    Measurable.of_eval fun j => (measurable_true Ab (R j)).comp (measurable_pi_apply j)
  have m2 : Measurable fun (x : Fin m → ι → ℝ) j => (WithLp.toLp 2 (x j) : E ι) :=
    Measurable.of_eval fun j => (WithLp.measurable_toLp 2 _).comp (measurable_pi_apply j)
  simp only [e, trueColumn, hN]
  rw [← Measure.pi_map_pi fun j => (measurable_true Ab (R j)).aemeasurable,
    ← Measure.pi_map_pi fun _ => (WithLp.measurable_toLp 2 _).aemeasurable,
    lintegral_map (measurable_seen w mul ok gad q θ t) m1, lintegral_map hm m2]
  refine lintegral_congr fun x => ?_
  rw [seen, hintAt, if_pos hok]
  rfl
theorem true_test : Ex ((piPMF fun _ : Fin m => DG w.sS 0).bind fun R => (piPMF fun _ : Kt => DG w.sf 0).map fun g =>
      (fun j => Ab (R j) + gad j, fun k => ∑ j, (mul ((q θ).2 k) j).mulVec (R j + (q θ).1 j) + g k)) t =
    Ex (piPMF fun _ : Fin m => DG w.sS 0) fun R => ∫⁻ g, t (fun j => Ab (R j) + gad j,
      fun a => (∑ i, (mul ((q θ).2 a) i).mulVec ((R + (q θ).1) i)) + g a)
      ∂(Measure.pi fun _ : Kt => D w.sf (fun _ => 0)) := by
  rw [Ex_bind]
  refine congrArg (Ex _) (funext fun R => ?_)
  rw [Ex_map, Ex_eq_lintegral, piPMF_toMeasure, DG_toMeasure w.sf_pos]
  rfl

theorem challenges : Challenges := by
  intro ι G Kt U _ _ _ _ _ _ _ _ m n Ab w a₀ mul ok gad q hN hR
  refine ⟨fun θ hok hS => ?_, ?_⟩
  · have hc := column_within Ab w a₀ hN hR
    have p1 : IsProbabilityMeasure (((DG a₀ 0).map Ab).toMeasure.bind (column Ab w a₀)) := ⟨by
      rw [Measure.bind_apply MeasurableSet.univ (measurable_of_countable _).aemeasurable]; simp⟩
    have p2 : IsProbabilityMeasure ((DG w.sS 0).toMeasure.bind (trueColumn Ab w)) := ⟨by
      rw [Measure.bind_apply MeasurableSet.univ (measurable_of_countable _).aemeasurable]; simp⟩
    have hG : Nonempty (G × (ι → ℝ)) := ⟨(0, 0)⟩
    set c := ENNReal.ofReal (Real.exp (r0 3 (Fintype.card Kt * Fintype.card ι))) with hcd
    have hF : expo (1 / 2 ^ 98) ^ Fintype.card (Fin m) * c ≤ expo (m / 2 ^ 98 + Fintype.card Kt / 2 ^ 238) := by
      unfold expo
      rw [hcd, Fintype.card_fin, ← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul,
        ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (add_le_add (le_of_eq (by ring)) ?_))
      exact r0_three_small _ _ hN
    have key := fun (t : (Fin m → G) × (Kt → ι → ℤ) → ℝ≥0∞) (R : Fin m → ι → ℤ) =>
      hint_within2 w mul hS (R + (q θ).1) fun h => t (fun j => Ab (R j) + gad j, h)
    intro p
    constructor <;> refine le_of_Ex_le (fun t => ?_) p <;> rw [made_eq, true_test]
    · refine (lintegral_pi_le (κ := Fin m) ENNReal.ofReal_ne_top (fun _ => hc.1)
        (measurable_seen w mul ok gad q θ t)).trans ?_
      rw [real_eq Ab w mul ok gad q θ t hok]
      refine (mul_le_mul_right (Ex_mono _ fun R => (key t R).2) _).trans ?_
      rw [Ex_mul_left, ← mul_assoc]
      exact mul_le_mul_left hF _
    · refine (Ex_mono _ fun R => (key t R).1).trans ?_
      rw [Ex_mul_left, ← real_eq Ab w mul ok gad q θ t hok]
      refine (mul_le_mul_right (lintegral_pi_le (κ := Fin m) ENNReal.ofReal_ne_top (fun _ => hc.2)
        (measurable_seen w mul ok gad q θ t)) _).trans ?_
      rw [← mul_assoc, mul_comm c]
      exact mul_le_mul_left hF _
  · refine pmf_ext fun t => ?_
    simp only [Ex_bind, challenge_add Ab w a₀ mul ok gad q]
    exact Tok.Ex_unif_add gad fun y => Ex (challenge Ab w a₀ mul ok 0 y q) t
end Rime.Lemmas.OneRound.Lat
