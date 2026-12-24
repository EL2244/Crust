import Rime.Proof.Lemmas.Binding.MatDefs
import Rime.Proof.Lemmas.Gadget.Open
import Rime.Proof.Lemmas.Hints.H3
import Rime.Proof.Lemmas.Hints.Order
import Rime.Proof.Lemmas.Hints.RoundD

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal Classical

set_option linter.unusedSectionVars false

namespace Rime.Lemmas.Binding
open Rime.Lemmas.Hints Rime.Lemmas.Hints.H3 Rime.Lemmas.GadgetBinding

theorem pi_uncurry {a b X : Type} [Fintype a] [Fintype b] [MeasurableSpace X] (μ : a → b → Measure X)
    [∀ i j, IsProbabilityMeasure (μ i j)] :
    (Measure.pi fun i => Measure.pi (μ i)).map (fun (w : a → b → X) (p : a × b) => w p.1 p.2)
      = Measure.pi fun p : a × b => μ p.1 p.2 := by
  refine (Measure.pi_eq fun s hs => ?_).symm
  rw [Measure.map_apply (by fun_prop) (MeasurableSet.univ_pi hs)]
  have : (fun (w : a → b → X) (p : a × b) => w p.1 p.2) ⁻¹' Set.univ.pi s
      = Set.univ.pi fun i => Set.univ.pi fun j => s (i, j) := by
    ext w; simp [Set.mem_pi]
  rw [this, Measure.pi_pi, Fintype.prod_prod_type]
  simp only [Measure.pi_pi]

theorem piPMF_toMeasure {a X : Type} [Fintype a] [MeasurableSpace X] [Countable X] [MeasurableSingletonClass X]
    (p : a → PMF X) : (piPMF p).toMeasure = Measure.pi fun i => (p i).toMeasure := by
  refine Measure.ext_of_singleton fun w => ?_
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton w), piPMF_apply, Measure.pi_singleton]
  exact Finset.prod_congr rfl fun i _ => (PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)).symm

variable {ι Cl U1 Kt : Type} [Fintype ι] [DecidableEq ι] [Fintype Cl] [DecidableEq Cl] [Fintype Kt]
  [DecidableEq Kt]

def flat (x : Cl → E ι) : E (Cl × ι) := WithLp.toLp 2 fun q => x q.1 q.2

@[fun_prop] theorem measurable_flat : Measurable (flat : (Cl → E ι) → E (Cl × ι)) := by
  unfold flat
  exact (WithLp.measurable_toLp 2 _).comp (Measurable.of_eval fun q => by fun_prop)

theorem map_flat (s : ι → ℝ) :
    (Measure.pi fun _ : Cl => N (0 : E ι) (dsq s)).map flat
      = N (0 : E (Cl × ι)) (diagonal fun q => s q.2 ^ 2) := by
  have h1 : (N (0 : E ι) (dsq s)) = (Gd (fun _ => 0) s).map (WithLp.toLp 2) := N_diag_eq_map 0 s
  have h2 := N_diag_eq_map (0 : E (Cl × ι)) (fun q => s q.2)
  have : IsProbabilityMeasure ((Gd (fun _ => 0) s).map (WithLp.toLp 2)) := h1 ▸ inferInstance
  rw [h1, h2, ← Measure.pi_map_pi (f := fun _ => WithLp.toLp 2)
    (fun _ => (WithLp.measurable_toLp 2 _).aemeasurable), Measure.map_map measurable_flat (by fun_prop)]
  have h3 := pi_uncurry (fun (_ : Cl) (i : ι) => gaussianReal 0 (sq0 (s i)))
  have h4 : Gd (0 : E (Cl × ι)).ofLp (fun q : Cl × ι => s q.2)
      = Measure.pi fun p : Cl × ι => gaussianReal 0 (sq0 (s p.2)) := rfl
  rw [h4, ← h3, Measure.map_map (WithLp.measurable_toLp 2 _) (by fun_prop)]
  rfl

noncomputable def resid (mul : U1 → Cl → Matrix ι ι ℤ) (v : ι → ℝ) (lam : ℝ) (u : Kt → U1) :
    Matrix (Kt × ι) (Kt × ι) ℝ :=
  (diagonal fun p : Kt × ι => v p.2) - Cmat mul u * (diagonal fun q : Cl × ι => v q.2 / lam) * (Cmat mul u)ᵀ

theorem resid_psd {mul : U1 → Cl → Matrix ι ι ℤ} {v : ι → ℝ} (hv : ∀ i, 0 < v i) {lam : ℝ} (hl : 0 < lam)
    {u : Kt → U1} (hB : Budget mul v lam u) : (resid mul v lam u).PosSemidef := by
  have hP : (diagonal fun q : Cl × ι => lam / v q.2).PosDef :=
    PosDef.diagonal fun q => div_pos hl (hv _)
  have hΓ : (diagonal fun p : Kt × ι => v p.2).PosDef := PosDef.diagonal fun p => hv _
  have h := bridge_cov_psd hP hΓ hB
  have e : (diagonal fun q : Cl × ι => lam / v q.2)⁻¹ = diagonal fun q : Cl × ι => v q.2 / lam := by
    refine inv_eq_right_inv ?_
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1; funext q
    have := (hv q.2).ne'
    field_simp
  rwa [e] at h

def RuV (mul : U1 → Cl → Matrix ι ι ℤ) (u : Kt → U1) (R : Cl → ι → ℤ) : Kt × ι → ℤ :=
  fun p => (∑ i, (mul (u p.1) i).mulVec (R i)) p.2

theorem mv_flat_int (mul : U1 → Cl → Matrix ι ι ℤ) (u : Kt → U1) (R : Cl → ι → ℤ) :
    mv (Cmat mul u) (flat fun i => toE (R i)) = intE (RuV mul u R) := by
  ext p
  simp [flat, toE, intE, RuV, Cmat, mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_apply]

end Rime.Lemmas.Binding
