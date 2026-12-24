import Rime.Proof.Lemmas.Gaussian.HintDefs2
import Rime.Proof.Lemmas.Gaussian.HintSplitMaj2
import Rime.Proof.Lemmas.Hybrids.GResp
open Rime.Lemmas.Hybrids

open scoped ENNReal BigOperators Classical Matrix
open MeasureTheory

namespace Rime.Lemmas.GaussianHints
open Rime.Lemmas.Hybrids (nsq rho Nd NdV eV Cn)
open Rime.Lemmas.Renyi.Resp (etaPlus gPlus dF psiF)
open Rime.Lemmas.GaussianHints.SplitMaj

theorem sm2_of_smoothA (hS : SmoothA) {ι G : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup G] [Fintype G]
    (Ab : (ι → ℤ) →+ G) (σ v : ι → ℝ) (ω ε : ℝ) (hAb : Function.Surjective Ab) (hσ : ∀ i, 0 < σ i)
    (hv : 0 < nsq σ v) (hω0 : 0 < ω) (hω1 : ω < 1) (hε : 0 ≤ ε) (hg : Good Ab (fun i => ω * σ i) ε)
    (m : ι → ℝ) (w : G) :
    ∑' z : ι → ℤ, (if Ab z = w then ENNReal.ofReal (NdV σ ω v fun i => z i - m i) else 0) ≤
      ENNReal.ofReal ((1 + ε) / Fintype.card G) := by
  have hpsd := SigV_psd (fun i => (hσ i).ne') hv (ω := ω) (by nlinarith)
  have h := (hS ι G Ab (fun i => ω * σ i) ε (SigV σ v ω) m hAb (fun i => mul_pos hω0 (hσ i)) hε hg hpsd).1 w
  simp_rw [pdfM_SigV hσ hv.ne' hω0] at h
  exact h.2

def CosM {ι G : Type} [AddCommGroup G] (Ab : (ι → ℤ) →+ G) (w : G) : Type := {z : ι → ℤ // Ab z = w}
instance {ι G : Type} [AddCommGroup G] (Ab : (ι → ℤ) →+ G) (w : G) : MeasurableSpace (CosM Ab w) := ⊤
instance {ι G : Type} [AddCommGroup G] (Ab : (ι → ℤ) →+ G) (w : G) : MeasurableSingletonClass (CosM Ab w) :=
  ⟨fun _ => trivial⟩
instance {ι G : Type} [Fintype ι] [AddCommGroup G] (Ab : (ι → ℤ) →+ G) (w : G) : Countable (CosM Ab w) := by
  unfold CosM; infer_instance

theorem tsum_cosM {ι G : Type} [AddCommGroup G] (Ab : (ι → ℤ) →+ G) (w : G) (f : (ι → ℤ) → ℝ≥0∞) :
    ∑' r : CosM Ab w, f r.1 = ∑' z, if Ab z = w then f z else 0 := by
  have := tsum_subtype {z : ι → ℤ | Ab z = w} f
  simp only [Set.indicator, Set.mem_ofPred_eq] at this
  exact this

theorem major_of : SmoothA → Major := by
  intro hS ι G _ _ _ _ Ab σ v u ω ε M α χ w hAb hσ hv hω0 hω1 hε hM hα hg
  have hσ0 : ∀ j, σ j ≠ 0 := fun j => (hσ j).ne'
  have hvE : eV σ v ≠ 0 := by
    intro h; apply hv; funext j
    have := congrArg (fun x : EuclideanSpace ℝ ι => x j) h
    simp only [eV_apply, PiLp.zero_apply, div_eq_zero_iff] at this
    rcases this with h | h
    · exact h
    · exact absurd h (hσ0 j)
  have hnsq : 0 < nsq σ v := by
    rw [← norm_eV_sq]; exact pow_pos (norm_pos_iff.2 hvE) 2
  have hnorm : ‖eV σ v‖ = √(nsq σ v) := by
    rw [← norm_eV_sq, Real.sqrt_sq (norm_nonneg _)]
  have hxi : ∀ x : ι → ℝ, Renyi.Resp.xi (eV σ v) (eV σ x) = xiS σ v x := fun x => by
    unfold Renyi.Resp.xi xiS; rw [inner_eV hσ0, hnorm]
  have hS2 : ∀ u' : EuclideanSpace ℝ ι, ∫⁻ r : CosM Ab w, ENNReal.ofReal (Renyi.Resp.NSigV (Cn σ) ω
      (‖eV σ v‖⁻¹ • eV σ v) (eV σ (fun j => (r.1 j : ℝ) - u j) - u')) ∂Measure.count ≤
        ENNReal.ofReal ((1 + ε) * ((Fintype.card G : ℝ))⁻¹) := by
    intro u'
    rw [eV_surj hσ0 u', ← div_eq_mul_inv, lintegral_count]
    have := sm2_of_smoothA hS Ab σ v ω ε hAb hσ hnsq hω0 hω1 hε hg (fun j => u j + σ j * (WithLp.ofLp u' j)) w
    rw [← tsum_cosM Ab w (fun z => ENNReal.ofReal (NdV σ ω v fun j => (z j : ℝ) - (u j + σ j * (WithLp.ofLp u' j))))]
      at this
    convert this using 2
    funext r
    rw [eV_sub, NSigV_eV hσ0 ω hnsq.ne']
    congr 2; funext j; simp only [Pi.sub_apply]; ring
  have L := Renyi.Resp.lemma2 (μ := Measure.count) (e := fun r : CosM Ab w => eV σ fun j => (r.1 j : ℝ) - u j)
    (measurable_of_countable _) hvE (Cn_pos hσ) (U := ((Fintype.card G : ℝ))⁻¹) (by positivity) hω0 hω1 hM hα χ hS2
  simp only [hxi, NSig_eV, hnorm] at L
  rw [lintegral_count, lintegral_count, tsum_cosM Ab w (fun z => ENNReal.ofReal
      (dF √(nsq σ v) (xiS σ v (fun j => (z j : ℝ) - u j) - χ) * Nd σ fun j => (z j : ℝ) - u j)),
    tsum_cosM Ab w (fun z => ENNReal.ofReal
      (psiF α √(nsq σ v) (xiS σ v (fun j => (z j : ℝ) - u j) - χ) * Nd σ fun j => (z j : ℝ) - u j))] at L
  simpa only [div_eq_mul_inv] using L

end Rime.Lemmas.GaussianHints
