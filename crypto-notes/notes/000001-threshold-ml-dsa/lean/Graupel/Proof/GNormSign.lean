import Graupel.Proof.GLawGSrcW3
import Graupel.Proof.GNormH
import Graupel.Proof.GNormLaw
import Graupel.Proof.GNormSignLow
open Graupel.Rejection.Abstract
open MeasureTheory Finset Real
namespace Mldsa.LawG.At120.VS
open Mldsa.LawG.At120.Hrem
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem beta_ok {d : ℕ → ℝ} {U : Matrix ι ι ℝ} (hc : Ctx d U) (K : ℕ) :
    ∀ r ∈ Ioc 0 80, ∀ S : Finset ι, S.card = r → betaS U S K ≤ βv r K := by
  intro r hr S hS
  have hr1 := mem_Ioc.1 hr
  unfold βv
  split_ifs with h1 h2
  · have hj : K = 2 * (K / 2) := by obtain ⟨m, hm⟩ := h2.2; omega
    have := Hl4.beta_le' hc.card hc.flat S (K / 2)
    rw [hS, ← hj] at this
    exact this
  · exact Khin.betaLeOne U hc.flat S K
  · obtain ⟨-, hBZ⟩ := okR_all r (by omega) hr1.2
    have hbk := blk_spec (not_lt.1 h1)
    exact beta_block hc.flat hc.card (hBZ (blk K) hbk.1).1 S hS (by omega) hbk.2.1

theorem gkw_le {d : ℕ → ℝ} {U : Matrix ι ι ℝ} (hc : Ctx d U) (ψ : (ι → Bool) → ℝ) (K : ℕ) :
    ∫ y, Ad.GKW ψ d U K y ^ 2 ∂(gaussian ι) ≤ Graupel.Rejection.Abstract.average (fun ε => ψ ε ^ 2) * bK ι d K :=
  Ad.SrcW.GKW_le alg (wickS0 ι) ψ d hc.db.d0 hc.flat.orth K 80 (by rw [hc.card]; norm_num)
    (fun r => βv r K) (fun r => βv_nonneg r K) (beta_ok hc K)

theorem normOK_signs {U : Matrix ι ι ℝ} (hH : Fintype.card ι = 20480) (hU : Flat U) (σ : Signs ι)
    (hκ : ∀ ε, |σ.φ ε - 1| ≤ 1 / 14000) (hv : Graupel.Rejection.Abstract.average (fun ε => (σ.φ ε - 1) ^ 2) ≤ 1 / 2 ^ 41) (q0 : ℕ) :
    Ad.NormOK ((Ad.srcS1 VU.LU rho U σ).F rho) (VU.LU.d rho) U (Ad.SrcP.transfer ncU (1 / 14000) (1 / 2 ^ 49) q0) :=
  have hc := ctx hH hU
  Ad.normOK_srcS1 alg (wickS0 ι) VU.LU rho_pos.le rho_lt hc.flat.orth σ
    (normOK VU.LU rho_pos.le rho_lt hc specRem) (by simp only [ncU]; positivity) (by norm_num) hκ hv
    (bK ι (VU.LU.d rho)) (fun K => gkw_le hc _ K) (bK_sum hc) (by positivity) (by norm_num) q0

end Mldsa.LawG.At120.VS
