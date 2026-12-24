import Sylvanite.Spec.Uc.Price
import Sylvanite.Spec.Lemmas.Math.Uc.QTypedIdeal
import Sylvanite.Proof.Math.Uc.QPhysEq
import Sylvanite.Proof.Math.Uc.QPhysCost
import Sylvanite.Proof.Math.Uc.QFreeIdeal
import Sylvanite.Proof.Math.Quantum.Keyed
import Sylvanite.Proof.Math.Uc.QAlt
import Sylvanite.Proof.Math.Uc.QInst
import Sylvanite.Proof.Math.Uc.QNumbers
import Sylvanite.Proof.Math.Uc.MapLeak
import Sylvanite.Proof.Math.Quantum.PrfLight
import Sylvanite.Proof.Math.Quantum.QTight
/-! Simulation under honest keys with the tight core, with error `tightErr`. -/
open ENNReal
namespace Sylvanite.Final.Uc
open Model Bridge Consts Nizk Quantum Wrap Suite Scheme Suites
open Sylvanite.Comp hiding pure

variable {P : Params} {C : Consts P}

/-- The error of the simulation of clients with the tight core. -/
noncomputable def tightErr (b n qH qL qS qF : ℕ) : ℝ≥0∞ := qsimTight b (qH + 2 ^ 9 * qL) qL qS qF +
  2 * Claim.bindBound (qH + (2 ^ 9 * qL + 2 ^ 38 * qS + (32 + n * 3) * qF)) qL

section
variable {N : Proofs P C.hashes} {T : Final.Setting C N} {b : ℕ} (h : T.Outer b) (ht : T.QTightCores b)
  (M : Reg Bytes)
include h

include ht in
theorem tight_sim : Wrap.SimFull T.sch T.sim (T.qmodel M) (tightErr b P.nMain) := by
  intro α Z lim qH qL qS qF e
  obtain ⟨cF, hF, hC⟩ := h.cores.costs
  have H := ClientHyp.of (T.qpointwise M) (fun _ o => Setting.keyLaws T.plain_attempts o)
    (fun _ _ => Setting.honestLaws h.cores.lens) (fun H _ => clientSim_width _ _ H) (clientSim_few _ _) hC
    (ht.tight M) (h.cores.bind M)
  refine (H.sim_close e lim).mono ?_
  rw [show (typed T.W (attempts T.W) T.Good).nOut = P.nMain from rfl]
  have : (cF + P.nMain * 3) * qF ≤ (32 + P.nMain * 3) * qF := by gcongr
  have m : ∀ {a b}, a ≤ b → Claim.bindBound a qL ≤ Claim.bindBound b qL := fun h => by
    unfold Claim.bindBound; gcongr
  exact add_le_add le_rfl (mul_le_mul' le_rfl (m (by omega)))

end

end Sylvanite.Final.Uc
