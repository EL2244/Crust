import Sylvanite.Proof.Math.SuiteFacts
import Sylvanite.Proof.Math.Quantum.RedSuites
import Sylvanite.Proof.Math.Quantum.LeakInst
import Sylvanite.Proof.Math.Leak.CoreSuites
/-! Reductions of the form `Final.Thin` with leakage. -/
open ENNReal
namespace Sylvanite.Suites
open Final Nizk Suite Consts Quantum Seeding Sylvanite.Cost
set_option maxRecDepth 8000
variable {K₁ K₂ : Type} [LinearOrder K₁] [LinearOrder K₂]

protected theorem _root_.Sylvanite.SuiteId.thinReadsL (s : SuiteId) (pk) {M : Reg Bytes} (u A) (hA : Model.Calls A Scheme.wOther 0) :
    (s.thinParts pk).Reads (M := M) (cache s.setting.W Data.emptyTag (Leak.redKey s.shows s.setting.W
      (Leak.keptLazy s.C s.cl s.key) (s.setting.qguessL s.shows u A))) :=
  leak_reads s.fits s.proofFits s.small s.lazyFits s.clOk s.clNorms s.numA.thr pk
    s.parts s.tryL _ _ s.setting.Good _ u s.setting.pk_inj A hA

protected theorem _root_.Sylvanite.SuiteId.thinUnforgeableL (s : SuiteId) (pk) (M : Reg Bytes) (κ₁) (κ₂ : M.D ↪ K₂) :
    (s.thinParts pk).Unforgeable (K₁ := K₁) κ₁ κ₂ (s.D.specL.play s.D.good (Qrom M))
      s.D.specL s.qtraced s.D.forgerL s.qloss := by
  have := s.setting.thin_unforgeableL κ₁ κ₂ (n := s.qtraced) (κ := s.K) (g := s.thinBits) rfl (by cases s <;> norm_num)
    s.leak_costs s.apart s.keyTries256 rfl s.serverCores.cv (fun q => (hot_le q).trans (by omega))
    s.verify_hot s.keyShows (show s.P.keyTries * (s.key.cp + 2 + 2) + 11 ≤ _ by cases s <;> decide +kernel)
    ((Leak.allFail_qmodel s.setting M s.keyRateFar s.nearEnough).trans s.halfFails)
    (s.thinOne pk κ₁ κ₂) Data.emptyTag s.D.good (s.thinReadsL pk) s.thinPlain
  exact s.qloss_eq ▸ this

end Sylvanite.Suites
