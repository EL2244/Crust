import Sylvanite.Proof.Math.SuiteFacts
import Sylvanite.Proof.Math.Cost.SuiteGauss
import Sylvanite.Proof.Math.Quantum.ListInst
import Sylvanite.Proof.Math.Quantum.StopInst
import Sylvanite.Proof.Math.Quantum.ThinExtSuites
import Sylvanite.Proof.Math.Final.DefinedSuites
import Sylvanite.Proof.Math.Quantum.KeyStepInst
import Sylvanite.Proof.Math.Quantum.RedSuites
import Sylvanite.Proof.Math.Quantum.SharpSuites
/-! What the claims on lists need, for each suite. -/
open ENNReal
namespace Sylvanite.Suites
open Final Nizk Suite Consts Quantum Seeding Sylvanite.Cost
set_option maxRecDepth 8000
variable {K₁ K₂ K₃ : Type} [LinearOrder K₁] [LinearOrder K₂] [LinearOrder K₃]

protected theorem _root_.Sylvanite.SuiteId.startHyp (s : SuiteId) (pk) : (s.thinParts pk).KeyHyp s.K :=
  thin_keyHyp s.fits s.proofFits s.omuHyp (s.pk_zkFirst _) s.pkHides s.faithful
    s.execNums (by cases s <;> decide +kernel) s.keyRate_le
    (rate_one 1000 s.keyRate (by cases s <;> decide) (by cases s <;> decide)) s.tryL_law le_rfl
    ⟨s.publishes.same, s.publishes.shown, s.publishes.quiet, s.publishes.size⟩ (by norm_num)
    Data.emptyTag

protected theorem _root_.Sylvanite.SuiteId.listHyp (s : SuiteId) (pk p π) {X} (phys)
    (hX : ∀ u, ProofSys.QExt.Sound (X u) s.suite.RelCl (dl192 (2 * (s.cl.μ + 3) + 1) s.cl.cv) (cm384 s.cl.cv))
    (hc : ((s.prfKit pk p).swap π X phys).Calm (2 * (s.cl.μ + 3) + 1) s.cl.cv) :
    ((s.prfKit pk p).swap π X phys).Ready (lazyTyped s.setting.β) (s.thinParts pk).E s.parts s.tryL s.pubL s.K s.simBits :=
  ⟨s.outer s.qClientCores, s.qTightCores, s.q_simKey, ⟨_, _, s.prfHyp pk p, hX, hc⟩, s.startHyp pk,
    ⟨_, 2 ^ 23, lazy_sizes s.fits s.proofFits s.clOk s.clNorms s.numA.thr pk
      (by cases s <;> decide +kernel) (by cases s <;> decide +kernel), lazySize_le _ (by norm_num) (fun q => (s.card_le q).trans (by norm_num)), by norm_num⟩, s.thinPlain⟩

set_option maxHeartbeats 1000000 in
protected theorem _root_.Sylvanite.SuiteId.searches (s : SuiteId) (pk π) {Leak} (f : ℕ → Leak) (M : Reg Bytes) (κ₁) (κ₂ : M.D ↪ K₂) :
    (s.thinParts pk).UnforgeableAll (K₁ := K₁) κ₁ κ₂ (s.D.qplay f M) (s.D.spec.mapLeak f) s.plain
      ((s.thinParts pk).seekOmu s.setting π f) ∧
    (s.thinParts pk).GuessingOne κ₁ κ₂ (s.D.qplay f M) s.plain ((s.thinParts pk).seekPw s.setting π f) :=
  have r := s.listHyp pk (fun _ => .choice _) π (s.prfKit pk fun _ => .choice _).phys
    (fun _ => s.qextSound _ _ pk) (s.calm pk fun _ => .choice _)
  have s' := searches_lazy s.fits s.proofFits s.small s.lazyFits (T := s.setting) rfl rfl
    (ok := s.clOk) (hn := s.clNorms) (ha := s.numA.thr) r s.e f
    s.D.good s.lazySizes (fun _ => s.clOk.thin_implements _ _ _ (by cases s <;> decide +kernel) pk _ _) κ₁ κ₂
  ⟨s'.1, s'.2⟩

protected theorem _root_.Sylvanite.SuiteId.tags (s : SuiteId) : QPrf.TS.Tags s.setting :=
  QPrf.TS.tags_bridge s.fits s.proofFits rfl (by cases s <;> decide +kernel)

set_option maxHeartbeats 1000000 in
protected theorem _root_.Sylvanite.SuiteId.stops (s : SuiteId) (pk p π) {Leak} (f : ℕ → Leak) (M : Reg Bytes) (κ₁ κ₂ κ₃) :
    (s.thinParts pk).Pseudorandom (M := M) (K₁ := K₁) (K₂ := K₂) s.setting π κ₁ κ₂ (s.D.qplay f M)
      (s.D.spec.mapLeak f) s.plain f ((s.thinParts pk).simulator (K := K₃) s.setting π f s.tags p κ₃) ∧
    (s.thinParts pk).Guessing s.setting π κ₁ κ₂ (s.D.qplay f M) s.plain f :=
  have s' := stops_claims s.fits s.proofFits s.small s.lazyFits (T := s.setting) rfl rfl
    s.clOk s.clNorms s.numA.thr pk (s.prfKit pk p) π (s.listHyp pk p π _ (fun _ => s.thin_sound _ _ pk)
      ((s.calm pk p).thin (fun _ => s.clOk.thin_implements _ s.clNorms s.numA.thr (by cases s <;> decide +kernel) pk _ _) π _))
    s.e f s.D.good s.lazySizes s.tags (fun u => QPrf.fail_le _ u s.rates.key) κ₁ κ₂ κ₃
  ⟨s'.1, s'.2⟩

end Sylvanite.Suites
