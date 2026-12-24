import Sylvanite.Proof.Math.SuiteFacts
import Sylvanite.Proof.Math.Leak.QStopInst
import Sylvanite.Proof.Math.Leak.QAimOmu
import Sylvanite.Proof.Math.Leak.SecureSuites
import Sylvanite.Proof.Math.Quantum.ListSuites
/-! The claims on lists with leakage, for each suite. -/
open ENNReal
namespace Sylvanite.Suites
open Final QPrfL Nizk Suite Consts Quantum Seeding Sylvanite.Cost
set_option maxRecDepth 8000
variable {K₁ K₂ K₃ : Type} [LinearOrder K₁] [LinearOrder K₂] [LinearOrder K₃]

protected theorem _root_.Sylvanite.SuiteId.keyHypLazy (s : SuiteId) : KeyHyp s.shows s.setting (Leak.keptLazy s.C s.cl s.key) :=
  keyHyp s.keyShows.lazy (keptLazy_else _ _) s.keyTries256 (by norm_num)
    (show 256 * (3 * s.key.cp + 8) + 2 ≤ _ by cases s <;> decide +kernel) s.keyRateFar s.nearEnough
    s.halfFails

protected theorem _root_.Sylvanite.SuiteId.readyL (s : SuiteId) (pk p π) {X} (phys)
    (hX : ∀ u, ProofSys.QExt.Sound (X u) s.suite.RelCl (dl192 (2 * (s.cl.μ + 3) + 1) s.cl.cv) (cm384 s.cl.cv))
    (hc : CalmL ((s.prfKit pk p).swap π X phys) (2 * (s.cl.μ + 3) + 1) s.cl.cv) :
    ReadyL s.shows (Leak.keptLazy s.C s.cl s.key) ((s.prfKit pk p).swap π X phys) (lazyTyped s.setting.β)
      (s.thinParts pk).E s.parts s.tryL s.pubL s.K (s.simBits - 5) :=
  ⟨⟨s.qLeakCores (by cases s <;> decide +kernel), Leak.det_keyGenL s.keyShows,
      s.setting.lastCosts_leak (by cases s <;> decide +kernel), Setting.q_kdfCore_closed s.apart _,
      by cases s <;> decide +kernel⟩,
    s.leak_simKey.anti (by cases s <;> decide +kernel), s.keyHypLazy, ⟨_, _, s.prfHyp pk p, hX, hc⟩,
    s.startHyp pk, ⟨_, 2 ^ 23, lazy_sizes s.fits s.proofFits s.clOk s.clNorms s.numA.thr pk
      (by cases s <;> decide +kernel) (by cases s <;> decide +kernel), lazySize_le _ (by norm_num) (fun q => (s.card_le q).trans (by norm_num)), by norm_num⟩, s.thinPlain⟩

protected theorem _root_.Sylvanite.SuiteId.calmLeak (s : SuiteId) (pk p) : CalmL (s.prfKit pk p) (2 * (s.cl.μ + 3) + 1) s.cl.cv :=
  ⟨by cases s <;> decide +kernel, _, _, _, by cases s <;> decide +kernel,
    Data.spareL (s.C.spare_warm s.cl s.key),
    Data.spareL (s.C.spare_passes s.cl s.key),
    Data.covers_query (h := s.fits) (f := s.proofFits) rfl _,
    fun _ => s.C.qext_calm (k := s.key) _ _ s.clOk s.clNorms pk s.numA⟩

set_option maxHeartbeats 1000000 in
protected theorem _root_.Sylvanite.SuiteId.searchesH (s : SuiteId) (pk π) (M : Reg Bytes) (κ₁) (κ₂ : M.D ↪ K₂) :
    (s.thinParts pk).UnforgeableAllH (K₁ := K₁) κ₁ κ₂ (s.D.specL.play s.D.good (Qrom M)) s.D.specL s.qtraced
      (seekOmuT s.shows s.setting (Leak.keptLazy s.C s.cl s.key) (s.thinParts pk) π) ∧
    (s.thinParts pk).GuessingOneH κ₁ κ₂ (s.D.specL.play s.D.good (Qrom M)) s.qtraced
      (seekPwT s.shows s.setting (Leak.keptLazy s.C s.cl s.key) (s.thinParts pk) π) :=
  have r := s.readyL pk (fun _ => .choice _) π (s.prfKit pk fun _ => .choice _).phys
    (fun _ => s.qextSound _ _ pk) (s.calmLeak pk fun _ => .choice _)
  have s' := searchesL s.fits s.proofFits s.small s.lazyFits (T := s.setting) rfl rfl
    (ok := s.clOk) (hn := s.clNorms) (ha := s.numA.thr) r
    (pubS_short s.fits s.proofFits s.small s.lazyFits _ _) s.lazySizes s.e
    s.D.good (fun _ => s.clOk.thin_implements _ _ _ (by cases s <;> decide +kernel) pk _ _) κ₁ κ₂
  ⟨s'.1, s'.2⟩

set_option maxHeartbeats 1000000 in
protected theorem _root_.Sylvanite.SuiteId.stopsH (s : SuiteId) (pk p π) (M : Reg Bytes) (κ₁ κ₂ κ₃) :
    (s.thinParts pk).PseudorandomH (M := M) (K₁ := K₁) (K₂ := K₂) s.setting π κ₁ κ₂
      (makerL s.shows s.setting (Leak.keptLazy s.C s.cl s.key)) (s.D.specL.play s.D.good (Qrom M)) s.D.specL s.qtraced (prfOn s.shows s.setting)
      (simulatorT (K := K₃) s.shows s.setting (s.thinParts pk) π s.tags p κ₃) ∧
    (s.thinParts pk).GuessingH s.setting π κ₁ κ₂ (makerL s.shows s.setting (Leak.keptLazy s.C s.cl s.key)) (s.D.specL.play s.D.good (Qrom M)) s.qtraced
      (guessOn s.shows s.setting) :=
  have s' := stopsL s.fits s.proofFits s.small s.lazyFits (T := s.setting) rfl rfl
    s.clOk s.clNorms s.numA.thr pk (s.prfKit pk p) π
    (s.readyL pk p π _ (fun _ => s.thin_sound _ _ pk) ((s.calmLeak pk p).thin
      (fun _ => s.clOk.thin_implements _ s.clNorms s.numA.thr (by cases s <;> decide +kernel) pk _ _) π _))
    (pubS_short s.fits s.proofFits s.small s.lazyFits _ _) s.e s.D.good s.lazySizes s.tags
    s.rates.key κ₁ κ₂ κ₃
  ⟨s'.1, s'.2⟩

protected theorem _root_.Sylvanite.SuiteId.brisk (s : SuiteId) (pk) (M : Reg Bytes) :
    (∀ {Leak} (f : ℕ → Leak), (s.thinParts pk).Brisk (M := M) id (s.D.forger f)) ∧
    (s.thinParts pk).Brisk (M := M) id s.D.forgerL :=
  ⟨fun f _ _ u a x y z k => (omu_ops s.fits s.proofFits s.lazySizes (T := s.setting) rfl s.clOk
      s.clNorms s.numA.thr pk _ _ _ _ x y z (a.seeing (Srv.relabel f)) u k).mono_weight
      (by rintro ((((_ | _) | _) | _) | _) <;> exact le_rfl),
    fun _ _ u a x y z k => (omu_opsL s.fits s.proofFits s.lazySizes (T := s.setting) rfl s.clOk
      s.clNorms s.numA.thr pk _ _ _ _ x y z a u k).mono_weight
      (by rintro ((((_ | _) | _) | _) | _) <;> exact le_rfl)⟩

end Sylvanite.Suites
