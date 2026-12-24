import Sylvanite.Proof.Math.SuiteFacts
import Sylvanite.Proof.Math.Cost.SuiteGauss
import Sylvanite.Spec.Math.Quantum.RedSuites
import Sylvanite.Proof.Math.Quantum.ThinServers
import Sylvanite.Proof.Math.Quantum.PubSuites
/-! Reductions of the form `Final.Thin` for each suite. -/
open ENNReal
namespace Sylvanite.Suites
open Final Nizk Suite Consts Quantum Seeding Sylvanite.Cost
set_option maxRecDepth 8000
variable {K₁ K₂ : Type} [LinearOrder K₁] [LinearOrder K₂]

protected theorem _root_.Sylvanite.SuiteId.card_le (s : SuiteId) (q) :
    Fintype.card ((bridge s.fits (proofBytes s.fits s.proofFits)).I q) ≤ 2 ^ 31 := by
  have := s.lazySizes.kB
  refine card_class_le _ _ ⟨?_, ?_, ?_, by omega, ?_, ?_⟩ q <;> try simp only [Nat.card_eq_fintype_card]
  all_goals cases s <;> decide +kernel

protected theorem _root_.Sylvanite.SuiteId.execNums (s : SuiteId) :
    s.suite.OmuNums s.factor (s.mask / 1000 * (1 + 1 / 2 ^ 20)) s.K s.cl.cv := by
  cases s <;> (constructor <;> decide +kernel)

protected theorem _root_.Sylvanite.SuiteId.thinOne (s : SuiteId) (pk) {M : Reg Bytes} (κ₁) (κ₂ : M.D ↪ K₂) :
    s.setting.ThinOne (E := (s.thinParts pk).E) (lazyTyped s.setting.β) s.parts s.tryL s.pubL (K₁ := K₁) κ₁ κ₂ hot s.K s.thinBits :=
  fun hr hB hH hE hs hV => thin_parts κ₂ s.fits s.proofFits pk s.omuHyp (s.qextSound _ _ pk)
    (s.C.qext_fine (k := s.key) _ _ s.clOk s.clNorms pk s.numA) (s.pk_zkFirst _)
    s.pkHides s.faithful s.execNums (by clear * -; cases s <;> decide +kernel) (by clear * -; cases s <;> decide +kernel)
    s.card_le s.keyRate_le
    (rate_one 1000 s.keyRate rfl (by clear * -; cases s <;> decide)) s.tryL_law le_rfl
    ⟨s.publishes.same, s.publishes.shown, s.publishes.quiet, s.publishes.size⟩ (by norm_num) κ₁ hr hB hH hE hs hV

protected theorem _root_.Sylvanite.SuiteId.thinReads (s : SuiteId) (pk t) {M : Reg Bytes} (u A) (hA : Model.Calls A Scheme.wOther 0) :
    (s.thinParts pk).Reads (M := M) (cache s.setting.W t (s.setting.qguess (u + 1) A)) :=
  thin_reads s.fits s.proofFits s.small s.lazyFits s.clOk s.clNorms s.numA.thr pk
    s.parts s.tryL _ _ s.setting.Good t u A hA

protected theorem _root_.Sylvanite.SuiteId.thinPlain (s : SuiteId) (q) : (lazyTyped s.setting.β q).Cost (fun b => if Used b then 0 else 1) 0 :=
  lazyRead_unused _ (fun _ h => if_pos h) q

protected theorem _root_.Sylvanite.SuiteId.qloss_eq (s : SuiteId) : s.K * s.thinBits + 34 = s.qloss := by cases s <;> rfl

protected theorem _root_.Sylvanite.SuiteId.thinUnforgeable (s : SuiteId) (pk) {Leak} (f : ℕ → Leak) (M : Reg Bytes) (κ₁) (κ₂ : M.D ↪ K₂) :
    (s.thinParts pk).Unforgeable (K₁ := K₁) κ₁ κ₂ (s.D.qplay f M) (s.D.spec.mapLeak f) s.plain
      (s.setting.thinForger Data.emptyTag f) s.qloss :=
  s.qloss_eq ▸
  have ⟨_, _, hC⟩ := s.qClientCores.costs
  (s.setting.thin_unforgeable κ₁ κ₂ (k := s.plain) (K := s.K) (g := s.thinBits) rfl (by cases s <;> decide) hC (s.q_kdfCore M) s.keyTries256 rfl
    s.serverCores.cv (fun q => (hot_le q).trans (by omega)) s.verify_hot (s.thinOne pk κ₁ κ₂) _ _
    (s.thinReads pk _) s.thinPlain).mapLeak κ₂ f

end Sylvanite.Suites
