import Sylvanite.Spec.Suite
import Sylvanite.Spec.SuiteRust
import Sylvanite.Proof.HeadlineLeak
import Sylvanite.Proof.HeadlineLeakQLists
import Sylvanite.Proof.HeadlineQRed
import Sylvanite.Proof.Leak.Final.Suites
import Sylvanite.Proof.Leak.Final.QRedClaims
import Sylvanite.Spec.Leak.QExtraRed
import Sylvanite.Proof.Math.Quantum.ListShort
import Sylvanite.Proof.Math.Sponge.QSecure
/-! Steps towards the claims of Challenge/Traces.lean, which states their limits. -/
namespace Sylvanite.Headline
open Final Suites Impl Aeneas.Std sylvanite_core
set_option maxRecDepth 8000

variable [Leak.Dict]

protected theorem _root_.Sylvanite.SuiteId.q_final (s : SuiteId) {cx} (e : params_ctx.Ctx.new s.rust = .ok cx) (pk M κ₁ κ₂) :
    Code.QSecureT s.D cx (Api.sizesN s.rust).minReq (Api.sizesN s.rust).maxReq (2 ^ 20) s.qtraced 12 s.qloss M
      ((s.D.thin pk s.gaussC s.gaussB ⟨0, s.tries_pos⟩).reds (K₁ := ℕ) (K₂ := ℕ) κ₁ κ₂ s.D.forgerL) :=
  Code.qsecureT (s.tracedRefines e) (s.q_leak_unforgeable_red pk M κ₁ κ₂) (s.q_leak_private M)

protected theorem _root_.Sylvanite.SuiteId.q_final_seek (s : SuiteId) {cx} (e : params_ctx.Ctx.new s.rust = .ok cx) (pk π M κ₁ κ₂) :
    Code.QSeekT s.D cx (Api.sizesN s.rust).minReq (Api.sizesN s.rust).maxReq (2 ^ 20) s.qtraced M (Count.heardAt (2 ^ 20))
      (s.D.thin pk s.gaussC s.gaussB ⟨0, s.tries_pos⟩) κ₁ κ₂
      (QPrfL.seekOmuT s.shows s.setting (Leak.keptLazy s.C s.cl s.key) (s.D.thin pk s.gaussC s.gaussB ⟨0, s.tries_pos⟩) π)
      (QPrfL.seekPwT s.shows s.setting (Leak.keptLazy s.C s.cl s.key) (s.D.thin pk s.gaussC s.gaussB ⟨0, s.tries_pos⟩) π) :=
  have s' := s.searchesH pk π M κ₁ κ₂
  Code.qseekT (s.tracedRefines e) (s.checked e) (by norm_num) s'.1 s'.2

protected theorem _root_.Sylvanite.SuiteId.q_final_stop (s : SuiteId) {cx} (e : params_ctx.Ctx.new s.rust = .ok cx) (pk p π M κ₁ κ₂ κ₃) :
    Code.QStopT s.D cx (Api.sizesN s.rust).minReq (Api.sizesN s.rust).maxReq (2 ^ 20) s.qtraced M (Count.heardAt (2 ^ 20))
      (s.D.thin pk s.gaussC s.gaussB ⟨0, s.tries_pos⟩) s.setting π κ₁ κ₂
      (QPrfL.makerL s.shows s.setting (Leak.keptLazy s.C s.cl s.key)) (QPrfL.prfOn s.shows s.setting)
      (QPrfL.guessOn s.shows s.setting)
      (QPrfL.simulatorT (K := ℕ) s.shows s.setting (s.D.thin pk s.gaussC s.gaussB ⟨0, s.tries_pos⟩) π s.tags p κ₃) :=
  have s' := s.stopsH pk p π M κ₁ κ₂ κ₃
  Code.qstopT (s.tracedRefines e) (s.checked e) (by norm_num) (fun _ _ => QPrfL.thinOuterL_steady (QPrf.TS.thinSim_steady _))
    s'.1 s'.2

protected theorem _root_.Sylvanite.SuiteId.q_final_adds (s : SuiteId) {cx} (_e : params_ctx.Ctx.new s.rust = .ok cx) (M) :
    Code.QAddsT cx (Api.sizesN s.rust).minReq (Api.sizesN s.rust).maxReq (2 ^ 20) M s.P :=
  Code.qaddsT _ _ _ _ _ _

protected theorem _root_.Sylvanite.SuiteId.q_final_ops (s : SuiteId) {cx} (_e : params_ctx.Ctx.new s.rust = .ok cx) (pk M) :
    Code.QBriskT cx (Api.sizesN s.rust).minReq (Api.sizesN s.rust).maxReq (2 ^ 20) M
      (s.D.thin pk s.gaussC s.gaussB ⟨0, s.tries_pos⟩) s.P s.D.forgerL :=
  Code.qbriskT _ _ _ _ _ _ (s.q_red_ops pk M).2

protected theorem _root_.Sylvanite.SuiteId.q_final_verifiable (s : SuiteId) (hv : s.verifiable) {cx} (e : params_ctx.Ctx.new s.rust = .ok cx) (M) :
    Code.QVerifiableT s.D cx (Api.sizesN s.rust).minReq (Api.sizesN s.rust).maxReq (2 ^ 20) s.qtraced 12 M :=
  Code.qverifiableT (s.tracedRefines e) ((s.q_leak_verifiable hv) M)

end Sylvanite.Headline
