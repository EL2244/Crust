import Sylvanite.Spec.Suite
import Sylvanite.Spec.SuiteRust
import Sylvanite.Proof.HeadlineQTraced
import Sylvanite.Proof.HeadlineKeccakTrace
import Sylvanite.Proof.Math.Quantum.UnlinkTight
/-! Steps towards the claims of Challenge/Qrom.lean, which states their limits. -/
namespace Sylvanite.Headline
open Final Suites Impl Code Aeneas.Std sylvanite_core
set_option maxRecDepth 8000

protected theorem _root_.Sylvanite.SuiteId.q_unlink (s : SuiteId) (hv : s.verifiable) (M) :
    (∀ {Leak} (f : ℕ → Leak), UnlinkQrom (s.D.qplay f M) s.P.nMain 0 12 s.plain) ∧
    ∀ twice h, UnlinkQrom (qapiPlay s.D s.rust.id twice h M) s.P.nMain 0 12 s.plain :=
  have u := fun {Leak} (f : ℕ → Leak) => s.D.qunlinkTight (T := s.setting) (setup := (s.setup ·))
    (s.sel hv) (s.checks hv).1 (s.checks hv).2 rfl rfl s.qTightCores f M
  ⟨u, fun twice h => qapiPlay_eq (D := s.D) (fun O h => @SuiteId.code O h s _) twice h M ▸ u _⟩

protected theorem _root_.Sylvanite.SuiteId.qunlinkL (s : SuiteId) (hv : s.verifiable) {Leak} {E : View → Comp _ _ (_ → Leak)} {c} (h : Completes E c) (M) :
    UnlinkQrom ((s.D.specL.addLeak E).play s.D.good (Qrom M)) s.P.nMain c 12 s.qtraced :=
  s.D.qunlinkTightL (T := s.setting) (setup := (s.setup ·)) (s.sel hv) (s.checks hv).1 (s.checks hv).2 rfl rfl
    (s.qLeakCores (by cases s <;> decide +kernel)) h M

protected theorem _root_.Sylvanite.SuiteId.q_unlink_traced (s : SuiteId) (hv : s.verifiable) [Leak.Dict] {cx} (e : params_ctx.Ctx.new s.rust = .ok cx) (m : Code.Mode) (M) :
    UnlinkQrom (qtracedPlay s.D cx M m) s.P.nMain (2 ^ 20) 12 s.qtraced := by
  rw [qtracedPlay, qplayMean_eq (s.tracedRefines e m)]
  exact (s.qunlinkL hv) (completesIn ..) M

end Sylvanite.Headline
