import Sylvanite.Proof.Math.SuiteFacts
import Sylvanite.Spec.SuiteRust
import Sylvanite.Proof.HeadlineTrace
import Sylvanite.Proof.HeadlineKeccakTrace
import Sylvanite.Proof.HeadlineQLive
import Sylvanite.Proof.Leak.Final.Defined
import Sylvanite.Proof.Leak.Final.Most
/-! Steps towards the claims of Challenge/Live.lean, which states their limits. -/
namespace Sylvanite.Headline
open Final Suites Impl Code Quantum Nizk Consts Aeneas.Std sylvanite_core
set_option maxRecDepth 8000

private theorem brief (cx P lo hi o) : Brief (completeP cx P lo hi (2 ^ 20) o) :=
  .completes (@completesIn .sponge ..) le_rfl (@completeIn_short .sponge _ _ _ _ _ _)

private theorem tags [Leak.Dict] {cx} (h : Leak.Checked cx) (P lo hi c m v) :
    (completeIn cx P lo hi c m v).Cost tagKind (65 * v.asks) :=
  Leak.completeIn_kinds h tagKind_le (n := 65) (p := fun v => 65 * v.asks) (fun _ _ _ => le_rfl)
    (.inl ⟨le_rfl, fun _ a b => if_neg (not_or.2 ⟨a, b⟩)⟩) P lo hi c m v

protected theorem _root_.Sylvanite.SuiteId.liveTraced (s : SuiteId) : s.setting.QLive s.blindRate s.blindBits s.tagBits :=
  ⟨⟨s.zk, s.encUnits, by cases s <;> norm_num, by cases s <;> norm_num,
    qfails_of s.client (s.cl_qzk _) (Hvzk.sysSim_steady _ _) s.blindRate_le⟩,
    s.tagFails, rfl, by cases s <;> decide +kernel⟩

protected theorem _root_.Sylvanite.SuiteId.lively (s : SuiteId) : Lively s.D s.blindBits s.tagBits :=
  .of (T := s.setting) (setup := (s.setup ·)) rfl s.leakCores s.clientCores s.rates s.liveTraced
    s.kdfApart s.apart

protected theorem _root_.Sylvanite.SuiteId.defined_traced (s : SuiteId) [Leak.Dict] {cx} (e : params_ctx.Ctx.new s.rust = .ok cx) :
    DefinedT s.D cx (Api.sizesN s.rust).minReq (Api.sizesN s.rust).maxReq (2 ^ 20) s.traced s.blindBits s.tagBits :=
  s.lively.definedT (s.apiTraced e).1 s.leakSpec

protected theorem _root_.Sylvanite.SuiteId.q_defined_traced (s : SuiteId) [Leak.Dict] {cx} (e : params_ctx.Ctx.new s.rust = .ok cx) (M) :
    QDefinedT s.D cx (Api.sizesN s.rust).minReq (Api.sizesN s.rust).maxReq (2 ^ 20) s.qtraced s.blindBits s.tagBits 12 M :=
  s.lively.qdefinedT (s.apiTraced e).1 (tags (s.checked e) _ _ _ _) (s.q_leak_private M)

protected theorem _root_.Sylvanite.SuiteId.perm_defined_traced (s : SuiteId) {cx} (e : params_ctx.Ctx.new s.rust = .ok cx) (l : ℕ) (hl : 2 ^ 17 ≤ l) :
    DefinedPT s.D cx (Api.sizesN s.rust).minReq (Api.sizesN s.rust).maxReq (2 ^ 20) s.traced s.blindBits s.tagBits l :=
  s.lively.definedPT (fun m => s.carriesT (brief ..) hl fun _ => (s.perm_traced e m l hl).1.1.2 _) s.leakSpec

end Sylvanite.Headline
