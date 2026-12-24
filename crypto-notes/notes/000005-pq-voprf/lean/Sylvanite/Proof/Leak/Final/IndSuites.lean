import Sylvanite.Spec.Suite
import Sylvanite.Spec.SuiteRust
import Sylvanite.Proof.HeadlineTrace
import Sylvanite.Proof.HeadlineKeccakTrace
import Sylvanite.Proof.HeadlineQTraced
import Sylvanite.Proof.Leak.Final.Ind
/-! `Blinds` for each suite and model. -/
namespace Sylvanite.Impl.Code
open Headline
open Final Suites Ind Aeneas.Std sylvanite_core
set_option maxRecDepth 8000

private theorem brief (cx P lo hi o) : Brief (completeP cx P lo hi (2 ^ 20) o) :=
  .completes (@completesIn .sponge ..) le_rfl (@completeIn_short .sponge _ _ _ _ _ _)

protected theorem _root_.Sylvanite.SuiteId.indLaws₀ (s : SuiteId) : IndLaws s.D.sim :=
  indLaws_data (T := s.setting) (setup := (s.setup ·)) rfl s.clientLaws

protected theorem _root_.Sylvanite.SuiteId.indLaws (s : SuiteId) : IndLaws s.D.simL :=
  indLaws_dataL (T := s.setting) (setup := (s.setup ·)) rfl s.leakCores

protected theorem _root_.Sylvanite.SuiteId.spec_blinds (s : SuiteId) {Leak} (f : ℕ → Leak) :
    IndRom Blinds s.plain (s.verifiable = true) (s.D.sim.mapLeak f) 0 ((s.D.spec.mapLeak f).play s.D.good Rom) :=
  romBlinds₀ (s.indLaws₀.mapLeak f) (s.secure f) (s.verifiable' · f)

protected theorem _root_.Sylvanite.SuiteId.q_spec_blinds (s : SuiteId) {Leak} (f : ℕ → Leak) (M) :
    IndQrom Blinds s.plain (s.verifiable = true) (s.D.sim.mapLeak f) 0 12 (s.D.qplay f M) :=
  qromBlinds₀ (s.indLaws₀.mapLeak f) (s.qprivate f M) (s.qverifiable · f M)

protected theorem _root_.Sylvanite.SuiteId.blinds (s : SuiteId) [Leak.Dict] {cx} (e : params_ctx.Ctx.new s.rust = .ok cx) :
    IndT Blinds s.traced (s.verifiable = true) s.D cx (Api.sizesN s.rust).minReq (Api.sizesN s.rust).maxReq (2 ^ 20) := fun m => by
  rw [tracedPlay, playMean_eq ((s.apiTraced e).1 m)]
  exact romBlinds (s.indLaws.addLeak (completesIn ..)) (Secure.addLeak (completesIn ..) s.leakSpec)
    fun hv => Verifiable.addLeak (completesIn ..) (s.leak_verifiable hv).1

protected theorem _root_.Sylvanite.SuiteId.q_blinds (s : SuiteId) [Leak.Dict] {cx} (e : params_ctx.Ctx.new s.rust = .ok cx) (M) :
    QIndT Blinds s.qtraced (s.verifiable = true) s.D cx (Api.sizesN s.rust).minReq (Api.sizesN s.rust).maxReq (2 ^ 20) 12 M := fun m => by
  rw [qtracedPlay, qplayMean_eq ((s.apiTraced e).1 m)]
  exact qromBlinds (s.indLaws.addLeak (completesIn ..)) (QPrivate.addLeak (completesIn ..) (s.q_leak_private _))
    fun hv => QVerifiable.addLeak (completesIn ..) (s.q_leak_verifiable hv _)

protected theorem _root_.Sylvanite.SuiteId.perm_blinds (s : SuiteId) {cx} (e : params_ctx.Ctx.new s.rust = .ok cx) (l : ℕ) (hl : 2 ^ 17 ≤ l) :
    IndP Blinds s.traced (s.verifiable = true) s.D cx (Api.sizesN s.rust).minReq (Api.sizesN s.rust).maxReq (2 ^ 20) l := fun m =>
  indPerm (s.indLaws.addLeak (@completesIn .sponge ..)) (s.carriesT (brief ..) hl fun _ => perm_refines m (@SuiteId.modes .sponge s _ e) _)
    (Secure.addLeak (@completesIn .sponge ..) s.leakSpec) fun hv => Verifiable.addLeak (@completesIn .sponge ..) (s.leak_verifiable hv).1

end Sylvanite.Impl.Code
