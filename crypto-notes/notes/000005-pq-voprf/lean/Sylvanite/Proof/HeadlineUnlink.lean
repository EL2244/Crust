import Sylvanite.Spec.Suite
import Sylvanite.Spec.SuiteRust
import Sylvanite.Proof.Headline
import Sylvanite.Proof.HeadlineKeccakTrace
import Sylvanite.Proof.HeadlineTrace
import Sylvanite.Proof.Math.Final.UnlinkTight
/-! Steps towards the claims of Challenge/Rom.lean, which states their limits. -/
namespace Sylvanite.Headline
open Final Suites Impl Code Aeneas.Std sylvanite_core
set_option maxRecDepth 8000

protected theorem _root_.Sylvanite.SuiteId.unlink (s : SuiteId) (hv : s.verifiable) :
    (∀ {Leak} (f : ℕ → Leak), UnlinkRom ((s.D.spec.mapLeak f).play s.D.good Rom) s.P.nMain 0 s.plain) ∧
    ∀ twice h, UnlinkRom (apiPlay s.D s.rust.id twice h) s.P.nMain 0 s.plain :=
  have u := fun {Leak} (f : ℕ → Leak) => s.D.unlinkTight (T := s.setting) (setup := (s.setup ·))
    (s.sel hv) (s.checks hv).1 (s.checks hv).2 rfl rfl s.clientCores f
  ⟨u, fun twice h => apiPlay_eq (D := s.D) (fun O h => @SuiteId.code O h s _) twice h ▸ u _⟩

protected theorem _root_.Sylvanite.SuiteId.unlinkL (s : SuiteId) (hv : s.verifiable) {Leak} {E : View → Comp _ _ (_ → Leak)} {c} (h : Completes E c) :
    UnlinkRom ((s.D.specL.addLeak E).play s.D.good Rom) s.P.nMain c s.traced :=
  s.D.unlinkTightL (T := s.setting) (setup := (s.setup ·)) (s.sel hv) (s.checks hv).1 (s.checks hv).2 rfl rfl s.leakCores h

protected theorem _root_.Sylvanite.SuiteId.unlink_traced (s : SuiteId) (hv : s.verifiable) [Leak.Dict] {cx} (e : params_ctx.Ctx.new s.rust = .ok cx) (m : Code.Mode) :
    UnlinkRom (tracedPlay s.D cx m) s.P.nMain (2 ^ 20) s.traced := by
  rw [tracedPlay, playMean_eq ((s.apiTraced e).1 m)]
  exact (s.unlinkL hv) (completesIn ..)

protected theorem _root_.Sylvanite.SuiteId.perm_unlink_traced (s : SuiteId) (hv : s.verifiable) {cx} (e : params_ctx.Ctx.new s.rust = .ok cx) (m : Code.Mode) (l : ℕ) (hl : 2 ^ 17 ≤ l) :
    UnlinkTight (tracedPermPlay s.D cx.s.id m) (fun A n N => WithinP l A (fun _ => []) Unlink.calls n N)
      s.P.nMain (2 ^ 20) s.traced slack :=
  UnlinkRom.perm (s.carriesT (.completes (@completesIn .sponge ..) le_rfl (@completeIn_short .sponge _ _ _ _ _ _))
    hl fun _ => (s.perm_traced e m l hl).1.1.2 _) (s.unlinkL hv (@completesIn .sponge ..))

end Sylvanite.Headline
