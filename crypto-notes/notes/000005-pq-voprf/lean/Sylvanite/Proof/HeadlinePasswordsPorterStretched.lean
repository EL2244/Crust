import Sylvanite.Spec.Suite
import Sylvanite.Proof.HeadlinePasswordsPorterRaid
import Sylvanite.Proof.Math.Passwords.YardOff.Argon
import Sylvanite.Proof.Impl.Pw.YardArgon
/-! The part of `harden` with Argon2id as a random function. -/
namespace Sylvanite.Headline
open Final Final.Uc Suites Pw Pw.Raid.Argon Impl Impl.Pw Nizk sylvanite_core ENNReal
set_option maxRecDepth 8000
variable {Leak : Type} (f : ℕ → Leak) (hard : Stretch → Final.Bytes → Final.Bytes → Final.Bytes)
  (shape : Final.Bytes → Option Shape) (g : Given) (hs : ∀ k, ∀ s ∈ shape k, s.resp < 2 ^ 20)

include hs in
protected theorem _root_.Sylvanite.SuiteId.web_stretched (s : SuiteId) (ht : s.tagged) : let _ := Raid.Channel.closed
    Yard.Stretched shape (s.D.played f hard) (s.D.plainOprf f hard s.plain)
      (argWork (2 ^ 31) (2 ^ 42)) romTwin argErr (slipErr romErr (2 ^ 31) (2 ^ 42)) (Yard.thiefA shape (s.D.lazySpec.mapLeak f) hard) :=
  let _ := Raid.Channel.closed
  Yard.stretched shape (Γ := fun F {_ _ _} => s.D.played f F) (fun F => stand_lazy s.std f F .rom) hs
    (s.harden f hard shape ht).2 fun F => (s.harden f F shape ht).1.2.2.2

protected theorem _root_.Sylvanite.SuiteId.web_stretched_code (s : SuiteId) (ht : s.tagged) : let _ := Raid.Channel.closed
    YardPlay.StretchedOnCode (g.on s) .rom (s.D.plainOprf Code.noAttempt g.hard s.plain)
      (argWork (2 ^ 31) (2 ^ 42)) romTwin argErr (slipErr romErr (2 ^ 31) (2 ^ 42))
      (Yard.thiefA (g.on s).shapes (s.D.lazySpec.mapLeak Code.noAttempt) g.hard) :=
  let _ := Raid.Channel.closed
  YardPlay.stretchedOnCode (g.on s) _ (s.web_stretched Code.noAttempt g.hard (g.on s).shapes (YardPlay.shapes_resp _) ht)

include hs in
protected theorem _root_.Sylvanite.SuiteId.web_open_stretched (s : SuiteId) (ht : s.tagged) (hv : s.verifiable) : let _ := Raid.Channel.opened
    Yard.Stretched shape (s.D.played f hard) (s.D.verOprf f hard s.plain)
      (argWork (2 ^ 31) (2 ^ 42)) romTwin argErr (slipErr romErr (2 ^ 31) (2 ^ 42)) (Yard.thiefA shape (s.D.lazySpec.mapLeak f) hard) :=
  let _ := Raid.Channel.opened
  Yard.stretched shape (Γ := fun F {_ _ _} => s.D.played f F) (fun F => stand_lazy s.std f F .rom) hs
    (s.harden_open f hard shape ht hv).2.1 fun F => (s.harden_open f F shape ht hv).1.2.2.2

protected theorem _root_.Sylvanite.SuiteId.web_open_stretched_code (s : SuiteId) (ht : s.tagged) (hv : s.verifiable) : let _ := Raid.Channel.opened
    YardPlay.StretchedOnCode (g.on s) .rom (s.D.verOprf Code.noAttempt g.hard s.plain)
      (argWork (2 ^ 31) (2 ^ 42)) romTwin argErr (slipErr romErr (2 ^ 31) (2 ^ 42))
      (Yard.thiefA (g.on s).shapes (s.D.lazySpec.mapLeak Code.noAttempt) g.hard) :=
  let _ := Raid.Channel.opened
  YardPlay.stretchedOnCode (g.on s) _ (s.web_open_stretched Code.noAttempt g.hard (g.on s).shapes (YardPlay.shapes_resp _) ht hv)

end Sylvanite.Headline
