import Sylvanite.Spec.Suite
import Sylvanite.Spec.Forms.PasswordsPorterRaid
import Sylvanite.Proof.HeadlinePasswordsCode
import Sylvanite.Proof.Math.Passwords.Crowd.Stand
import Sylvanite.Proof.Math.Passwords.Crowd.RaidMain
import Sylvanite.Proof.Math.Passwords.Yard.Main
import Sylvanite.Proof.Impl.Pw.YardCode
/-! Steps towards the claims of Challenge/Hardening.lean, which states their limits. -/
namespace Sylvanite.Headline
open Final Final.Uc Suites Pw Impl Impl.Pw Quantum Nizk sylvanite_core ENNReal
set_option maxRecDepth 8000
variable {Leak : Type} (f : ℕ → Leak) (hard : Stretch → Final.Bytes → Final.Bytes → Final.Bytes)
  (shape : Final.Bytes → Option Shape) (g : Given) (M : Reg Final.Bytes)
  (hs : ∀ k, ∀ s ∈ shape k, s.resp < 2 ^ 20)

private theorem of [Raid.Channel] {M : Model Final.Bytes H} {T} {Γ : Played M Leak} {o o' a c μ δ off} (st : Stand T hard Γ)
    (hs : ∀ k, ∀ s ∈ shape k, s.resp < 2 ^ 20)
    (h : Hardening Γ shape o o' a c μ δ off) :
    Yard.Raided shape Γ o (Raid.raidWork a c) μ δ (slipErr δ a c) (Yard.thief shape T hard) :=
  Yard.raided shape st hs h.1 h.2.2.2
include hs in
protected theorem _root_.Sylvanite.SuiteId.web_raid (s : SuiteId) (ht : s.tagged) : let _ := Raid.Channel.closed
    Yard.Raided shape (s.D.played f hard) (s.D.plainOprf f hard s.plain)
      (Raid.raidWork (2 ^ 31) (2 ^ 42)) romTwin romErr (slipErr romErr (2 ^ 31) (2 ^ 42)) (Yard.thief shape (s.D.lazySpec.mapLeak f) hard) :=
  let _ := Raid.Channel.closed
  of hard shape (stand_lazy s.std f hard .rom) hs (s.harden f hard shape ht).1

protected theorem _root_.Sylvanite.SuiteId.web_raid_code (s : SuiteId) (ht : s.tagged) : let _ := Raid.Channel.closed
    YardPlay.RaidedOnCode (g.on s) .rom (s.D.plainOprf Code.noAttempt g.hard s.plain)
      (Raid.raidWork (2 ^ 31) (2 ^ 42)) romTwin romErr (slipErr romErr (2 ^ 31) (2 ^ 42)) (Yard.thief (g.on s).shapes (s.D.lazySpec.mapLeak Code.noAttempt) g.hard) :=
  let _ := Raid.Channel.closed
  YardPlay.raidedOnCode (g.on s) _ (Yard.guessing_linear _) (Yard.forging_linear _)
    (s.web_raid Code.noAttempt g.hard (g.on s).shapes (YardPlay.shapes_resp _) ht)

include hs in
protected theorem _root_.Sylvanite.SuiteId.web_open_raid (s : SuiteId) (ht : s.tagged) (hv : s.verifiable) : let _ := Raid.Channel.opened
    Yard.Raided shape (s.D.played f hard) (s.D.verOprf f hard s.plain)
      (Raid.raidWork (2 ^ 31) (2 ^ 42)) romTwin romErr (slipErr romErr (2 ^ 31) (2 ^ 42)) (Yard.thief shape (s.D.lazySpec.mapLeak f) hard) :=
  let _ := Raid.Channel.opened
  of hard shape (stand_lazy s.std f hard .rom) hs (s.harden_open f hard shape ht hv).1

protected theorem _root_.Sylvanite.SuiteId.web_open_raid_code (s : SuiteId) (ht : s.tagged) (hv : s.verifiable) : let _ := Raid.Channel.opened
    YardPlay.RaidedOnCode (g.on s) .rom (s.D.verOprf Code.noAttempt g.hard s.plain)
      (Raid.raidWork (2 ^ 31) (2 ^ 42)) romTwin romErr (slipErr romErr (2 ^ 31) (2 ^ 42)) (Yard.thief (g.on s).shapes (s.D.lazySpec.mapLeak Code.noAttempt) g.hard) :=
  let _ := Raid.Channel.opened
  YardPlay.raidedOnCode (g.on s) _ (Yard.guessing_linear _) (Yard.forging_linear _)
    (s.web_open_raid Code.noAttempt g.hard (g.on s).shapes (YardPlay.shapes_resp _) ht hv)

end Sylvanite.Headline
