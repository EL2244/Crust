import Sylvanite.Spec.Suite
import Sylvanite.Proof.HeadlinePasswordsCode
import Sylvanite.Proof.Math.Passwords.Aided.Shadow
import Sylvanite.Proof.Math.Passwords.Aided.Suites
import Sylvanite.Spec.Passwords.CrowdUses
import Sylvanite.Proof.Math.Passwords.YardOff.SealedTwin
import Sylvanite.Proof.Impl.Pw.YardSealedOff
import Sylvanite.Witness.PwYardSealedOff
/-! Steps towards the claims of Challenge/Hardening.lean, which states their limits. -/
namespace Sylvanite.Headline
open Final Final.Uc Suites Pw Impl Impl.Pw Nizk sylvanite_core ENNReal
set_option maxRecDepth 8000
variable {Leak : Type} (f : ℕ → Leak) (hard : Stretch → Final.Bytes → Final.Bytes → Final.Bytes)
  (shape : Final.Bytes → Option Shape) (g : Given) (hs : ∀ k, ∀ s ∈ shape k, s.resp < 2 ^ 20)

include hs in
protected theorem _root_.Sylvanite.SuiteId.web_sealed_offline (s : SuiteId) (ht : s.tagged) : let _ := Raid.Channel.closed
    Yard.SealedOff shape (s.D.played f hard) (s.D.plainOprf f hard s.plain)
      (Raid.raidWork (2 ^ 31) (2 ^ 42)) romTwin romErr :=
  let _ := Raid.Channel.closed
  Yard.sealedOff_le (s.aid f hard ht) (shadow _ _ _ _ (s.oneInput ht)) hs

protected theorem _root_.Sylvanite.SuiteId.web_sealed_offline_code (s : SuiteId) (ht : s.tagged) : let _ := Raid.Channel.closed
    YardPlay.SealedOffOnCode (g.on s) .rom (s.D.plainOprf Code.noAttempt g.hard s.plain)
      (Raid.raidWork (2 ^ 31) (2 ^ 42)) romTwin romErr :=
  let _ := Raid.Channel.closed
  YardPlay.sealedOffOnCode (g.on s) _ (s.web_sealed_offline Code.noAttempt g.hard (g.on s).shapes (YardPlay.shapes_resp _) ht)

include hs in
protected theorem _root_.Sylvanite.SuiteId.web_open_sealed_offline (s : SuiteId) (ht : s.tagged) (hv : s.verifiable) : let _ := Raid.Channel.opened
    Yard.SealedOff shape (s.D.played f hard) (s.D.verOprf f hard s.plain)
      (Raid.raidWork (2 ^ 31) (2 ^ 42)) romTwin romErr :=
  let _ := Raid.Channel.opened
  Yard.sealedOff_le (s.aidV f hard ht hv) (shadow _ _ _ _ (s.oneInput ht)) hs

protected theorem _root_.Sylvanite.SuiteId.web_open_sealed_offline_code (s : SuiteId) (ht : s.tagged) (hv : s.verifiable) : let _ := Raid.Channel.opened
    YardPlay.SealedOffOnCode (g.on s) .rom (s.D.verOprf Code.noAttempt g.hard s.plain)
      (Raid.raidWork (2 ^ 31) (2 ^ 42)) romTwin romErr :=
  let _ := Raid.Channel.opened
  YardPlay.sealedOffOnCode (g.on s) _ (s.web_open_sealed_offline Code.noAttempt g.hard (g.on s).shapes (YardPlay.shapes_resp _) ht hv)

end Sylvanite.Headline
