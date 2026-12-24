import Sylvanite.Spec.Suite
import Sylvanite.Spec.Forms.PasswordsPorterSealed
import Sylvanite.Proof.HeadlinePasswordsPorterRaid
import Sylvanite.Proof.Math.Passwords.Sealed.Main
import Sylvanite.Proof.Impl.Pw.YardSealedApi
import Sylvanite.Witness.PwYardSealed
/-! Steps towards the claims of Challenge/Hardening.lean, which states their limits. -/
namespace Sylvanite.Headline
open Final Final.Uc Suites Pw Impl Impl.Pw Quantum Nizk sylvanite_core ENNReal
set_option maxRecDepth 8000
variable {Leak : Type} (f : ℕ → Leak) (hard : Stretch → Final.Bytes → Final.Bytes → Final.Bytes)
  (shape : Final.Bytes → Option Shape) (g : Given) (M : Reg Final.Bytes)
  (hs : ∀ k, ∀ s ∈ shape k, s.resp < 2 ^ 20)

private theorem of [Raid.Channel] {M : Model Final.Bytes H} {T} {Γ : Played M Leak} {o o' a c μ δ off} (st : Stand T hard Γ)
    (hs : ∀ k, ∀ s ∈ shape k, s.resp < 2 ^ 20) (h : Hardening Γ shape o o' a c μ δ off) :
    Yard.Guarded shape Γ o (Raid.raidWork a c) μ δ (slipErr δ a c) (swap hard shape T) :=
  Yard.guarded hs st h.1 h.2.2.2
include hs in
protected theorem _root_.Sylvanite.SuiteId.web_sealed (s : SuiteId) (ht : s.tagged) : let _ := Raid.Channel.closed
    Yard.Guarded shape (s.D.played f hard) (s.D.plainOprf f hard s.plain)
      (Raid.raidWork (2 ^ 31) (2 ^ 42)) romTwin romErr (slipErr romErr (2 ^ 31) (2 ^ 42)) (swap hard shape (s.D.lazySpec.mapLeak f)) :=
  let _ := Raid.Channel.closed
  of hard shape (stand_lazy s.std f hard .rom) hs (s.harden f hard shape ht).1

protected theorem _root_.Sylvanite.SuiteId.web_sealed_code (s : SuiteId) (ht : s.tagged) : let _ := Raid.Channel.closed
    YardPlay.GuardedOnCode (g.on s) .rom (s.D.plainOprf Code.noAttempt g.hard s.plain)
      (Raid.raidWork (2 ^ 31) (2 ^ 42)) romTwin romErr (slipErr romErr (2 ^ 31) (2 ^ 42)) (swap g.hard (g.on s).shapes (s.D.lazySpec.mapLeak Code.noAttempt)) :=
  let _ := Raid.Channel.closed
  YardPlay.guardedOnCode (g.on s) _ (s.web_sealed Code.noAttempt g.hard (g.on s).shapes (YardPlay.shapes_resp _) ht)

include hs in
protected theorem _root_.Sylvanite.SuiteId.web_open_sealed (s : SuiteId) (ht : s.tagged) (hv : s.verifiable) : let _ := Raid.Channel.opened
    Yard.Guarded shape (s.D.played f hard) (s.D.verOprf f hard s.plain)
      (Raid.raidWork (2 ^ 31) (2 ^ 42)) romTwin romErr (slipErr romErr (2 ^ 31) (2 ^ 42)) (swap hard shape (s.D.lazySpec.mapLeak f)) :=
  let _ := Raid.Channel.opened
  of hard shape (stand_lazy s.std f hard .rom) hs (s.harden_open f hard shape ht hv).1

protected theorem _root_.Sylvanite.SuiteId.web_open_sealed_code (s : SuiteId) (ht : s.tagged) (hv : s.verifiable) : let _ := Raid.Channel.opened
    YardPlay.GuardedOnCode (g.on s) .rom (s.D.verOprf Code.noAttempt g.hard s.plain)
      (Raid.raidWork (2 ^ 31) (2 ^ 42)) romTwin romErr (slipErr romErr (2 ^ 31) (2 ^ 42)) (swap g.hard (g.on s).shapes (s.D.lazySpec.mapLeak Code.noAttempt)) :=
  let _ := Raid.Channel.opened
  YardPlay.guardedOnCode (g.on s) _ (s.web_open_sealed Code.noAttempt g.hard (g.on s).shapes (YardPlay.shapes_resp _) ht hv)

/-- On a toy host: a thief who knows the password tells the worlds apart, so does anyone if the generator repeats the key
as the handle, and an honest run keeps the claim in force. -/
theorem pw_web_sealed_witness : type_of% @Witness.PwYardSealed.robber_tells ∧ type_of% @Witness.PwYardSealed.reader_tells ∧
    type_of% @Witness.PwYardSealed.story_sound :=
  ⟨@Witness.PwYardSealed.robber_tells, @Witness.PwYardSealed.reader_tells, @Witness.PwYardSealed.story_sound⟩

end Sylvanite.Headline
