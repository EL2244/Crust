import Sylvanite.Spec.Suite
import Sylvanite.Proof.Math.Passwords.Sure.YardInv
import Sylvanite.Proof.Math.Passwords.Sure.YardLedger
import Sylvanite.Proof.Math.Passwords.InstAll
import Sylvanite.Proof.Math.Uc.SecureSuites
import Sylvanite.Proof.Math.Uc.QRMain
import Sylvanite.Proof.Math.Leak.QAimOps
import Sylvanite.Proof.Math.Quantum.ListSuites
/-! `Yard.Sure` for the two suites. -/
namespace Sylvanite.Pw.Yard
open Final Final.Uc Suites Quantum Nizk ENNReal
set_option maxRecDepth 8000
variable [Raid.Channel]

section
variable {Leak : Type} (f : ℕ → Leak) (hard : Stretch → Final.Bytes → Final.Bytes → Final.Bytes)
  (shape : Final.Bytes → Option Shape) (M : Reg Final.Bytes) {r : Rate} (u : ℕ) {t₀ t₁ : ℕ} (W : Window (r, r) t₀ t₁)
include W

protected theorem _root_.Sylvanite.SuiteId.sure (s : SuiteId) (ht : s.tagged) : let o := s.D.plainOprf f hard s.plain
    Sure shape false r u t₀ t₁ (s.D.played f hard) o (fun b => romErr b.calls (Raid.raidWork (2 ^ 31) (2 ^ 42) b)) o :=
  have h rates tenant := heeded_rom (data_plain f hard s.std (setup := (s.setup ·)) (s.simulates (s.oneInput ht) f))
    (Sure.guards (firm := false) hard shape rates tenant nofun)
  ⟨h, fun _ _ => live_of _ _ _ W _ (.refl hard _ _) (h _ _)⟩

protected theorem _root_.Sylvanite.SuiteId.sureV (s : SuiteId) (ht : s.tagged) (hv : s.verifiable) : let o := s.D.verOprf f hard s.plain
    Sure shape true r u t₀ t₁ (s.D.played f hard) o (fun b => romErr b.calls (Raid.raidWork (2 ^ 31) (2 ^ 42) b))
      (o.cap (units 1 r u t₀ t₁)) :=
  ⟨fun rates tenant => heeded_rom (data_verifiable f hard s.std (setup := (s.setup ·)) (s.simulatesVerifiable hv f))
      (Sure.guards (firm := true) (ver := true) hard shape rates tenant fun _ => rfl),
    fun rates tenant => live_of _ _ _ W _ (caps_rom f hard _ _ _) (heeded_rom
      (data_limited f hard _ s.std (setup := (s.setup ·)) (s.simulatesVerifiable hv f))
      (Sure.guards (firm := true) (ver := true) hard shape rates tenant fun _ => rfl))⟩

end

end Sylvanite.Pw.Yard
