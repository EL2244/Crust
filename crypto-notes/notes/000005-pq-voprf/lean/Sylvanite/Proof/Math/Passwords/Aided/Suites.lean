import Sylvanite.Spec.Suite
import Sylvanite.Proof.Math.Passwords.Aided.Kit
import Sylvanite.Proof.HeadlinePasswords
/-! The suites' simulators can be shadowed. -/
namespace Sylvanite.Pw
open Final Final.Uc Suites Headline
set_option maxRecDepth 8000
variable {Leak : Type} (f : ℕ → Leak) (hard : Stretch → Final.Bytes → Final.Bytes → Final.Bytes)

protected theorem _root_.Sylvanite.SuiteId.aid (s : SuiteId) (ht : s.tagged) : RomAid hard (s.D.played f hard) (s.D.spec.mapLeak f) (2 ^ 31) (2 ^ 42) false
    (s.D.plainOprf f hard s.plain) (s.D.ucSim.mapLeak f) :=
  RomSimBy.data s.std f (setup := (s.setup ·)) (s.oneInput ht) (data_plain f hard s.std (setup := (s.setup ·)) (s.simulates (s.oneInput ht) f))
protected theorem _root_.Sylvanite.SuiteId.aidV (s : SuiteId) (ht : s.tagged) (hv : s.verifiable) : RomAid hard (s.D.played f hard) (s.D.spec.mapLeak f) (2 ^ 31) (2 ^ 42) true
    (s.D.verOprf f hard s.plain) (s.D.ucSim.mapLeak f) :=
  RomSimBy.data s.std f (setup := (s.setup ·)) (s.oneInput ht) (data_verifiable f hard s.std (setup := (s.setup ·)) (s.simulatesVerifiable hv f))

end Sylvanite.Pw
