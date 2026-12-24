import Sylvanite.Spec.Suite
import Sylvanite.Proof.Impl.Pw.Clip
import Sylvanite.Proof.Math.Passwords.InstAll
import Sylvanite.Proof.Math.Passwords.ArgonInst
import Sylvanite.Proof.Math.Cost.KeylessUc
import Sylvanite.Proof.Math.Uc.SecureSuites
import Sylvanite.Proof.Impl.Pw.Restart
import Sylvanite.Proof.Impl.Pw.RaidPlays
import Sylvanite.Proof.Impl.Pw.RecoverApi
/-! Steps towards the claims of Challenge/Hardening.lean, which states their limits. -/
namespace Sylvanite.Headline
open Final Suites Pw Pw.Raid.Argon sylvanite_core ENNReal
set_option maxRecDepth 8000
variable {Leak : Type} (f : ℕ → Leak) (hard : Stretch → Final.Bytes → Final.Bytes → Final.Bytes)
  (shape : Final.Bytes → Option Shape)

protected theorem _root_.Sylvanite.SuiteId.sim (s : SuiteId) (ht : s.tagged) : RomSimBy hard (s.D.played f hard) (s.D.spec.mapLeak f) (2 ^ 31) (2 ^ 42) false
    (s.D.plainOprf f hard s.plain) (s.D.ucSim.mapLeak f) :=
  data_plain f hard s.std (setup := (s.setup ·)) (s.simulates (s.oneInput ht) f)
protected theorem _root_.Sylvanite.SuiteId.simV (s : SuiteId) (ht : s.tagged) (hv : s.verifiable) : RomSimBy hard (s.D.played f hard) (s.D.spec.mapLeak f) (2 ^ 31) (2 ^ 42) true
    (s.D.verOprf f hard s.plain) (s.D.ucSim.mapLeak f) :=
  data_verifiable f hard s.std (setup := (s.setup ·)) (s.simulatesVerifiable hv f)

protected theorem _root_.Sylvanite.SuiteId.harden (s : SuiteId) (ht : s.tagged) : let _ := Raid.Channel.closed
    let o := s.D.plainOprf f hard s.plain
    Hardening (s.D.played f hard) shape o o (2 ^ 31) (2 ^ 42) romTwin romErr true ∧
    Raid.Stretched (s.D.played f hard) shape o (argWork (2 ^ 31) (2 ^ 42)) romTwin argErr :=
  let _ := Raid.Channel.closed
  ⟨hardening_rom f hard s.std (s.oneInput ht) (by norm_num) (by norm_num) (s.sim f hard ht) (s.sim f hard ht),
    stretched_rom (s.oneInput ht) ⟨_, s.sim f hard ht⟩⟩

/-- Anyone may reply for the service. The term `verOprf` charges `2 ^ -s.e` for each session of the web server, honest
ones too. -/
protected theorem _root_.Sylvanite.SuiteId.harden_open (s : SuiteId) (ht : s.tagged) (hv : s.verifiable) : let _ := Raid.Channel.opened
    let o := s.D.verOprf f hard s.plain
    let o' := s.D.plainOprf f hard s.plain
    Hardening (s.D.played f hard) shape o o' (2 ^ 31) (2 ^ 42) romTwin romErr true ∧
    Raid.Stretched (s.D.played f hard) shape o (argWork (2 ^ 31) (2 ^ 42)) romTwin argErr ∧
    Harden.Undeniable (s.D.played f hard) shape o :=
  let _ := Raid.Channel.opened
  ⟨hardening_rom f hard s.std (s.oneInput ht) (by norm_num) (by norm_num) (s.simV f hard ht hv) (s.sim f hard ht),
    stretched_rom (s.oneInput ht) ⟨_, s.simV f hard ht hv⟩, Harden.undeniable_of (s.simV f hard ht hv).worlds⟩

end Sylvanite.Headline
