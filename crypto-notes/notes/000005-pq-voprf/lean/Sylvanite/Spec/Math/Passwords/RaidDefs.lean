import Sylvanite.Spec.Passwords.HardenRaid
import Sylvanite.Spec.Lemmas.Math.Passwords.Thief
import Sylvanite.Spec.Math.Passwords.BridgeDefs
import Sylvanite.Spec.Math.Passwords.ToolsDefs
import Sylvanite.Spec.Lemmas.Math.Hash
import Sylvanite.Spec.Lemmas.Math.Sample.Small
import Sylvanite.Spec.Lemmas.Math.Oracle.Hidden
import Sylvanite.Spec.Lemmas.Math.Final.Basic
/-! What the winning conditions of the raid read of a site. -/
open ENNReal
namespace Sylvanite.Pw.Raid
open Final Final.Uc Final.Model
open Harden (Cfg Net Waiting Opened Web Record enrol verify rekey)
/-- What the winning conditions read. -/
def Site.view {K St SK} (s : Site K St SK) : Site Unit Unit Unit :=
  { secrets := s.secrets.map (·.1, ()), pw := s.pw, asked := s.asked, mine := s.mine, calls := s.calls
    exposed := s.exposed, stolen := s.stolen, corrupt := s.corrupt, tried := s.tried, lost := s.lost
    forged := s.forged }
end Sylvanite.Pw.Raid
