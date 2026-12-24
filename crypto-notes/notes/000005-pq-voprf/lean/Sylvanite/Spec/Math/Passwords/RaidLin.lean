import Sylvanite.Spec.Passwords.HardenRaid
import Sylvanite.Spec.Math.Passwords.LinHarden
/-! Maps on the jobs and sites of the raid, through maps on keys, session states and secret keys. -/
namespace Sylvanite.Pw.Raid
open Final Harden
variable {K St SK K' St' SK' : Type}
def Job.map (g : St → St') (j : Job St) : Job St' := ⟨j.tenant, j.msg, j.p.map g, j.kind⟩
def Site.map (f : K → K') (g : St → St') (h : SK → SK') (s : Site K St SK) : Site K' St' SK' :=
  { s with
    secrets := s.secrets.map (Prod.map id h)
    keys := s.keys.map (Prod.map id f)
    jobs := s.jobs.map (Option.map (Job.map g)) }
end Sylvanite.Pw.Raid
