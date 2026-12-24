import Sylvanite.Spec.Code.Pw.Works
import Sylvanite.Spec.Code.Pw.HardenPlay
import Sylvanite.Gen.Pw.Limit
/-!
`web`, the `harden.Web` built from a tenant, keys, Argon2id costs and a decoy, for the hardening story of
Spec/Passwords/Works told by code/pw.
-/
open Aeneas Aeneas.Std sylvanite_pw
namespace Sylvanite.Impl.Pw.HardenWorks
open Sylvanite.Pw Sylvanite.Pw.Login HardenPlay

def web {K : Type} (tenant : Bytes) (keys : List (Key K)) (c : Stretch) (decoy : Bytes) : harden.Web K :=
  ⟨buf tenant, vecOf (keys.map named), ⟨u32 c.kib, u32 c.passes, u32 c.lanes⟩, buf decoy⟩

end Sylvanite.Impl.Pw.HardenWorks
