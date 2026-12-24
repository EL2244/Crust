import SeedEngine.Setup.Proof.Unhash
import SeedEngine.Setup.Proof.Rare
import SeedEngine.Setup.Proof.Shift
import SeedEngine.Setup.Proof.Follow
import SeedEngine.Setup.Proof.Keys
import SeedEngine.Setup.Proof.Layer
import SeedEngine.Setup.Proof.Marks
import SeedEngine.Setup.Proof.FromKem
import SeedEngine.Setup.Proof.Stored
/-! The steps, joined. -/
namespace SeedEngine.Setup.Proof

theorem strong_all (G : Setting) (ok : G.Ok) (O : Type) [Fintype O] : Strong G O :=
  strong (unhash ok) (shift ok) (follow ok) (rareSalt ok) (rareMac ok)
theorem realizes : Realizes := realizes_of strong_all
theorem fromKem : FromKem := fromKem_of (fun _ _ _ => ahead) (fun _ W ok => marks ok W) (fun _ ok => hybrid ok)
  (fun G ok => strong_all G ok _) fun _ _ _ => through

end SeedEngine.Setup.Proof
