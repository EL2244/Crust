import Sylvanite.Spec.Passwords.Works
import Sylvanite.Proof.Math.Passwords.BridgeOk
namespace Sylvanite.Pw
variable {K St SK K' St' SK' : Type}

def Login.Both.map (F : Maps K St SK K' St' SK') (b : Both K SK) : Both K' SK' := ⟨b.kref, F.k b.pk, F.sk b.sk, b.stretch⟩

end Sylvanite.Pw
