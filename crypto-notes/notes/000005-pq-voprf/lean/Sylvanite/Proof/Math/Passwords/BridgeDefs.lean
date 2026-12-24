import Sylvanite.Spec.Math.Passwords.BridgeDefs
import Sylvanite.Spec.Passwords.World
import Sylvanite.Spec.Uc.Functionality
import Sylvanite.Proof.Math.Oracle.Basic
/-! The prefix order on tables: a table extends another when its lists of secret keys and of keys extend the other's. -/
open ENNReal
namespace Sylvanite.Pw
open Final Final.Model

variable {K St SK : Type}

namespace Tab
variable (T : Tab K St SK)
/-- Keys keep their numbers. -/
def Le (T' : Tab K St SK) : Prop := T.sks <+: T'.sks ∧ T.ks <+: T'.ks
end Tab

end Sylvanite.Pw
