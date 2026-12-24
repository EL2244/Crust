import Sylvanite.Spec.Passwords.YardSealed
import Sylvanite.Spec.Lemmas.Witness.PwYardLive
/-! `Veil.Whole` is decidable. -/
namespace Sylvanite.Witness.PwYardSealed
open Final Pw Pw.Yard Pw.Harden Impl.Pw
instance (v : Veil) : Decidable v.Whole := inferInstanceAs (Decidable (_ ∧ _))

end Sylvanite.Witness.PwYardSealed
