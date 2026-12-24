import Sylvanite.Spec.Passwords.YardLive
import Sylvanite.Spec.Code.Pw.Defs
/-! Decidable instances for `calm`, `Notes.reads`, `Tally.Excuses`, and whether a reply is a success shorter than `2 ^ 23`
bytes. -/
namespace Sylvanite.Witness.PwYardLive
open Final Pw Pw.Yard Pw.Web Pw.Limit Impl.Pw
section
variable {K St SK : Type} (s : State K St SK)
instance (d) : Decidable (calm d) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))
instance (a) : Decidable (Notes.reads s a) := inferInstanceAs (Decidable (∀ y ∈ s.records a, _))
instance (reply : Option (Except Why Bytes)) : Decidable (∃ y, reply = some (.ok y) ∧ y.length < 2 ^ 23) :=
  decidable_of_iff ((reply.bind Except.toOption).any (·.length < 2 ^ 23)) (by
    rcases reply with _ | _ | _ <;> simp [Except.toOption])

end

instance (r b now i) : Decidable (Tally.Excuses r b now i) := Nat.decidableExistsLE _

end Sylvanite.Witness.PwYardLive
