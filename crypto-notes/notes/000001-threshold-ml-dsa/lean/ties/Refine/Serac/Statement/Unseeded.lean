import Refine.Serac.Statement.Attempts
import Refine.Serac.Statement.Party
/-! # Join in the sealed form

The seeds of the noise in section 10 of specs/serac.md. -/
noncomputable section
namespace Refine.Serac
open Rust serac
open serac.party (Party)
variable [X : serac.Ext]

/-- **In the sealed form Join reads no fresh bytes,** in the code on all states, and in the state that the specification gives. -/
def Unseeded : Prop :=
  (∀ (P : Party) fresh fresh' b, P.share.group.profile.sealed → Party.join P fresh b = Party.join P fresh' b) ∧
  ∀ (sh : key.Share) d fresh fresh' rid l blocks shares, sh.group.profile.sealed →
    Attempts.atJoin sh d fresh rid l blocks shares = Attempts.atJoin sh d fresh' rid l blocks shares

end Refine.Serac
