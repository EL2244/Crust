import Refine.Nilas.Statement.Parts
import Refine.Nilas.Statement.Calls
import Refine.Nilas.Statement.Party
import Refine.Nilas.Statement.Verifier
/-!
# The crate nilas refines Nilas: the claim

`Claim` gathers the claims on the parts (no oracle), the parts that call the oracles, and each step of a party and of the
coordinator, for every answer of the oracles. The verifier's claims close it.
-/
namespace Refine.Nilas

/-- The whole claim of the tie. -/
def Claim : Prop :=
  Vectors ∧ Ledgers ∧ Draws ∧ Strings ∧ ForeignGroups ∧ (ForeignKeys ∧ Blames ∧ OtherGroups ∧ Reads) ∧
  ∀ O : Oracles, Commitments O ∧ Challenges O ∧ Groups O ∧ Derived O ∧
    ∀ (set : ℕ) (P : Nilas.Params) (L : Nilas.Committee Common.Bytes),
      Offers O set P L ∧ Opens O set P L ∧ Commits O set P L ∧ Finishes O set P L ∧ Vouches O set P L ∧
      Reveals O set P L ∧ Answers O set P L ∧ ForeignNonces O set P L ∧ Shows O set P L ∧
      CoordinatorOpens O set P L ∧ CoordinatorFinishes O set P L ∧
      CoordinatorCertifies O set P L ∧ CoordinatorReveals O set P L ∧ CoordinatorAnswers O set P L ∧
      CoordinatorCombines O set P L ∧ (CoordinatorQueries O set P L ∧ Arrivals O set P L ∧ Names O set P L ∧ Loads O set P L) ∧
      Checks O set L ∧ VerifiesSignature O ∧ Identities O set L

end Refine.Nilas
