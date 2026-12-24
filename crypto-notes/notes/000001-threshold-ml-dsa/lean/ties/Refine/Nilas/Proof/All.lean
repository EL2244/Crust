import Refine.Nilas.Statement
import Refine.Nilas.Proof.Offer
import Refine.Nilas.Proof.Foreign
import Refine.Nilas.Proof.Open
import Refine.Nilas.Proof.Answer
import Refine.Nilas.Proof.Coordinator
import Refine.Nilas.Proof.Arrivals
import Refine.Nilas.Proof.List
import Refine.Nilas.Proof.Certificate
import Refine.Nilas.Proof.Load
/-! # All claims on the calls of the crate -/
namespace Refine.Nilas
theorem claim : Claim :=
  ⟨vectors, ledgers, draws, strings, foreignGroups, ⟨foreignKeys, blames, otherGroups, reads⟩, fun O =>
    ⟨commitments vectors O, challenges O, groups O, derived O, fun set P L =>
      ⟨offers O set P L, opens O set P L, commits O set P L, finishes O set P L, vouches O set P L, reveals O set P L,
        answers O set P L, foreignNonces O set P L, shows O set P L, coordinatorOpens O set P L,
        coordinatorFinishes O set P L, coordinatorCertifies O set P L, coordinatorReveals O set P L,
        coordinatorAnswers O set P L, coordinatorCombines O set P L, ⟨coordinatorQueries O set P L, arrivals O set P L, names O set P L,
          loads O set P L⟩,
        checks O set L,
        verifiesSignature O, identities O set L⟩⟩⟩
end Refine.Nilas
