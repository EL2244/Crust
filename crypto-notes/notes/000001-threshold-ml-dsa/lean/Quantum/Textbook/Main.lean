import Quantum.Textbook.Proof.Hiding
import Quantum.Textbook.Proof.Relay
import Quantum.Textbook.Proof.Reprogram
/-! # The textbook lemmas hold -/
namespace Quantum.Textbook
theorem main : Claim := ⟨randomFunction, classicalCase, oneWayToHiding, hidden, search_holds, collision_holds, smallRange,
  reprogramming, reprogrammingLists, independent, polynomials⟩
end Quantum.Textbook
