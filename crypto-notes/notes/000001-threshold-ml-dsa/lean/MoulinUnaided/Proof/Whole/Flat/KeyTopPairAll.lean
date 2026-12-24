import MoulinUnaided.Proof.Whole.Flat.KeyBySimAll
import MoulinUnaided.Proof.Whole.Flat.KeyMissTop
import MoulinUnaided.Proof.Whole.Flat.KeyTopPairNum
import MoulinUnaided.Proof.Whole.Flat.KeyTopPairOne
open MoulinUnaided.Whole.Lines.KeyPairs MoulinUnaided.Whole.Real.KeyPairs
namespace MoulinUnaided.Whole.Lines
open MoulinUnaided.Whole.CrsLayer (RarePair rarePair)
theorem _root_.MoulinUnaided.Whole.Real.KeyPairs.claims_of (S : KeyPairs.Splits) (rare : RarePair) : Real.KeyPairs.Claims :=
  ⟨bound_of S rare, figure_of (bound_of S rare)⟩
theorem KeyPairs.keys : Keys := keys_of rarePair splits
theorem _root_.MoulinUnaided.Whole.Real.KeyPairs.claims : Real.KeyPairs.Claims := claims_of splits rarePair
end MoulinUnaided.Whole.Lines
