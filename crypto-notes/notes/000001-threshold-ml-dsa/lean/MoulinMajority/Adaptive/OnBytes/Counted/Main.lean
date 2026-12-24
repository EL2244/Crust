import MoulinMajority.Adaptive.OnBytes.Counted.Proof.All
import MoulinMajority.Adaptive.OnBytes.Counted.Proof.Join
import MoulinMajority.Adaptive.OnBytes.Counted.Proof.KemTop
/-! # The theorems on bytes for corruption during the game, with counted reductions -/
namespace MoulinMajority.Adaptive.OnBytes
theorem counted : Counted.Numbers.Claims := Code.claims
theorem countedKem : Counted.Kem.Numbers.Claims := Code.Solver.claims
theorem countedJoined : Counted.Joined.Claims Counted.Numbers.c Counted.Kem.Numbers.c := Counted.joined counted.1 countedKem.1
end MoulinMajority.Adaptive.OnBytes
