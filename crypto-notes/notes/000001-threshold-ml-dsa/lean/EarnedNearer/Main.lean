import EarnedNearer.Proof.Top
import EarnedNearer.Proof.Alone
/-! # The top theorems on the masked sum of clipped tests (Lemma A1 of proofs/rime-earned-nearer.md) -/
namespace EarnedNearer.Main
/-- Lemma A1, the bound. -/
theorem maskedSum : MaskedSum := EarnedNearer.maskedSum
/-- The weights of the bound have finite positive sums. -/
theorem masses : Masses := EarnedNearer.masses
/-- The cost of one holder's release. -/
theorem alone : Alone := EarnedNearer.alone
/-- Lemma A1, the costs. -/
theorem rises : Rises := EarnedNearer.rises
end EarnedNearer.Main
