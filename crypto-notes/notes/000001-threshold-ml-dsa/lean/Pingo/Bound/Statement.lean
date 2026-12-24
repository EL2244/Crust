import Pingo.Bound.Statement.Terms
import Pingo.Bound.Statement.Chain
import Pingo.Bound.Statement.Figures
import Pingo.Bound.Statement.Size
import Pingo.Bound.Statement.Turns

/-! # Pingo: the bound of the theorem

The theorem of proofs/pingo.md is for static corruption of at most `f` parties and the coordinator, signer sets of `T ≥ 2f + 1` parties, classical
random oracles and streams from the hash. The adversary wins with a signature that the stock verifier accepts on a pair of
context and message that no signer set approved with all its honest members. Strong unforgeability is not claimed.
Keys are certified, no state is copied or resumed, and time and memory access show nothing.

* **The terms** (`Statement/Terms`): each term of the theorem as printed, the terms of the lemma on keys, the last column of
  Table 2 and the computed figures of the rows.
* **The chain** (`Statement/Chain`): general theorems on adaptive runs (`Prices`, `Moment`, `Counts`, `Rounds`), and the hops
  of Table 3, as named premises on numbers or on abstract games, add up to the bound (`Nested`, `Forms`, `Chain`).
* **The figures** (`Statement/Figures`): the sums inside the games (`Sums`, `GameFour`, `OtherGames`, `Tails`, `KeyFigures`) and
  what is read off the bound (`MaskFigures`, `Ranges`, `Loss`, `OnRows`, `Parts`, `LossAtCap`, `SmallTerms`, `OnceTerms`, `NoAdvantage`).
* **The computed numbers** (`Statement/Size`): the size of `Z`, of the tail at 7.3 nats and of the far terms of the lack
  (`RowLack`, `RowTail`, `Finite`, `OwnLack`, `FarTerms`).
* **The turns** (`Statement/Turns`): the count of turns that hold a signer (`ActiveTurns`).

**No file here models the protocol, its adversary or a reduction, so nothing here bounds a forger's chance by itself.** -/
