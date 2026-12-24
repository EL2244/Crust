import Graupel.IA.Count.Statement
import Graupel.IA.Count.Proof.Pairs
import Graupel.IA.Count.Proof.Count
import Graupel.IA.Count.Proof.Lower
/-! # The top theorems on the count of verdicts -/
namespace Graupel.IA

theorem skew_pairs : SkewPairs :=
  fun _ _ b k A B hA hB hAB hc => skew_pairs_bound b k A B hA hB hAB hc

theorem count : Count := count_bound

theorem lower : Lower := lower_bound

end Graupel.IA
