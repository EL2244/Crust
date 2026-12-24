import MoulinTracked.Proof.Data35.D60

namespace MoulinTracked.Proof.Profile35

set_option maxRecDepth 100000

lemma d60_term0 : d60.Term 0 := by decide +kernel
lemma d60_term1 : d60.Term 1 := by decide +kernel
lemma d60_term2 : d60.Term 2 := by decide +kernel
lemma d60_term3 : d60.Term 3 := by decide +kernel
lemma d60_term4 : d60.Term 4 := by decide +kernel
lemma d60_term5 : d60.Term 5 := by decide +kernel
lemma d60_term6 : d60.Term 6 := by decide +kernel
lemma d60_term7 : d60.Term 7 := by decide +kernel
lemma d60_term8 : d60.Term 8 := by decide +kernel
lemma d60_term9 : d60.Term 9 := by decide +kernel
lemma d60_term10 : d60.Term 10 := by decide +kernel
lemma d60_term11 : d60.Term 11 := by decide +kernel
lemma d60_term12 : d60.Term 12 := by decide +kernel

lemma d60_term (i : ℕ) (hi : i ≤ 12) : d60.Term i := by
  interval_cases i
  exacts [d60_term0, d60_term1, d60_term2, d60_term3, d60_term4, d60_term5, d60_term6, d60_term7, d60_term8, d60_term9, d60_term10, d60_term11, d60_term12]

end MoulinTracked.Proof.Profile35
