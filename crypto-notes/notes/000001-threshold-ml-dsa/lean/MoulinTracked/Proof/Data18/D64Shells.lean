import MoulinTracked.Proof.Data18.D64

namespace MoulinTracked.Proof.Profile18

set_option maxRecDepth 100000

lemma d64_term0 : d64.Term 0 := by decide +kernel
lemma d64_term1 : d64.Term 1 := by decide +kernel
lemma d64_term2 : d64.Term 2 := by decide +kernel
lemma d64_term3 : d64.Term 3 := by decide +kernel
lemma d64_term4 : d64.Term 4 := by decide +kernel
lemma d64_term5 : d64.Term 5 := by decide +kernel
lemma d64_term6 : d64.Term 6 := by decide +kernel
lemma d64_term7 : d64.Term 7 := by decide +kernel
lemma d64_term8 : d64.Term 8 := by decide +kernel
lemma d64_term9 : d64.Term 9 := by decide +kernel
lemma d64_term10 : d64.Term 10 := by decide +kernel
lemma d64_term11 : d64.Term 11 := by decide +kernel
lemma d64_term12 : d64.Term 12 := by decide +kernel

lemma d64_term (i : ℕ) (hi : i ≤ 12) : d64.Term i := by
  interval_cases i
  exacts [d64_term0, d64_term1, d64_term2, d64_term3, d64_term4, d64_term5, d64_term6, d64_term7, d64_term8, d64_term9, d64_term10, d64_term11, d64_term12]

end MoulinTracked.Proof.Profile18
