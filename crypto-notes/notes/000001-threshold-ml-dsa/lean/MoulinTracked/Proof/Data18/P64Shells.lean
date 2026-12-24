import MoulinTracked.Proof.Data18.P64

namespace MoulinTracked.Proof.Profile18

set_option maxRecDepth 100000

lemma p64_term0 : p64.Term 0 := by decide +kernel
lemma p64_term1 : p64.Term 1 := by decide +kernel
lemma p64_term2 : p64.Term 2 := by decide +kernel
lemma p64_term3 : p64.Term 3 := by decide +kernel
lemma p64_term4 : p64.Term 4 := by decide +kernel
lemma p64_term5 : p64.Term 5 := by decide +kernel
lemma p64_term6 : p64.Term 6 := by decide +kernel
lemma p64_term7 : p64.Term 7 := by decide +kernel
lemma p64_term8 : p64.Term 8 := by decide +kernel
lemma p64_term9 : p64.Term 9 := by decide +kernel
lemma p64_term10 : p64.Term 10 := by decide +kernel
lemma p64_term11 : p64.Term 11 := by decide +kernel
lemma p64_term12 : p64.Term 12 := by decide +kernel

lemma p64_term (i : ℕ) (hi : i ≤ 12) : p64.Term i := by
  interval_cases i
  exacts [p64_term0, p64_term1, p64_term2, p64_term3, p64_term4, p64_term5, p64_term6, p64_term7, p64_term8, p64_term9, p64_term10, p64_term11, p64_term12]

end MoulinTracked.Proof.Profile18
