import MoulinTracked.Proof.Data18.W64

namespace MoulinTracked.Proof.Profile18

set_option maxRecDepth 100000

lemma w64_term0 : w64.Term 0 := by decide +kernel
lemma w64_term1 : w64.Term 1 := by decide +kernel
lemma w64_term2 : w64.Term 2 := by decide +kernel
lemma w64_term3 : w64.Term 3 := by decide +kernel
lemma w64_term4 : w64.Term 4 := by decide +kernel
lemma w64_term5 : w64.Term 5 := by decide +kernel
lemma w64_term6 : w64.Term 6 := by decide +kernel
lemma w64_term7 : w64.Term 7 := by decide +kernel
lemma w64_term8 : w64.Term 8 := by decide +kernel
lemma w64_term9 : w64.Term 9 := by decide +kernel
lemma w64_term10 : w64.Term 10 := by decide +kernel
lemma w64_term11 : w64.Term 11 := by decide +kernel
lemma w64_term12 : w64.Term 12 := by decide +kernel

lemma w64_term (i : ℕ) (hi : i ≤ 12) : w64.Term i := by
  interval_cases i
  exacts [w64_term0, w64_term1, w64_term2, w64_term3, w64_term4, w64_term5, w64_term6, w64_term7, w64_term8, w64_term9, w64_term10, w64_term11, w64_term12]

end MoulinTracked.Proof.Profile18
