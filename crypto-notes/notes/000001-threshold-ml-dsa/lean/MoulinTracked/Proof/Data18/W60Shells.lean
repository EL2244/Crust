import MoulinTracked.Proof.Data18.W60

namespace MoulinTracked.Proof.Profile18

set_option maxRecDepth 100000

lemma w60_term0 : w60.Term 0 := by decide +kernel
lemma w60_term1 : w60.Term 1 := by decide +kernel
lemma w60_term2 : w60.Term 2 := by decide +kernel
lemma w60_term3 : w60.Term 3 := by decide +kernel
lemma w60_term4 : w60.Term 4 := by decide +kernel
lemma w60_term5 : w60.Term 5 := by decide +kernel
lemma w60_term6 : w60.Term 6 := by decide +kernel
lemma w60_term7 : w60.Term 7 := by decide +kernel
lemma w60_term8 : w60.Term 8 := by decide +kernel
lemma w60_term9 : w60.Term 9 := by decide +kernel
lemma w60_term10 : w60.Term 10 := by decide +kernel
lemma w60_term11 : w60.Term 11 := by decide +kernel
lemma w60_term12 : w60.Term 12 := by decide +kernel

lemma w60_term (i : ℕ) (hi : i ≤ 12) : w60.Term i := by
  interval_cases i
  exacts [w60_term0, w60_term1, w60_term2, w60_term3, w60_term4, w60_term5, w60_term6, w60_term7, w60_term8, w60_term9, w60_term10, w60_term11, w60_term12]

end MoulinTracked.Proof.Profile18
