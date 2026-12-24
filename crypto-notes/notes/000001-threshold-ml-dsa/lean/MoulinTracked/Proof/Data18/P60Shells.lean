import MoulinTracked.Proof.Data18.P60

namespace MoulinTracked.Proof.Profile18

set_option maxRecDepth 100000

lemma p60_term0 : p60.Term 0 := by decide +kernel
lemma p60_term1 : p60.Term 1 := by decide +kernel
lemma p60_term2 : p60.Term 2 := by decide +kernel
lemma p60_term3 : p60.Term 3 := by decide +kernel
lemma p60_term4 : p60.Term 4 := by decide +kernel
lemma p60_term5 : p60.Term 5 := by decide +kernel
lemma p60_term6 : p60.Term 6 := by decide +kernel
lemma p60_term7 : p60.Term 7 := by decide +kernel
lemma p60_term8 : p60.Term 8 := by decide +kernel
lemma p60_term9 : p60.Term 9 := by decide +kernel
lemma p60_term10 : p60.Term 10 := by decide +kernel
lemma p60_term11 : p60.Term 11 := by decide +kernel
lemma p60_term12 : p60.Term 12 := by decide +kernel

lemma p60_term (i : ℕ) (hi : i ≤ 12) : p60.Term i := by
  interval_cases i
  exacts [p60_term0, p60_term1, p60_term2, p60_term3, p60_term4, p60_term5, p60_term6, p60_term7, p60_term8, p60_term9, p60_term10, p60_term11, p60_term12]

end MoulinTracked.Proof.Profile18
