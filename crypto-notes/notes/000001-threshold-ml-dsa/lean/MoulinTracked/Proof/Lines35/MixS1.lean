import MoulinTracked.Proof.Lines35.MixT1

namespace MoulinTracked.Proof.Lines35.Mix

set_option maxRecDepth 100000

lemma base1 : T1.Base := by decide +kernel
lemma s1_0 : T1.step 0 = true := by decide +kernel
lemma s1_1 : T1.step 1 = true := by decide +kernel
lemma s1_2 : T1.step 2 = true := by decide +kernel
lemma s1_3 : T1.step 3 = true := by decide +kernel
lemma s1_4 : T1.step 4 = true := by decide +kernel
lemma s1_5 : T1.step 5 = true := by decide +kernel
lemma s1_6 : T1.step 6 = true := by decide +kernel
lemma s1_7 : T1.step 7 = true := by decide +kernel
lemma s1_8 : T1.step 8 = true := by decide +kernel
lemma s1_9 : T1.step 9 = true := by decide +kernel
lemma s1_10 : T1.step 10 = true := by decide +kernel
lemma s1_11 : T1.step 11 = true := by decide +kernel
lemma s1_12 : T1.step 12 = true := by decide +kernel
lemma s1_13 : T1.step 13 = true := by decide +kernel

lemma step1 (L : ℕ) (hL : L ≤ 13) : T1.step L = true := by
  interval_cases L
  exacts [s1_0, s1_1, s1_2, s1_3, s1_4, s1_5, s1_6, s1_7, s1_8, s1_9, s1_10, s1_11, s1_12, s1_13]

end MoulinTracked.Proof.Lines35.Mix
