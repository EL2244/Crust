import Moulin.Proof.Window.GateNumAExp

namespace Moulin.Proof.Window.NumA

lemma bThS64 : ((16054365938262286950808145320351504740761 : ℝ) / 10000000000000000000000000000000000000000) ≤ Real.exp (1 / 2834602974720 * 1341888974713) ∧ Real.exp (1 / 2834602974720 * 1341888974713) ≤ ((642174637530491478032325814054657209651 : ℝ) / 400000000000000000000000000000000000000) :=
  expBr (by norm_num) (by norm_num) 21 (by norm_num)
    (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num)
    (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num)

lemma bMS64 : ((8016642250770289404856216871758764230539 : ℝ) / 5000000000000000000000000000000000000000) ≤ Real.exp (1 / 2834602974720 * 10705314658420 / 8) ∧ Real.exp (1 / 2834602974720 * 10705314658420 / 8) ≤ ((16033284501540578809712433772773930362649 : ℝ) / 10000000000000000000000000000000000000000) :=
  expBr (by norm_num) (by norm_num) 21 (by norm_num)
    (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num)
    (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num)

lemma bSS64 : ((16005788690760601939301785902851491321809 : ℝ) / 10000000000000000000000000000000000000000) ≤ Real.exp (9 * (261314087214947 / 5000000000000000)) ∧ Real.exp (9 * (261314087214947 / 5000000000000000)) ≤ ((1600578869076060193930178592995349253333 : ℝ) / 1000000000000000000000000000000000000000) :=
  expBr (by norm_num) (by norm_num) 21 (by norm_num)
    (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num)
    (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num)

lemma bThS128 : ((8819020102147793978464210988101251918937 : ℝ) / 5000000000000000000000000000000000000000) ≤ Real.exp (1 / 2834602974720 * 1608560234020) ∧ Real.exp (1 / 2834602974720 * 1608560234020) ≤ ((17638040204295587956928422012122024530153 : ℝ) / 10000000000000000000000000000000000000000) :=
  expBr (by norm_num) (by norm_num) 22 (by norm_num)
    (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num)
    (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num)

lemma bMS128 : ((1568516744146685600071675481561820375783 : ℝ) / 1000000000000000000000000000000000000000) ≤ Real.exp (1 / 2834602974720 * 10207528307714 / 8) ∧ Real.exp (1 / 2834602974720 * 10207528307714 / 8) ≤ ((7842583720733428000358377413190996565797 : ℝ) / 5000000000000000000000000000000000000000) :=
  expBr (by norm_num) (by norm_num) 21 (by norm_num)
    (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num)
    (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num)

lemma bSS128 : ((17584671080422919128167166532249474507099 : ℝ) / 10000000000000000000000000000000000000000) ≤ Real.exp (9 * (313579149001807 / 5000000000000000)) ∧ Real.exp (9 * (313579149001807 / 5000000000000000)) ≤ ((1758467108042291912816716656417746408439 : ℝ) / 1000000000000000000000000000000000000000) :=
  expBr (by norm_num) (by norm_num) 22 (by norm_num)
    (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num)
    (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num)

end Moulin.Proof.Window.NumA
