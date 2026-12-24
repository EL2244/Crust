import MoulinMajority.Counted.Kept.CombinedNumbers
import MoulinMajority.Counted.Kept.Proof.Ratio
import MoulinMajority.Counted.Proof.Combined.Rows
open MoulinMajority.Counted.Forgery
set_option exponentiation.threshold 1100
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
namespace MoulinMajority.Counted.Kept.Combined.Numbers
open MoulinMajority.Counted.Kept.Numbers hiding c Rows Claims

theorem end_0_0 : End (c 0) 0 52 :=
  end_of (by decide +kernel : Row _ _ [7, 1] [6530, 1, 0, 0, 0, 1, 1, 19, 0, 0, 0, 0, 2879, 0, 1]) fun w hw h p => by
  simp only [Nat.reduceEqDiff, Nat.reduceLT, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul, true_implies, false_implies, forall_true_left, true_and, false_and, if_false,
    Nat.zero_mul, Nat.one_mul, Nat.lt_irrefl, Nat.not_lt_zero, IsEmpty.forall_iff] at *
  (try split_ifs) <;> omega
theorem end_1_0 : End (c 1) 0 85 :=
  end_of (by decide +kernel : Row _ _ [7, 1] [11180, 0, 1, 0, 0, 1, 1, 18, 129, 1731, 2, 1, 3842, 960, 1]) fun w hw h p => by
  simp only [Nat.reduceEqDiff, Nat.reduceLT, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul, true_implies, false_implies, forall_true_left, true_and, false_and, if_false,
    Nat.zero_mul, Nat.one_mul, Nat.lt_irrefl, Nat.not_lt_zero, IsEmpty.forall_iff] at *
  (try split_ifs) <;> omega
theorem end_2_0 : End (c 2) 0 85 :=
  end_of (by decide +kernel : Row _ _ [11, 2] [11180, 0, 1, 0, 0, 1, 1, 18, 129, 1731, 2, 1, 3842, 960, 1]) fun w hw h p => by
  simp only [Nat.reduceEqDiff, Nat.reduceLT, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul, true_implies, false_implies, forall_true_left, true_and, false_and, if_false,
    Nat.zero_mul, Nat.one_mul, Nat.lt_irrefl, Nat.not_lt_zero, IsEmpty.forall_iff] at *
  (try split_ifs) <;> omega
theorem end_0_1 : End (c 0) 1 54 :=
  end_of (by decide +kernel : Row _ _ [0, 0] [26980, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 25920, 0, 2]) fun w hw h p => by
  simp only [Nat.reduceEqDiff, Nat.reduceLT, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul, true_implies, false_implies, forall_true_left, true_and, false_and, if_false,
    Nat.zero_mul, Nat.one_mul, Nat.lt_irrefl, Nat.not_lt_zero, IsEmpty.forall_iff] at *
  (try split_ifs) <;> omega
theorem end_1_1 : End (c 1) 1 71 :=
  end_of (by decide +kernel : Row _ _ [0, 0] [154650, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 66240, 0, 2]) fun w hw h p => by
  simp only [Nat.reduceEqDiff, Nat.reduceLT, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul, true_implies, false_implies, forall_true_left, true_and, false_and, if_false,
    Nat.zero_mul, Nat.one_mul, Nat.lt_irrefl, Nat.not_lt_zero, IsEmpty.forall_iff] at *
  (try split_ifs) <;> omega
theorem end_2_1 : End (c 2) 1 71 :=
  end_of (by decide +kernel : Row _ _ [0, 0] [154650, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 66240, 0, 2]) fun w hw h p => by
  simp only [Nat.reduceEqDiff, Nat.reduceLT, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul, true_implies, false_implies, forall_true_left, true_and, false_and, if_false,
    Nat.zero_mul, Nat.one_mul, Nat.lt_irrefl, Nat.not_lt_zero, IsEmpty.forall_iff] at *
  (try split_ifs) <;> omega
theorem end_0_2 : End (c 0) 2 51 :=
  end_of (by decide +kernel : Row _ _ [7, 1] [4810, 1, 0, 0, 0, 1, 1, 22, 0, 0, 0, 0, 0, 0, 0]) fun w hw h p => by
  simp only [Nat.reduceEqDiff, Nat.reduceLT, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul, true_implies, false_implies, forall_true_left, true_and, false_and, if_false,
    Nat.zero_mul, Nat.one_mul, Nat.lt_irrefl, Nat.not_lt_zero, IsEmpty.forall_iff] at *
  (try split_ifs) <;> omega
theorem end_1_2 : End (c 1) 2 51 :=
  end_of (by decide +kernel : Row _ _ [7, 1] [4810, 1, 0, 0, 0, 1, 1, 22, 0, 0, 0, 0, 0, 0, 0]) fun w hw h p => by
  simp only [Nat.reduceEqDiff, Nat.reduceLT, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul, true_implies, false_implies, forall_true_left, true_and, false_and, if_false,
    Nat.zero_mul, Nat.one_mul, Nat.lt_irrefl, Nat.not_lt_zero, IsEmpty.forall_iff] at *
  (try split_ifs) <;> omega
theorem end_2_2 : End (c 2) 2 51 :=
  end_of (by decide +kernel : Row _ _ [7, 1] [4810, 1, 0, 0, 0, 1, 1, 22, 0, 0, 0, 0, 0, 0, 0]) fun w hw h p => by
  simp only [Nat.reduceEqDiff, Nat.reduceLT, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul, true_implies, false_implies, forall_true_left, true_and, false_and, if_false,
    Nat.zero_mul, Nat.one_mul, Nat.lt_irrefl, Nat.not_lt_zero, IsEmpty.forall_iff] at *
  (try split_ifs) <;> omega
theorem end_0_3 : End (c 0) 3 72 :=
  end_of (by decide +kernel : Row _ _ [13, 1] [12450, 0, 1, 0, 0, 1, 1, 42, 0, 0, 0, 0, 3927, 0, 1]) fun w hw h p => by
  simp only [Nat.reduceEqDiff, Nat.reduceLT, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul, true_implies, false_implies, forall_true_left, true_and, false_and, if_false,
    Nat.zero_mul, Nat.one_mul, Nat.lt_irrefl, Nat.not_lt_zero, IsEmpty.forall_iff] at *
  (try split_ifs) <;> omega
theorem end_1_3 : End (c 1) 3 142 :=
  end_of (by decide +kernel : Row _ _ [1717, 2] [19290, 0, 7, 525, 3, 1, 1, 899, 1274, 1731, 2, 2, 4882, 1088, 1]) fun w hw h p => by
  simp only [Nat.reduceEqDiff, Nat.reduceLT, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul, true_implies, false_implies, forall_true_left, true_and, false_and, if_false,
    Nat.zero_mul, Nat.one_mul, Nat.lt_irrefl, Nat.not_lt_zero, IsEmpty.forall_iff] at *
  (try split_ifs) <;> omega
theorem end_2_3 : End (c 2) 3 142 :=
  end_of (by decide +kernel : Row _ _ [1717, 2] [19290, 0, 7, 525, 3, 1, 1, 899, 1274, 1731, 2, 2, 4882, 1088, 1]) fun w hw h p => by
  simp only [Nat.reduceEqDiff, Nat.reduceLT, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul, true_implies, false_implies, forall_true_left, true_and, false_and, if_false,
    Nat.zero_mul, Nat.one_mul, Nat.lt_irrefl, Nat.not_lt_zero, IsEmpty.forall_iff] at *
  (try split_ifs) <;> omega
theorem end_0_4 : End (c 0) 4 92 :=
  end_of (by decide +kernel : Row _ _ [7, 1] [6590, 1, 0, 0, 0, 1, 1, 43, 0, 0, 0, 0, 3927, 0, 1]) fun w hw h p => by
  simp only [Nat.reduceEqDiff, Nat.reduceLT, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul, true_implies, false_implies, forall_true_left, true_and, false_and, if_false,
    Nat.zero_mul, Nat.one_mul, Nat.lt_irrefl, Nat.not_lt_zero, IsEmpty.forall_iff] at *
  (try split_ifs) <;> omega
theorem end_1_4 : End (c 1) 4 92 :=
  end_of (by decide +kernel : Row _ _ [7, 1] [6590, 1, 0, 0, 0, 1, 1, 43, 0, 0, 0, 0, 3927, 0, 1]) fun w hw h p => by
  simp only [Nat.reduceEqDiff, Nat.reduceLT, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul, true_implies, false_implies, forall_true_left, true_and, false_and, if_false,
    Nat.zero_mul, Nat.one_mul, Nat.lt_irrefl, Nat.not_lt_zero, IsEmpty.forall_iff] at *
  (try split_ifs) <;> omega
theorem end_2_4 : End (c 2) 4 92 :=
  end_of (by decide +kernel : Row _ _ [7, 1] [6590, 1, 0, 0, 0, 1, 1, 43, 0, 0, 0, 0, 3927, 0, 1]) fun w hw h p => by
  simp only [Nat.reduceEqDiff, Nat.reduceLT, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul, true_implies, false_implies, forall_true_left, true_and, false_and, if_false,
    Nat.zero_mul, Nat.one_mul, Nat.lt_irrefl, Nat.not_lt_zero, IsEmpty.forall_iff] at *
  (try split_ifs) <;> omega
theorem whole_0_0 : Whole (c 0) 0 51 :=
  whole_of (by decide +kernel : Ans.Row _ _ [8341, 3, 3, 3391, 2, 0, 0, 0, 0, 1, 1, 17, 2879, 0, 1, 0]) fun u v w ℓ e hu hv hw p => by
  simp only [Nat.reduceEqDiff, Nat.reduceLT, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul, true_implies, false_implies, forall_true_left, true_and, false_and, if_false,
    Nat.zero_mul, Nat.one_mul, Nat.lt_irrefl, Nat.not_lt_zero, IsEmpty.forall_iff] at *
  (try split_ifs) <;> omega
theorem whole_1_0 : Whole (c 1) 0 53 :=
  whole_of (by decide +kernel : Ans.Row _ _ [10435, 8, 3, 3428, 3, 7753, 0, 0, 2, 1, 1, 16, 2879, 960, 1, 6657]) fun u v w ℓ e hu hv hw p => by
  simp only [Nat.reduceEqDiff, Nat.reduceLT, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul, true_implies, false_implies, forall_true_left, true_and, false_and, if_false,
    Nat.zero_mul, Nat.one_mul, Nat.lt_irrefl, Nat.not_lt_zero, IsEmpty.forall_iff] at *
  (try split_ifs) <;> omega
theorem whole_2_0 : Whole (c 2) 0 50 :=
  whole_of (by decide +kernel : Ans.Row _ _ [10435, 7, 2, 1224, 3, 7753, 0, 0, 2, 1, 1, 0, 2100, 960, 1, 6657]) fun u v w ℓ e hu hv hw p => by
  simp only [Nat.reduceEqDiff, Nat.reduceLT, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul, true_implies, false_implies, forall_true_left, true_and, false_and, if_false,
    Nat.zero_mul, Nat.one_mul, Nat.lt_irrefl, Nat.not_lt_zero, IsEmpty.forall_iff] at *
  (try split_ifs) <;> omega
theorem whole_0_1 : Whole (c 0) 1 57 :=
  whole_of (by decide +kernel : Ans.Row _ _ [192864, 0, 300, 49086, 2, 0, 0, 0, 0, 2, 1, 0, 25920, 0, 2, 0]) fun u v w ℓ e hu hv hw p => by
  simp only [Nat.reduceEqDiff, Nat.reduceLT, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul, true_implies, false_implies, forall_true_left, true_and, false_and, if_false,
    Nat.zero_mul, Nat.one_mul, Nat.lt_irrefl, Nat.not_lt_zero, IsEmpty.forall_iff] at *
  (try split_ifs) <;> omega
theorem whole_1_1 : Whole (c 1) 1 69 :=
  whole_of (by decide +kernel : Ans.Row _ _ [193395, 0, 300, 135382, 3, 0, 0, 0, 0, 2, 1, 0, 27264, 0, 2, 0]) fun u v w ℓ e hu hv hw p => by
  simp only [Nat.reduceEqDiff, Nat.reduceLT, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul, true_implies, false_implies, forall_true_left, true_and, false_and, if_false,
    Nat.zero_mul, Nat.one_mul, Nat.lt_irrefl, Nat.not_lt_zero, IsEmpty.forall_iff] at *
  (try split_ifs) <;> omega
theorem whole_2_1 : Whole (c 2) 1 69 :=
  whole_of (by decide +kernel : Ans.Row _ _ [193395, 0, 300, 135382, 3, 0, 0, 0, 0, 2, 1, 0, 27264, 0, 2, 0]) fun u v w ℓ e hu hv hw p => by
  simp only [Nat.reduceEqDiff, Nat.reduceLT, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul, true_implies, false_implies, forall_true_left, true_and, false_and, if_false,
    Nat.zero_mul, Nat.one_mul, Nat.lt_irrefl, Nat.not_lt_zero, IsEmpty.forall_iff] at *
  (try split_ifs) <;> omega
theorem whole_0_2 : Whole (c 0) 2 51 :=
  whole_of (by decide +kernel : Ans.Row _ _ [2212, 3, 2, 1671, 2, 0, 0, 0, 0, 1, 1, 20, 0, 0, 0, 0]) fun u v w ℓ e hu hv hw p => by
  simp only [Nat.reduceEqDiff, Nat.reduceLT, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul, true_implies, false_implies, forall_true_left, true_and, false_and, if_false,
    Nat.zero_mul, Nat.one_mul, Nat.lt_irrefl, Nat.not_lt_zero, IsEmpty.forall_iff] at *
  (try split_ifs) <;> omega
theorem whole_1_2 : Whole (c 1) 2 51 :=
  whole_of (by decide +kernel : Ans.Row _ _ [2212, 3, 2, 1671, 2, 0, 0, 0, 0, 1, 1, 20, 0, 0, 0, 0]) fun u v w ℓ e hu hv hw p => by
  simp only [Nat.reduceEqDiff, Nat.reduceLT, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul, true_implies, false_implies, forall_true_left, true_and, false_and, if_false,
    Nat.zero_mul, Nat.one_mul, Nat.lt_irrefl, Nat.not_lt_zero, IsEmpty.forall_iff] at *
  (try split_ifs) <;> omega
theorem whole_2_2 : Whole (c 2) 2 51 :=
  whole_of (by decide +kernel : Ans.Row _ _ [2212, 3, 2, 1671, 2, 0, 0, 0, 0, 1, 1, 20, 0, 0, 0, 0]) fun u v w ℓ e hu hv hw p => by
  simp only [Nat.reduceEqDiff, Nat.reduceLT, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul, true_implies, false_implies, forall_true_left, true_and, false_and, if_false,
    Nat.zero_mul, Nat.one_mul, Nat.lt_irrefl, Nat.not_lt_zero, IsEmpty.forall_iff] at *
  (try split_ifs) <;> omega
theorem whole_0_3 : Whole (c 0) 3 73 :=
  whole_of (by decide +kernel : Ans.Row _ _ [1342185220, 10, 246727, 6792, 4, 0, 0, 0, 0, 1, 1, 41, 3264, 0, 1, 0]) fun u v w ℓ e hu hv hw p => by
  simp only [Nat.reduceEqDiff, Nat.reduceLT, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul, true_implies, false_implies, forall_true_left, true_and, false_and, if_false,
    Nat.zero_mul, Nat.one_mul, Nat.lt_irrefl, Nat.not_lt_zero, IsEmpty.forall_iff] at *
  (try split_ifs) <;> omega
theorem whole_1_3 : Whole (c 1) 3 142 :=
  whole_of (by decide +kernel : Ans.Row _ _ [2952900020, 17, 246727, 6002, 10, 1127, 1, 25504, 6, 1, 1, 344, 4352, 1088, 1, 0]) fun u v w ℓ e hu hv hw p => by
  simp only [Nat.reduceEqDiff, Nat.reduceLT, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul, true_implies, false_implies, forall_true_left, true_and, false_and, if_false,
    Nat.zero_mul, Nat.one_mul, Nat.lt_irrefl, Nat.not_lt_zero, IsEmpty.forall_iff] at *
  (try split_ifs) <;> omega
theorem whole_2_3 : Whole (c 2) 3 142 :=
  whole_of (by decide +kernel : Ans.Row _ _ [2952900020, 17, 246727, 6002, 10, 1127, 1, 25504, 6, 1, 1, 344, 4352, 1088, 1, 0]) fun u v w ℓ e hu hv hw p => by
  simp only [Nat.reduceEqDiff, Nat.reduceLT, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul, true_implies, false_implies, forall_true_left, true_and, false_and, if_false,
    Nat.zero_mul, Nat.one_mul, Nat.lt_irrefl, Nat.not_lt_zero, IsEmpty.forall_iff] at *
  (try split_ifs) <;> omega
theorem whole_0_4 : Whole (c 0) 4 92 :=
  whole_of (by decide +kernel : Ans.Row _ _ [1342177560, 5, 246727, 3503, 3, 0, 0, 0, 0, 1, 1, 43, 3264, 0, 1, 0]) fun u v w ℓ e hu hv hw p => by
  simp only [Nat.reduceEqDiff, Nat.reduceLT, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul, true_implies, false_implies, forall_true_left, true_and, false_and, if_false,
    Nat.zero_mul, Nat.one_mul, Nat.lt_irrefl, Nat.not_lt_zero, IsEmpty.forall_iff] at *
  (try split_ifs) <;> omega
theorem whole_1_4 : Whole (c 1) 4 92 :=
  whole_of (by decide +kernel : Ans.Row _ _ [1342177560, 5, 246727, 3503, 3, 0, 0, 0, 0, 1, 1, 43, 3264, 0, 1, 0]) fun u v w ℓ e hu hv hw p => by
  simp only [Nat.reduceEqDiff, Nat.reduceLT, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul, true_implies, false_implies, forall_true_left, true_and, false_and, if_false,
    Nat.zero_mul, Nat.one_mul, Nat.lt_irrefl, Nat.not_lt_zero, IsEmpty.forall_iff] at *
  (try split_ifs) <;> omega
theorem whole_2_4 : Whole (c 2) 4 92 :=
  whole_of (by decide +kernel : Ans.Row _ _ [1342177560, 5, 246727, 3503, 3, 0, 0, 0, 0, 1, 1, 43, 3264, 0, 1, 0]) fun u v w ℓ e hu hv hw p => by
  simp only [Nat.reduceEqDiff, Nat.reduceLT, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul, true_implies, false_implies, forall_true_left, true_and, false_and, if_false,
    Nat.zero_mul, Nat.one_mul, Nat.lt_irrefl, Nat.not_lt_zero, IsEmpty.forall_iff] at *
  (try split_ifs) <;> omega
theorem ratios : Ratios c :=
  ⟨by unfold Numbers.Table; decide +kernel, fun r h => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    exacts [⟨end_0_0, end_1_0, end_2_0⟩, ⟨end_0_1, end_1_1, end_2_1⟩, ⟨end_0_2, end_1_2, end_2_2⟩, ⟨end_0_3, end_1_3, end_2_3⟩, ⟨end_0_4, end_1_4, end_2_4⟩],
  fun r h => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    exacts [⟨whole_0_0, whole_1_0, whole_2_0⟩, ⟨whole_0_1, whole_1_1, whole_2_1⟩, ⟨whole_0_2, whole_1_2, whole_2_2⟩, ⟨whole_0_3, whole_1_3, whole_2_3⟩, ⟨whole_0_4, whole_1_4, whole_2_4⟩],
  by decide +kernel⟩
theorem rows : Rows :=
  ⟨Counted.Combined.Numbers.rows, fun x m hm h r hr g hg i hi => upkeep_lt h hg (by clear h hg; revert i; revert r; revert m; decide +kernel), ratios⟩
end MoulinMajority.Counted.Kept.Combined.Numbers
