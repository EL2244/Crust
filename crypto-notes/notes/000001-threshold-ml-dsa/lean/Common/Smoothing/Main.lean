import Common.Smoothing.Proof.FiguresA
import Common.Smoothing.Proof.FiguresB
import Common.Smoothing.Proof.FiguresC
import Common.Smoothing.Good.W9182x1193
import Common.Smoothing.Good.W9716x1050
import Common.Smoothing.Good.W7127x1391
import Common.Smoothing.Good.W6720x1442
import Common.Smoothing.Good.W4245x2963
import Common.Smoothing.Good.W123000x20800x230
import Common.Smoothing.Witness.Narrow
/-! # The image of a wide Gaussian pair is nearly uniform: the theorems -/
namespace Common.Smoothing

theorem implies : Implies := even_smooths
theorem figures : Figures := by
  simp only [Figures, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨⟨mostly_11000_950, mostly_7970_1240, mostly_5000_1830, mostly_4000_2210, mostly_2900_2900, mostly_2000_4000,
    mostly_1000_7000⟩, mostly_2900_2900'⟩
theorem used : Used := by
  simp only [Used, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact mostly_of_good (by norm_num) (by norm_num) rfl rfl good_9182_1193
  · exact mostly_of_good (by norm_num) (by norm_num) rfl rfl good_9716_1050
  · exact mostly_of_good (by norm_num) (by norm_num) rfl rfl good_7127_1391
  · exact mostly_of_good (by norm_num) (by norm_num) rfl rfl good_6720_1442
  · exact mostly_of_good (by norm_num) (by norm_num) rfl rfl good_4245_2963
  · exact mostly_of_good (by positivity) (by positivity) (Real.sq_sqrt (by norm_num)) (Real.sq_sqrt (by norm_num))
      good_123000_20800_230
theorem narrow : Narrow := narrow_fails
theorem zeroFails : ZeroFails := zero_fails

end Common.Smoothing
