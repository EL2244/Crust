import MoulinCores.Proof.Rate.Certificate
import MoulinCores.Proof.Rate.Plan

/-! # Most matrices have even cosets at a wide first part and a narrow second part -/
namespace MoulinCores.Rate

theorem fine_certified : certified' (55000 ^ 2) (250 ^ 2) (100 + 100) = true := by decide +kernel

theorem fineMatrices : FineMatrices := by
  have := mostly_of_certified' (s1 := 55000) (s2 := 250) (by norm_num) (by norm_num) fine_certified
  simpa [FineMatrices] using this

end MoulinCores.Rate
