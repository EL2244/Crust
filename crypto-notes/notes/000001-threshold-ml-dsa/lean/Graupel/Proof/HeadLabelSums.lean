import Graupel.Proof.HeadLabelTerms
namespace Graupel.Proof.Head.Label
theorem damped_sum : check dampedTerm 1770 (1 / 2 ^ 35) = true := by decide +kernel
theorem sharp_sum : check sharpTerm 1770 (3 / 2 ^ 35) = true := by decide +kernel
theorem rest_sum : check restTerm 1770 (2 * (1 - 1 / 2 ^ 35) * (45 / 10 ^ 14) ^ 2) = true := by decide +kernel
end Graupel.Proof.Head.Label
