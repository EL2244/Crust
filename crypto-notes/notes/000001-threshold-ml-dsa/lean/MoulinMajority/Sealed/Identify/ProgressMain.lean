import MoulinMajority.Sealed.Identify.Proof.CarriesTop
import MoulinMajority.Sealed.Identify.Proof.MissAll
import MoulinMajority.Sealed.Identify.Proof.SaltTop
import MoulinMajority.Sealed.Identify.Proof.LabelTop
import MoulinMajority.Sealed.Identify.Proof.BatchForms
import MoulinMajority.Sealed.Identify.Proof.ProgressFigures
/-! # The theorems on misses -/
namespace MoulinMajority.Sealed.Identify
theorem few_misses : Progress := progress_of missBelow Salt.fromTable Salt.saltedCalls Salt.straysRare Sure.labels
theorem few_misses_proved : ProgressProved := progressProved few_misses
theorem few_misses_alone : ProgressAlone := progressAlone few_misses
theorem miss_figures : ProgressFigures := progressFigures
end MoulinMajority.Sealed.Identify
