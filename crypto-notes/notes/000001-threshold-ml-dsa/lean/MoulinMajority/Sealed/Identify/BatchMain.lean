import MoulinMajority.Sealed.Identify.Proof.BatchSeats
import MoulinMajority.Sealed.Identify.Proof.BatchShape
import MoulinMajority.Sealed.Identify.Proof.BatchForms
import MoulinMajority.Sealed.Identify.Proof.LabelTop
import MoulinMajority.Sealed.Identify.Proof.SeatPool
/-! # The theorems on the values of a batch -/
namespace MoulinMajority.Sealed.Identify
theorem batch_true : BatchTrue := batchTrue_of Shape.followsBelow
theorem batch_true_classical : BatchTrueClassical := batchClassical batch_true
theorem batch_true_quantum : BatchTrueQuantum := batchQuantum batch_true
theorem log_seated : LogSeated := Sure.logSeated
theorem log_pooled : LogPooled := Sure.logPooled
theorem ends_follow : EndsFollow := Sure.endsFollow_of batch_true log_seated
theorem ends_follow_alone : EndsFollowAlone := followAlone ends_follow
theorem batch_figures : BatchFigures := batchFigures
end MoulinMajority.Sealed.Identify
