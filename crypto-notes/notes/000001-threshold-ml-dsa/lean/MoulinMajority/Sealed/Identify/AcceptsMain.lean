import MoulinMajority.Sealed.Identify.Proof.AcceptTop
import MoulinMajority.Sealed.Identify.BatchMain
/-! # The theorems on the test of an attempt -/
namespace MoulinMajority.Sealed.Identify
theorem ends_accept : EndsAccept := Sure.endsAccept_of batch_true
theorem ends_accept_alone : EndsAcceptAlone := Sure.acceptAlone ends_accept
end MoulinMajority.Sealed.Identify
