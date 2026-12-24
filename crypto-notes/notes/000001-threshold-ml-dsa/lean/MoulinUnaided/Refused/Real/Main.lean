import MoulinUnaided.Refused.Real.Proof
/-! # The top theorems for the win that commands to reshare do not void -/
namespace MoulinUnaided.Refused.Real
theorem real_secure : JoinedReal.Refused.Secure := real_secureBorn
theorem whole_secure : JoinedWhole.Refused.Secure := whole_secureBorn
theorem larger : RealLarger := realLarger
end MoulinUnaided.Refused.Real
