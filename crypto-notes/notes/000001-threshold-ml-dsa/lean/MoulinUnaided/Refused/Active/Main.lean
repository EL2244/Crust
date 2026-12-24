import MoulinUnaided.Refused.Active.Proof
/-! # The top theorems for the win that commands to reshare do not void -/
namespace MoulinUnaided.Refused.Active
theorem active_secure : Active.Refused.Secure := active_secureBorn
theorem active_numbers : Active.Refused.Figure := active_numbersBorn
theorem in_use_numbers : InUse.Refused.Figure := in_use_numbersBorn
theorem written_numbers : Written.Refused.Figure := written_numbersBorn
theorem keys_first_secure : KeysFirst.Refused.Secure := keys_first_secureBorn
theorem keys_first_numbers : KeysFirst.Refused.Figure := keys_first_numbersBorn
theorem keys_first_solvers : KeysFirst.Refused.Counted := keys_first_solversBorn
theorem larger : ActiveLarger := activeLarger
end MoulinUnaided.Refused.Active
