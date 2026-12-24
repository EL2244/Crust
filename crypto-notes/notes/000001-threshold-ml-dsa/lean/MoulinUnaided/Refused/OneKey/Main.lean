import MoulinUnaided.Refused.OneKey.Proof
/-! # The top theorems for the win that commands to reshare do not void -/
namespace MoulinUnaided.Refused.OneKey
theorem one_key_secure : OneKey.Refused.Secure := one_key_secureBorn
theorem one_key_numbers : OneKey.Refused.Figure := one_key_numbersBorn
theorem made_keys_secure : MadeKeys.Refused.Secure := made_keys_secureBorn
theorem made_keys_numbers : MadeKeys.Refused.Figure := made_keys_numbersBorn
theorem larger : OneKeyLarger := oneKeyLarger
end MoulinUnaided.Refused.OneKey
