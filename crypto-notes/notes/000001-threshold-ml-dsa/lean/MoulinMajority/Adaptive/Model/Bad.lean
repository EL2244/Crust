/-! # A set of parties that count as corrupt

The definitions of the static game read the corrupt set through this class. So one setup, with its tasks, messages and states, serves
all corrupt sets, and a game can change the set while it runs. -/
namespace MoulinMajority.Adaptive
/-- The numbers of the parties that count as corrupt. -/
class Bad where mem : Nat → Prop
end MoulinMajority.Adaptive
