import MoulinMajority.Sealed.Identify.Witness.Knock
/-! # The control on timely parties -/
namespace MoulinMajority.Sealed.Identify.Witness
theorem other_inputs_knock : Knocks := Knock.knocks
theorem other_inputs_knock_in_run : KnocksInRun := Knock.knocksInRun
theorem same_naming : SameNaming := Knock.sameNaming
end MoulinMajority.Sealed.Identify.Witness
