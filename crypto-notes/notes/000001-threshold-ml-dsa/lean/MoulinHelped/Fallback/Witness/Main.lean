import MoulinHelped.Fallback.Witness.BesideHelper
import MoulinHelped.Fallback.Witness.Chance
import MoulinHelped.Fallback.Witness.Lie
import MoulinHelped.Fallback.Witness.SixAll
import MoulinHelped.Fallback.Witness.Spoils
/-! # The witnesses for the fallback to six rounds -/
namespace MoulinHelped.Fallback.Witness.Main
theorem runs_happen : WalksHappen := walksHappen
theorem limit_gives_six_rounds : LimitGivesSix := MoulinHelped.Witness.Beside.limitGivesSix
theorem signature_counted_in_four_rounds : SignsInFour := MoulinHelped.Witness.Beside.signsInFour
theorem honest_parties_sign_beside_helper : SignsAmongHonest := MoulinHelped.Witness.Beside.signsAmongHonest
theorem four_rounds_past_the_limit : FourPastTheLimit := MoulinHelped.Witness.Beside.fourPastTheLimit
theorem signature_counted_in_six_rounds : SignsInSix := MoulinHelped.Witness.Beside.signsInSix
theorem six_rounds_find_false_symbol : LieFound := MoulinHelped.Witness.Beside.lieFound
end MoulinHelped.Fallback.Witness.Main
