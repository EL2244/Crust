import MoulinMajority.Sealed.OnBytes.ChosenMoves.Witness.StartsProof
/-! # The theorems on starts on chosen keys -/
namespace MoulinMajority.Sealed.OnBytes.ChosenMoves.Making
theorem opens_making : OpensMake := fun G K pk o ρ y new i l p period seed hG hi ok tk => Starting.opens_make G K pk o ρ y new i l p period seed hG hi ok tk
theorem met_making : MetMake := Starting.met_making
theorem tests_keys : TestsKeys := Starting.tests_keys
theorem start_takes : StartTakes := Starting.start_takes
theorem copies : Copies := Starting.copies
theorem collision_floor : CollisionFloor := Starting.collide_floor
end MoulinMajority.Sealed.OnBytes.ChosenMoves.Making
