import MoulinUnaided.Carries.Proof.Honest.Calm
import MoulinUnaided.Carries.Proof.Honest.Copy
import MoulinUnaided.Carries.Proof.Honest.Decl
import MoulinUnaided.Carries.Proof.Honest.Enter
import MoulinUnaided.Carries.Proof.Honest.Gate
import MoulinUnaided.Carries.Proof.Honest.Own
import MoulinUnaided.Carries.Proof.Honest.SmallReach
import MoulinUnaided.Proof.EngineWitness.Honest
namespace MoulinUnaided.Engine.Witness

theorem honest_runsC : CopiedC ∧ Room ∧ PassesC ∧ DeclinesC ∧ CompletesC ∧ EntersC ∧ PassableC :=
  have calm := calm_holdsC ownRC sums_hold
  ⟨copiedC, room, passesC ownRC sums_hold rangedOf, declinesC, completesC calm declinesC rangedOf liftsC, entersC,
    gatesC entersC calm reachesC liftsC rangedOf⟩
end MoulinUnaided.Engine.Witness
