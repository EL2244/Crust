import Refine.Rime.Main
import Refine.Rime.Statement.AdaptiveNumbers
import Rime.AdaptiveNumbers.Main
/-! # The adaptive bound with numbers holds for the crate rime -/
namespace Rime.Tie
/-- The adaptive bounds with numbers hold for the game on the translated calls, at twice the messages. -/
theorem adaptiveNumbers : Adaptive.WithNumbers := fun h => by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, carries, lifts, -⟩ := refines.1 h
  obtain ⟨a, -, b, -, -, n⟩ := AdaptiveNumbers.Main.unforgeable
  refine ⟨fun φ ρ hρ κ hC code hc weak w k fewest δ d U i cap up p A qH qM calls sends => ?_,
    fun φ ρ hρ κ hC code hc weak w k fewest U i cap p A qH qM calls sends => ?_⟩ <;> have l := (lifts φ κ).1 _ A <;>
    have c := (carries φ ρ hρ κ hC code hc weak w ρ.t k fewest A).1
  · exact ⟨c.trans (a ρ (served_rows hρ) _ (wire φ κ) k δ d fewest weak U i cap up p _ qH _ (l.1 qH calls) (l.2.1 qM sends)), fun pass x y z H =>
      c.trans (b ρ (served_rows hρ) _ (wire φ κ) k δ d fewest weak U i cap up p _ qH _ (l.1 qH calls) (l.2.1 qM sends) pass x y z H)⟩
  · exact c.trans (n ρ (served_rows hρ) _ (wire φ κ) k fewest weak U i cap p _ qH _ (l.1 qH calls) (l.2.1 qM sends))
end Rime.Tie
