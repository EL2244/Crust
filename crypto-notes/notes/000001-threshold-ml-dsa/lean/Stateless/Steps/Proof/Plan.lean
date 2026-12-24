import Stateless.Steps.Statement.Game
/-! # Theorem 1 with real steps 1 to 5, from `Realizes`, `AsksFew` and the claims on sessions -/
namespace Stateless.Steps

theorem unique65_of (hr : Realizes) (ha : AsksFew) (hs : Sessions.Unique65) : Unique65 := by
  intro P H expandA J N c n L B hB hL
  have h1 := (hr P H expandA J c n B hB).1 N
  have h2 := hs H expandA J N (3 * n) L _ (ha P H J c n B hB).1 hL
  linarith

theorem uniqueAll65_of (hr : Realizes) (ha : AsksFew) (hs : Sessions.UniqueAll65) : UniqueAll65 := by
  intro P H expandA J c n L B hB hL
  have h1 := (hr P H expandA J c n B hB).2
  have h2 := hs H expandA J n (3 * n) L _ (ha P H J c n B hB).1 (ha P H J c n B hB).2 hL
  linarith
end Stateless.Steps
