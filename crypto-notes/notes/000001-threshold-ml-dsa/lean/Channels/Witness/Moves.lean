import Channels.Witness.Toy
/-! The moves that read secrets are part of the game, and a key that is read after the end leaves a session clean. -/
noncomputable section
namespace Channels.Witness
open Common Consensus Classical Channels

/-- After an honest run the adversary reads the identity key, asks for two signatures, and reveals key and state. -/
def reader : Adversary := do
  let _ ← call Call.draw
  let _ ← call (Call.dial 0 [] [7])
  let _ ← call (Call.listen 0 [] [7] [])
  let _ ← call (Call.synAck 0 [] (frame listenerLabel [7, 7]) zero.1)
  let _ ← call (Call.ack 1 (frame dialerLabel [7, 7]) zero.1)
  let o ← call (Call.other 0 [1] [2])
  let u ← call (Call.use 0 [3])
  let k ← call (Call.corrupt 0)
  let r ← call (Call.revealKey 1)
  let s ← call (Call.revealState 0)
  pure (o = some (frame [1] [2]) ∧ u = some [3] ∧ k = some [7] ∧ r = some zero.1 ∧ s = some [])
/-- Each move answers, and both sessions stay clean, since the key was used and read after their ends. -/
theorem reads : chance ((fun r => r.1 ∧ Clean r.2 0 ∧ Clean r.2 1) <$> close toy 1 (run toy 2 1 none reader)) = 1 := by
  have a : ¬ listenerLabel <:+ [1] := fun h => absurd h.length_le (by decide)
  have b : ¬ dialerLabel <:+ [1] := fun h => absurd h.length_le (by decide)
  have x : ∃ x : ℕ, [[(7 : Fin 256)]][x]? = some [7] := ⟨0, rfl⟩
  rw [chance_map]
  simp [close, run, reader, answer, store, start, toy, real, State.add, State.put, name, Verifies, keyOf, bare, wrap, spoil,
    Session.signed, Session.body, PMF.pure_apply, tsum_ite_eq, Unsafe, Named, Partner, Clean, Consensus.ind, a, b, x]
  rw [tsum_eq_single (some (frame dialerLabel [7, 7])) fun b h => by simp [h]]; simp

end Channels.Witness
