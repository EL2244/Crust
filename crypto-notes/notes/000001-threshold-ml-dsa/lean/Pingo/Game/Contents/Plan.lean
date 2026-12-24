import Pingo.Statement.Contents
import Pingo.Game.Plan

/-! # Pingo: the first hop, for any chance of forgery -/
noncomputable section
namespace Pingo.Game.Contents
open Finset
open Common Common.Threshold Pingo.Contents

/-- `WireHop` for the chance `φ`. -/
def WireHopAt (φ : Chance) : Prop := ∀ (Γ : Family) (C : Finset (Party Γ)) (h : Handed Γ) (deal : PMF (Dealt Γ × Pair))
  (A : Adversary (scheme Γ) (Forgery (types Γ))) (N : Budget), Γ.SoundOn C h deal → N.Holds A →
  φ Γ C A ≤ N.n ^ 2 / 2 ^ 257 + 4 * N.calls ^ 2 / 2 ^ 512 + N.calls / 2 ^ 252 + wins C h (wired C h A)
end Pingo.Game.Contents
