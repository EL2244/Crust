import Aggregate.Unregistered.Statement.Key.Sig
/-! # Completeness of the signature circuit

This module concerns the signature circuit of the form for unregistered keys (section 4 of specs/unregistered-keys.md, with
the slot circuit of section 2 of specs/aggregate-inner-proof.md). It defines the three conditions on the plane block
under which the circuit must have a solution. `SigComplete` states that inputs meeting these conditions extend to a
solution. -/

open Aggregate.Circuit Aggregate.Circuit.Compact

namespace Aggregate.Circuit.Unregistered

open Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Circ Aggregate.Circuit.Rounds.Circ.Slot

/-- The three conditions on the plane block of the words `z`. For the 6 polynomials and 256 coefficients, `xk` says that
k' is zero wherever the bit x is set, and `hint` says that at most `ω` = 55 hint bits are set. `sib` says that, for
some w that agrees with the plane block in the sense of `Agrees`, SampleInBall ends within 264 bytes of its stream on
the 48-byte SHAKE256 hash of mu (`muIn z`) followed by w1Encode(UseHint(h, w)). -/
structure SigInputs (z : ℕ → W) : Prop where
  xk : ∀ k n, k < 6 → n < 256 → xB z k n = true → kP z k n = 0
  hint : weight (hB z) ≤ ω
  sib : ∃ w c, Agrees z w ∧ Ring.sibCap Shake.shake256 264
    (Shake.shake256 (bytesToBits (muIn z ++ w1Encode fun k n => useHint (hB z k n) (w k n))) 48) = some c

/-- The words `z` equal `z₀` in every bit of the plane block, words 7,168 to 8,191, except the bits of the masks pos and
neg. These are planes 2 and 3 of block 62: the bits `s` with `s` mod 4 at least 2 in words 8,160 to 8,175. -/
def KeepsL (z₀ z : ℕ → W) : Prop :=
  ∀ j s, 7168 ≤ j → j < 8192 → ¬ (8160 ≤ j ∧ j < 8176 ∧ 2 ≤ s % 4) → (z j).getLsbD s = (z₀ j).getLsbD s

/-- The signature circuit is complete. If words `z₀` meet the three conditions of `SigInputs`, then some words `z` pass
`sigCirc.check` and agree with `z₀` on the plane block, apart from the masks pos and neg (`KeepsL`). -/
def SigComplete : Prop := ∀ z₀ : ℕ → W, SigInputs z₀ → ∃ z, sigCirc.check z ∧ KeepsL z₀ z

end Aggregate.Circuit.Unregistered
