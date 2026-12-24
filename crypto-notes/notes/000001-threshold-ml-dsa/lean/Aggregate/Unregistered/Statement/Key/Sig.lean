import Aggregate.Circuit.Statement.SlotMeaning
import Aggregate.Unregistered.Statement.Key.SigDefs
/-! # What the signature circuit must mean

This module states the soundness of the signature circuit of section 4 of specs/unregistered-keys.md. An
assignment `z` gives the circuit's 2^13 words, numbered 256 lane + step, and the check is that of a slot in use. The
plane block keeps its place, so k', x, h and the masks pos and neg are read as in section 2 of specs/aggregate-inner-proof.md. The message hash mu is read from
block 63 of the plane block, in the place of tr. Only one direction is
stated: words that pass the check have the meaning `SigMeans`. -/

open Aggregate.Circuit Aggregate.Circuit.Compact

namespace Aggregate.Circuit.Unregistered

open Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Circ Aggregate.Circuit.Rounds.Circ.Slot

/-- The message hash mu as the circuit holds it: the bytes of the eight words 8,176 to 8,183 of `z`. These are words 0 to
7 of block 63 of the plane block, which starts at word 7,168. -/
def muIn (z : ℕ → W) : List Octet := wbytes z (fun i => 28 * 256 + 16 * 63 + i) 8

/-- The commitment hash c~ as the circuit computes it: the bytes of the six words of `z` at lanes 0 to 5, step 223. The
call of the permutation numbered 8 starts at step 128 + 24 * 3 = 200, so step 223 holds its state after the last
round. -/
def ctOut (z : ℕ → W) : List Octet := wbytes z (fun l => l * 256 + 223) 6

/-- The meaning of the words `z` of the signature circuit, after Algorithm 8 of FIPS 204: `xk` says that x is 1 only where
k' is 0, and `hint` says that at most `ω` = 55 hint bits are set. The field `ct` says that for each `w` that agrees
with the plane block (`Agrees z w`), `ctOut z` is the 48 bytes of SHAKE256 on `muIn z` followed by w1Encode(UseHint(h,
w)). The field `sib` says that SampleInBall on `ctOut z` ends within 264 bytes of its stream with some c, and that
`posBit` and `negBit` mark exactly the coefficients of c equal to 1 and to -1. -/
structure SigMeans (z : ℕ → W) : Prop where
  xk : ∀ k n, k < 6 → n < 256 → xB z k n = true → kP z k n = 0
  ct : ∀ w, Agrees z w →
    ctOut z = Shake.shake256 (bytesToBits (muIn z ++ w1Encode fun k n => useHint (hB z k n) (w k n))) 48
  sib : ∃ c, Ring.sibCap Shake.shake256 264 (ctOut z) = some c ∧
    ∀ n : Fin 256, posBit z n = decide (c n = 1) ∧ negBit z n = decide (c n = -1)
  hint : weight (hB z) ≤ ω

/-- The claim that the signature circuit is sound. Every assignment `z` of words that passes `sigCirc.check`, the check of
the circuit's calls of the permutation and of its rows, satisfies `SigMeans z`. It does not claim the converse. -/
def SigSound : Prop := ∀ z : ℕ → W, sigCirc.check z → SigMeans z

end Aggregate.Circuit.Unregistered
