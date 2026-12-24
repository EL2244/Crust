import Aggregate.Inner.Statement.Unpack
import Digest.Family.Statement.Formats
open Aggregate.Iop.Decode

/-!
# The ring digest in the words of an inner proof

Sixteen spare slots show the digest. This file reads the digest from their words, and the digits from a signer's slot.
-/

noncomputable section
namespace Aggregate.Ring
open Digest.Family Aggregate.Iop

variable {limit : ℕ}
/-- The digest that the blocks of the spare slots show. Coefficient `16 u + k` comes from spare slot `k`. The top plane
of the first value counts 2^14 * 2,046 here, and the rest of its weight, 7,616, lies in the allowed remainder. -/
def value (clear : ℕ → ℕ → BitVec 64) : Value (ring limit) := .of fun t _ => .of fun v =>
  let L := clear (v.val % 16); let u := v.val / 16
  (t.elim (fun _ => 2 ^ 14 * Y1 L u + RX * Z L 2 u) (fun _ => RX * Z L 4 u) : ℤ)
/-- The same with each shown plane at its whole weight, so that the remainder of the upper value is at most 17,974. -/
def read (clear : ℕ → ℕ → BitVec 64) : Value (ring limit) := .of fun t _ => .of fun v =>
  let L := clear (v.val % 16); let u := v.val / 16
  (t.elim (fun _ => 2 ^ 14 * bits L 28 11 u + 64 * 523895 * plane L 39 u + RX * Z L 2 u)
    (fun _ => RX * Z L 4 u) : ℤ)
/-- The digits in a signer's block. -/
def digits (L : ℕ → BitVec 64) : _root_.Digest.Family.Digits (ring limit) := .of fun _ _ => .of fun v => ofParts (digit L) v
/-- The coefficients of the upper and of the lower element of a pair. -/
def upper (G : KeyMatrix (ring limit)) (x : ℕ) : ℤ := (G (.inl 0) 0 (.ofNat _ x)).val
@[inherit_doc upper] def lower (G : KeyMatrix (ring limit)) (x : ℕ) : ℤ := (G (.inr 0) 0 (.ofNat _ x)).val

end Aggregate.Ring
