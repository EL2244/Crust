import Refine.Freshet.Statement.Prepare.Relay
/-! # What the steps of a party read of G

The oracles of the game give bytes and values apart, and its marks give the same values after any head. In the code both come from one stream of cSHAKE256: a head
of bytes, then values (RangeKeys.Hashes). So ideal bytes and values stand for the code only if no step reads a byte of a stream in both ways. The claim here shows
this for the nine steps and both votes. The proof of Same in Prepare.Raw uses it to play the game on bytes. -/
noncomputable section
namespace Refine.Freshet.Whole
open Common Spec Prepare Classical
open Refine.Nilas (label)

/-- The place at which the values of a stream begin, for n parties and k key lots, or none if it gives bytes alone. -/
def headAt (n k : ℕ) (l x : Bytes) : Option ℕ :=
  if l = label "freshet/dealer" then some (32 * (n + 1))
  else if l = label "freshet/draw" then some (if numberAt x 65 2 < k then 90160 else 200752)
  else if l ∈ ["freshet/commit", "freshet/stream", "freshet/column", "freshet/coins", "freshet/spares", "freshet/weights", "freshet/spot",
    "freshet/multipliers", "freshet/pad"].map label then some 0 else none
/-- The oracles with zero for each byte from that place on and for values after any other head. Commitments give their digest and pad by one call alone. -/
def narrow (n k : ℕ) (O : Oracles) : Oracles := { O with
  g := fun l x i => if ∀ h ∈ headAt n k l x, i < h then O.g l x i else 0
  values := fun l x h => if headAt n k l x = some h ∧ l ≠ label "freshet/commit" then O.values l x h else 0
  gq := fun l x => if l = label "freshet/commit" then O.gq l x else 0 }
/-- **No step reads a byte of a stream both as a byte and as part of a value.** A dealer has a name of 64 bytes and under 2^16 lots. -/
def ReadsApart : Prop := ∀ [Lock] (O : Oracles) (g : Group) (sh : Shape) me seed lasting (x : Local) c,
  (∀ y, x = .joined y → y.session.sid.length = 64 ∧ y.session.shape.keyLots = sh.keyLots ∧ y.session.shape.lots g ≤ 2 ^ 16) →
  step (narrow g.s.n sh.keyLots O) g sh me seed lasting x c = step O g sh me seed lasting x c

end Refine.Freshet.Whole
