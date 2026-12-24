import MoulinUnaided.Whole.Digest.Chain
import MoulinUnaided.Whole.Pairwise.Layer
/-! # Real nonces and digests when the bytes depend on long-term keys: the statement

The bytes of a committee hold the long-term keys of their owners, so the bytes that the hash function and the PRF read
depend on the public keys. This module treats the codes as a family `A`, with one code `A p` for each value `p` of a
parameter. Each call names the code that writes it. The module defines the solver for the PRF on bytes and the search for a
collision of the hash function. It also states one
claim for the family, on the PRF on chains.
The claim on the PRF bounds the advantage against the PRF on chains. The bound is the advantage against the PRF on
bytes, plus the chance of a collision of the hash function, plus the chance that the calls name two codes or reuse an
input of the derivation of pairwise keys. The search for a collision reads all calls under the code of the latest
call. No claim assumes that the codes share one hash function. -/
open _root_.Common Common.Hop Moulin.Engine
noncomputable section
namespace MoulinUnaided.Whole.DigestLayer.OnHosts
open Classical Finset MoulinUnaided.Whole.Pairwise
open _root_.Common (ofCoins Two)
open _root_.Common (Game Layer Nothing onBelow)
variable {G : Setup} {It Pad Share Long P σ I Q α ι κ : Type}
  [Fintype Pad] [Nonempty Pad] [Fintype Share] [Nonempty Share] [Fintype Long] [Nonempty Long]
  (A : P → Codes G It Pad Share Long)
/-- States that all codes of the family `A` use the same hash function. No claim in this module assumes it. -/
def Shared : Prop := ∀ p p', (A p).hash = (A p').hash

/-- The inputs of the PRF on chains: inputs for setup `G` over the chained codes built from `It`, `Pad`, `Share` and
`Long`. -/
abbrev In (G : Setup) (It Pad Share Long : Type) [Fintype Pad] [Nonempty Pad] [Fintype Share] [Nonempty Share] [Fintype Long]
  [Nonempty Long] := Input G (chained G It Pad Share Long)
variable (D : Caller fun y : ι × P × In G It Pad Share Long => y.2.2.Val)
/-- Writes the call `y` in bytes, using the code of the family `A` that the parameter `y.2.1` names. The result is a
program that reads bytes and returns the value of the call. -/
def ask (y : ι × P × In G It Pad Share Long) :
    Prog (ι × Label × Bytes) (Reads (Pad := Pad) (Share := Share) (Long := Long) ι) y.2.2.Val := (A y.2.1).ask (y.1, y.2.2)
/-- The solver `D` with each of its calls written in bytes through `ask A`. This solver faces the PRF on bytes. -/
def coded : Caller (Reads (Pad := Pad) (Share := Share) (Long := Long) ι) := fun i => (D i).via (ask A)
/-- Runs the solver `D` against a uniformly random function on bytes. It returns the list of the calls of `D`, with the
latest call first. -/
def asked : Closed (List (P × In G It Pad Share Long)) := aside (fun _ => unif _) (lower
  ((·.2) <$> (D ()).serve (fun y l => (·, y.2 :: l) <$> ask A y) []))
/-- The probability that, in the run of `asked A D`, the search over all inputs hashed for the calls of `D` finds a
collision of the hash function. The search uses the code that the last call names, for every call. -/
def coll : ℝ := odds ((fun l => decide (∃ y ∈ l.head?,
  (A y.1).Collides ((A y.1).found (l.flatMap fun z => ((A y.1).hashes z.2).2)))) <$> asked A D)
def reuse : ℝ := odds ((fun l => decide ((∃ y ∈ l, ∃ z ∈ l, y.1 ≠ z.1) ∨ ∃ y ∈ l, (A y.1).Reused (l.map (·.2)))) <$> asked A D)
def Coded : Prop := ∀ (G : Setup) (It Pad Share Long P ι : Type) [Fintype Pad] [Nonempty Pad] [Fintype Share] [Nonempty Share]
  [Fintype Long] [Nonempty Long] (A : P → Codes G It Pad Share Long) f (D : Caller fun y : ι × P × In G It Pad Share Long => y.2.2.Val),
  (∀ p, (A p).Ok) → prf (fun k (y : P × In G It Pad Share Long) => (A y.1).through f k y.2) D ≤
    prf f (coded A D) + coll A D + reuse A D

end MoulinUnaided.Whole.DigestLayer.OnHosts
