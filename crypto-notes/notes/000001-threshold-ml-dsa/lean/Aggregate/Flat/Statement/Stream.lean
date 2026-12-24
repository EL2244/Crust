import Aggregate.Statement.Streams
import Aggregate.Statement.Tail

/-!
# The stream of a key's pair for the flat digest

A stream has 5,474 words. Each two, low word first, give three draws of 41 bits, and the draws below `p` are kept. The
first 4,096 kept draws are the upper polynomial and the next 4,096 the lower one. A stream that keeps fewer is short.
Reductions write a pair over the kept draws. In the code a stream is 685 calls of SHA-512 under the label
`aggregate/flat-pair`, read as little-endian words. Here one read gives the whole stream.
-/

namespace Aggregate.Flat.Ring
open Digest.Family

/-- The prime of the digest. -/
abbrev p : ℕ := 2 ^ 41 - 1318911
/-- A stream: 5,474 words. -/
abbrev Stream : Type := Fin 5474 → Fin (2 ^ 64)

instance : NeZero p := ⟨by decide⟩

/-- The pair of words `k`, low word first, as one number of 128 bits. -/
def pairAt (x : Stream) (k : ℕ) (hk : k < 2737) : ℕ :=
  (x ⟨2 * k, by omega⟩ : ℕ) + 2 ^ 64 * (x ⟨2 * k + 1, by omega⟩ : ℕ)
/-- The 8,211 draws of a stream: draw `i` is bits `41 (i mod 3)` to `41 (i mod 3) + 40` of pair `⌊i/3⌋`. -/
def draws (x : Stream) : List ℕ := List.ofFn fun i : Fin 8211 =>
  pairAt x (i.val / 3) (by omega) / 2 ^ (41 * (i.val % 3)) % 2 ^ 41
/-- The draws below `p`, in order. -/
def kept (x : Stream) : List ℕ := (draws x).filter (· < p)

/-- Writes the values over the first draws below `p`. -/
def overW : List ℕ → List ℕ → List ℕ
  | d :: ds, v :: vs => if d < p then v :: overW ds vs else d :: overW ds (v :: vs)
  | ds, _ => ds
/-- The number that the draws `3k`, `3k + 1` and `3k + 2` make with the top five bits of pair `k`. -/
def vAt (x : Stream) (ds : List ℕ) (k : ℕ) (hk : k < 2737) : ℕ :=
  ds.getD (3 * k) 0 + 2 ^ 41 * ds.getD (3 * k + 1) 0 + 2 ^ 82 * ds.getD (3 * k + 2) 0 + 2 ^ 123 * (pairAt x k hk / 2 ^ 123)
/-- The words of a stream with the given draws, keeping the five top bits of each pair of words. -/
def ofDraws (x : Stream) (ds : List ℕ) : Stream := fun i =>
  .ofNat _ (if i.val % 2 = 0 then vAt x ds (i.val / 2) (by omega) % 2 ^ 64 else vAt x ds (i.val / 2) (by omega) / 2 ^ 64)

/-- The pair of values, upper element first. -/
def pair (v : Fin 8192 → ZMod p) : KeyMatrix flatRing := .of fun t _ => .of fun u =>
  v (.ofNat _ (t.elim (fun _ => 0) (fun _ => 4096) + u.val))
/-- The values of a pair, the upper element first. -/
def values (G : KeyMatrix flatRing) (i : Fin 8192) : ZMod p :=
  G (if i.val < 4096 then .inl 0 else .inr 0) 0 (.ofNat 4096 i.val)
/-- The pair of a stream, if it keeps 8,192 draws. -/
def read (x : Stream) : Option (KeyMatrix flatRing) :=
  if (kept x).length < 8192 then none else some (pair fun i => ((kept x).getD i 0 : ℕ))
/-- The stream with a pair written over its first kept draws. A short stream stays. -/
def write (x : Stream) (G : KeyMatrix flatRing) : Stream :=
  if (kept x).length < 8192 then x else ofDraws x (overW (draws x) (List.ofFn fun i => (values G i).val))

end Aggregate.Flat.Ring
