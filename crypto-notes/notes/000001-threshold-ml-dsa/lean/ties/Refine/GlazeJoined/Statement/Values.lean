import Refine.Glaze.Statement.Values
import Refine.GlazeProof.Statement.Verifier
/-! # Glaze in its joined form: encodings, the toss and the trees (sections 1, 3, 6 and 7 of specs/glaze-joined.md)

H is a family of streams, one for each label and input. The value none stands for a draw by rejection that does not end. -/
noncomputable section
namespace Refine.GlazeJoined
open Rust Classical
open Common (Bytes)
open Mldsa (read)
open Glaze (F Four Hash stream digest drawF two four pack unpack)

/-- Elements at 44 bits each, and n of them below P from bytes of just that length whose spare bits are zero. -/
def packF (x : List F) : Bytes := pack 44 (x.map ZMod.val)
def unpackF (n : ℕ) (b : Bytes) : Option (List F) := do
  let v ← unpack 44 n b
  guard (∀ x ∈ v, x < Moulin.P)
  pure (v.map Nat.cast)
/-- The n strings of w bytes at the start of b. -/
def cut (w n : ℕ) (b : Bytes) : List Bytes := (List.range n).map fun i => (b.drop (w * i)).take w
def zeros (n : ℕ) : Bytes := .replicate n 0
/-- The name of a block: pool, party and block. The key block has the number 2^32 - 1. -/
def context (sid : Bytes) (party block : ℕ) : Bytes := sid ++ two party ++ le 4 block

variable (H : Hash)
/-- A digest of n bytes on an input with no lengths. -/
def short (n : ℕ) (l : String) (x : Bytes) : Bytes := read (H l x) 0 n

/-! ## What the toss gives -/

/-- lambda', by place in a quartet, and the four rows of Upsilon of a party. -/
def lambda (toss : Bytes) : Option (List Four) :=
  (drawF (stream H "glaze-joined/link" [toss]) 16 0).map fun x => (List.range 4).map fun p => four (x.1.drop (4 * p))
def upsilon (toss : Bytes) (party : ℕ) : Option (List (List F)) :=
  (drawF (stream H "glaze-joined/tie" [toss, two party]) 512 0).map fun x => (List.range 4).map fun j => (x.1.drop (128 * j)).take 128
def shifts (toss : Bytes) (party a : ℕ) : ℕ × ℕ :=
  let f := stream H "glaze-joined/shifts" [toss, two party, le 4 a]
  ((f 0).val % 32, (f 1).val % 32)

/-! ## Trees -/
section
variable (node : Bytes → Bytes → Bytes)
def up (level : List Bytes) : List Bytes := (List.range (level.length / 2)).map fun i => node level[2 * i]! level[2 * i + 1]!
/-- The levels over the leaves, which digests of n zero bytes fill up to a power of two. -/
def levels (n : ℕ) (leaves : List Bytes) : List (List Bytes) :=
  let d := Glaze.depth leaves.length
  (List.range (d + 1)).map fun j => (up node)^[j] (leaves ++ .replicate (2 ^ d - leaves.length) (zeros n))
/-- The root that the leaf at place i reaches along the siblings. -/
def climb (leaf : Bytes) (i : ℕ) (path : List Bytes) : Bytes :=
  (path.foldl (fun (h, j) s => (if j % 2 = 0 then node h s else node s h, j / 2)) (leaf, i)).1
end
/-- The nodes of the tree over the leaves of a block, the node of a block, and the nodes of the tree over padded sums. -/
def leafNode (n : ℕ) (ctx l r : Bytes) : Bytes := short H n "glaze-joined/leaf-tree" (Fips204.Keccak.encodeString ctx ++ l ++ r)
def blockNode (n : ℕ) (ctx block root : Bytes) : Bytes := short H n "glaze-joined/block" (Fips204.Keccak.encodeString ctx ++ block ++ root)
def sumNode (l r : Bytes) : Bytes := short H 64 "glaze-joined/sum-tree" (l ++ r)
/-- The places of the T - 1 members before this place in the cyclic order, the nearest first. -/
def verified (place size T : ℕ) : List ℕ := (List.range' 1 (T - 1)).map fun s => (place + size - s) % size

/-! ## Pads, sums and the digest that Reveal binds -/

def padCommit (ctx seed : Bytes) : Bytes := digest H "glaze-joined/pad-commit" [ctx, seed]
/-- The pad of the n cells of attempt k. -/
def cellPad (ctx seed : Bytes) (k n : ℕ) : List ℕ :=
  let f := stream H "glaze-joined/cell-pad" [ctx, seed, two k]
  (List.range n).map fun x => number (read f (2 * x) 2) % 2 ^ 11
def sumLeaf (sid : Bytes) (b k : ℕ) (sum : Bytes) : Bytes := digest H "glaze-joined/sum-leaf" [sid, le 4 b, two k, sum]
def bound (cms : List Bytes) (root : Bytes) : Bytes := digest H "glaze-joined/bound" [digest H "glaze-joined/pads-listed" cms, root]
/-- The opened sum of n cells: the padded sum less the pad of each member. The seeds have w bytes each. -/
def openSum (n w : ℕ) (sid : Bytes) (set : List ℕ) (b k : ℕ) (sum seeds : Bytes) : Option (List ℕ) := do
  let v ← unpack 11 n sum
  guard (seeds.length = w * set.length)
  let pads := (set.zip (cut w set.length seeds)).map fun (i, s) => cellPad H (context sid i b) s k n
  pure <| (List.range n).map fun x => ((((v[x]! : ℕ) : ℤ) - ((pads.map (·[x]!)).sum : ℕ)) % 2 ^ 11).toNat
/-- The head of a request. -/
def head (sid : Bytes) (b : ℕ) : Bytes := sid.take 8 ++ le 4 b
/-- The integers modulo the prime of the responses, 2^20 - 3. -/
abbrev Residue := ZMod 1048573

end Refine.GlazeJoined
