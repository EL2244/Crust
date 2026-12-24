import Refine.Seed.Statement.Hash

/-!
# The calls of varve-keys' hashes absorb different strings

The games on the code put a table in the place of each hash and index it by all arguments of the call. That is sound
for one random function only if two different calls absorb different strings. Refine.Seed.Statement.Hash says what each
body absorbs, and apart from this that labels differ and that inputs name their fields. This file joins the two: one
type holds each call of the nine hashes under varve-keys' labels with all its arguments, each call returns the first
32 or 48 bytes of cSHAKE256 on the string absorbed, this string fixes the call, and no call under a label of varve
absorbs it. A body that drops an argument or takes the label of another call cannot meet this. That the tables of a
game are one random function read at these strings is not stated as a game.
-/

namespace Refine.Seed.Apart

open Aeneas Aeneas.Std Refine.Seed.Hash
open Common (Bytes)
open Rust (bytes)
open Refine.Mldsa (cshakeHead)

inductive Call
  | batch (root : B48) (number : Usize) (faulty : B16) | go (counted : B48) (squares : Slice U8) | read (ids : Slice U8)
  | leaf (run : B48) (view : Usize) (x : Slice U8) | root (sid run top : B48) | shown (table keys : B48)
  | tag (run : B48) (view : Usize) (shared : B32) (lb capsule : Slice U8) (message : B32)
  | mask (shared : B32) (tag : Slice U8) | reject (run : B48) (view : Usize) (packed : Slice U8)

/-- Batch numbers lie below 256, views below 2^32, and a sender's label has less than 2^61 bytes. -/
def Call.Fits : Call → Prop
  | .batch _ n _ => n.val < 256 | .leaf _ u _ | .reject _ u _ => u.val < 2 ^ 32
  | .tag _ u _ lb _ _ => u.val < 2 ^ 32 ∧ lb.val.length < 2 ^ 61 | _ => True
def Call.name : Call → String
  | .batch .. => "batch" | .go .. => "go" | .read _ => "read" | .leaf .. => "leaf" | .root .. => "root"
  | .shown .. => "shown" | .tag .. => "tag" | .mask .. => "mask" | .reject .. => "reject"
def Call.input : Call → Bytes
  | .batch a n x => batchIn a n x | .go a x => bytes a.val ++ bytes x.val | .read x => bytes x.val
  | .leaf a u x | .reject a u x => viewIn a u (bytes x.val) | .root a b c => bytes a.val ++ bytes b.val ++ bytes c.val
  | .shown a b => bytes a.val ++ bytes b.val | .tag a u k lb c m => tagIn a u k lb c m
  | .mask k t => bytes k.val ++ bytes t.val
/-- The code's call returns the first bytes of the output f: 48 for digests, 32 for tag, mask and reject. -/
def Call.Gives (f : ℕ → Fin 256) : Call → Prop
  | .batch a n x => GivesBytes (N := 48#usize) (varve_keys_hash.hash.batch a n x) f
  | .go a x => GivesBytes (N := 48#usize) (varve_keys_hash.hash.go a x) f
  | .read x => GivesBytes (N := 48#usize) (varve_keys_hash.hash.read x) f
  | .leaf a u x => GivesBytes (N := 48#usize) (varve_keys_hash.hash.key_leaf a u x) f
  | .root a b c => GivesBytes (N := 48#usize) (varve_keys_hash.hash.keys_root a b c) f
  | .shown a b => GivesBytes (N := 48#usize) (varve_keys_hash.hash.shown a b) f
  | .tag a u k lb c m => GivesBytes (N := 32#usize) (varve_keys_hash.hash.tag a u k lb c m) f
  | .mask k t => GivesBytes (N := 32#usize) (varve_keys_hash.hash.mask k t) f
  | .reject a u x => GivesBytes (N := 32#usize) (varve_keys_hash.hash.reject a u x) f
/-- The string that the sponge absorbs. -/
def Call.absorbed (c : Call) : Bytes := cshakeHead [] (keysLabel c.name) ++ c.input

def Claim : Prop := (∀ c : Call, c.Fits → c.Gives (HK c.name c.input)) ∧ Set.InjOn Call.absorbed {c | c.Fits} ∧
  ∀ l ∈ labels.take 19, ∀ x (c : Call), cshakeHead [] l ++ x ≠ c.absorbed

end Refine.Seed.Apart
