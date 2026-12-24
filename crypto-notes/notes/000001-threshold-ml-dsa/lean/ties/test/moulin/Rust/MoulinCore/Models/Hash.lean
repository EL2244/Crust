import Rust.MoulinCore.Types
import Rust.Std.Funs
import Replay
/-! # For runs alone: the calls of Rust.MoulinCore.Models.Hash on SHA3-512, cSHAKE256, KMACXOF256 and SHAKE -/
open Aeneas Aeneas.Std Result Replay
namespace moulin_core
def hash.labelled (l : Str) : ByteArray := "moulin-".toUTF8 ++ ofSlice l
def encoded (parts : List ByteArray) : ByteArray := parts.foldl (fun a p => a ++ Native.leftEncode (8 * p.size) ++ p) .empty
def parts (p : Slice (Slice U8)) : List ByteArray := p.val.map ofSlice
def owned (p : Slice (alloc.vec.Vec U8)) : List ByteArray := p.val.map ofVec
def hash.opened (rate : Usize) (s : Native.State) : Result hash.Stream :=
  ok ⟨⟨s, rate.val, true⟩, vec ⟨.replicate rate.val 0⟩, rate⟩
def hash.Stream.refill (s : hash.Stream) : Result hash.Stream :=
  let t := s.sponge.state.permute
  ok ⟨⟨t, s.sponge.rate, false⟩, vec (t.block s.sponge.rate (.emptyWithCapacity s.sponge.rate)), 0#usize⟩
def hash.Four.words (f : hash.Four) (out : Slice U64) : Result (hash.Four × Slice U64) :=
  let r := Native.Four.words f (out.len.val / 4)
  if out.len.val % 4 = 0 then ok (r.1, Replay.words r.2) else fail .panic
variable [X : Ext]
def hash.digestOf (y : ByteArray) : Result (Std.Array U8 64#usize) := ok (array _ (Native.sha3_512 y))
def hash.hash (l : Str) (p : Slice (Slice U8)) := hash.digestOf (encoded (hash.labelled l :: parts p))
def hash.hash_owned (l : Str) (p : Slice (alloc.vec.Vec U8)) := hash.digestOf (encoded (hash.labelled l :: owned p))
def hash.hash_encoded (l : Str) (y : Slice U8) := hash.digestOf (encoded [hash.labelled l] ++ ofSlice y)
def hash.lanes (y : Slice U8) (rounds : Usize) : Result (alloc.vec.Vec U8) :=
  let y := ofSlice y
  if 544 * rounds.val ≤ y.size then
    let t := (List.range 4).map fun l => Native.shake256 (Native.laneInput y rounds.val l) 64
    ok (vec ((List.range 8).foldl (fun a i => t.foldl (fun a z => a ++ z.extract (8 * i) (8 * i + 8)) a) .empty))
  else fail .panic
def hash.g (l : Str) (p : Slice (Slice U8)) := hash.opened 136#usize (Native.cshake (hash.labelled l) (encoded (parts p)))
def hash.g_under (key : Slice U8) (l : Str) (p : Slice (Slice U8)) :=
  hash.opened 136#usize (Native.cshake (hash.labelled l) (encoded (ofSlice key :: parts p)))
def hash.prf (key : Slice U8) (l : Str) (p : Slice (Slice U8)) :=
  hash.opened 136#usize (Native.kmac (ofSlice key) (hash.labelled l) (encoded (parts p)))
def hash.prf_owned (key : Slice U8) (l : Str) (p : Slice (alloc.vec.Vec U8)) :=
  hash.opened 136#usize (Native.kmac (ofSlice key) (hash.labelled l) (encoded (owned p)))
def hash.seeded (new hedge : Slice U8) (calls : U64) :=
  hash.opened 136#usize (Native.cshake "moulin-core/seed".toUTF8 (encoded [ofSlice new, ofSlice hedge,
    ⟨((List.range 8).map fun i => (calls.val / 256 ^ i % 256).toUInt8).toArray⟩]))
def hash.shake (rate : Usize) (p : Slice (Slice U8)) : Result hash.Stream :=
  if rate.val = 136 ∨ rate.val = 168 then hash.opened rate (Native.absorb rate.val 0x1f ((parts p).foldl (· ++ ·) .empty)) else fail .panic
def hash.Four.join (s : Slice hash.Stream) : Result hash.Four :=
  let s := s.val
  let lane (l : Nat) := (s[l]?.map (·.sponge.state)).getD (Native.absorb 136 0x1f .empty)
  if s.length ≤ 4 ∧ s.all fun x => x.sponge.fresh ∧ x.sponge.rate = 136 then ok ⟨lane 0, lane 1, lane 2, lane 3, 17⟩ else fail .panic
end moulin_core
