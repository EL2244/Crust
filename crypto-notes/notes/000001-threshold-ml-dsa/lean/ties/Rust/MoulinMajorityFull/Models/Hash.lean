import Rust.MoulinMajorityFull.Types.Hash
import Rust.Std.SpecFuns
/-! # The models of the hashes of hash.rs

The hashes give the digest of a label and parts. g, g_under, prf and shake give a stream at its start, refill takes
the next block, join sets up to four unread streams side by side, and words reads them. The second translation reads
the bodies of these functions, and Refine.MoulinMajorityFull.Main.Base shows that they compute these models where the tables
hold the standard functions, for labels below 2^31 bytes, parts below 2^61 bytes and well-formed sponge states.

The models return at each length of parts. lanes fails below 544 bytes a round, and join fails on more than four
streams or on a stream that has been read, where Rust panics. shake fails at a rate other than 136 or 168. spend does
not return, so a claim counts a run that spends a draw only where it counts runs that do not return. -/
open Rust
set_option linter.dupNamespace false
open Aeneas Aeneas.Std Result MoulinMajority Refine.MoulinMajorityFull
open Common (Bytes)

/-- The blocks of 136 bytes with the numbers lane, lane + 4 and so on, in the first rounds of four blocks. -/
def Refine.MoulinMajorityFull.laneInput (y : Bytes) (rounds lane : ℕ) : Bytes :=
  (List.range rounds).flatMap fun r => (y.drop (136 * (4 * r + lane))).take 136
/-- Word j of four sequences, where word 4 i + l holds the bytes 8 i to 8 i + 7 of sequence l. -/
def Refine.MoulinMajorityFull.wordOfFour (t : ℕ → Xof) (j : ℕ) : ℕ := lead ((t (j % 4)).past (8 * (j / 4))) 8

namespace moulin_majority_full.hash
variable [X : MoulinMajority.Rust.Ext]
/-- The bytes of a label. -/
def spelled (l : Str) : Bytes := bytes (show Slice U8 from l).val
/-- The bytes of a label after the crate's prefix. -/
def labelled (l : Str) : Bytes := text "moulin-m/1/" ++ spelled l
/-- A stream of this output, with this many bytes a block. -/
def opened (rate : Usize) (out : Xof) : Stream :=
  ⟨⟨out, rate.val⟩, alloc.vec.Vec.from (List.replicate rate.val 0#u8) (by rw [List.length_replicate]; scalar_tac), rate⟩
/-- The oracle's digest of these bytes. -/
def digestOf (y : Bytes) : Result (Std.Array U8 64#usize) := ok (arr _ (X.calls.hash y))
def hash (l : Str) (p : Slice (Slice U8)) : Result (Std.Array U8 64#usize) := digestOf (encode (labelled l :: parts p.val))
def hash_owned (l : Str) (p : Slice (alloc.vec.Vec U8)) : Result (Std.Array U8 64#usize) :=
  digestOf (encode (labelled l :: owned p.val))
def hash_encoded (l : Str) (y : Slice U8) : Result (Std.Array U8 64#usize) := digestOf (encode [labelled l] ++ bytes y.val)
/-- The first 64 bytes of SHAKE256 on each lane, word by word. -/
def lanes (y : Slice U8) (rounds : Usize) : Result (alloc.vec.Vec U8) :=
  if 544 * rounds.val ≤ y.val.length then
    vec ((List.range 32).flatMap fun j => MoulinMajority.le 8 (wordOfFour (fun l => X.calls.shake256 (laneInput (bytes y.val) rounds.val l)) j))
  else fail .panic
def g (l : Str) (p : Slice (Slice U8)) : Result Stream := ok (opened 136#usize (X.calls.g (labelled l) (encode (parts p.val))))
def g_under (key : Slice U8) (l : Str) (p : Slice (Slice U8)) : Result Stream :=
  ok (opened 136#usize (X.calls.g (labelled l) (encode (bytes key.val :: parts p.val))))
def prf (key : Slice U8) (l : Str) (p : Slice (Slice U8)) : Result Stream :=
  ok (opened 136#usize (X.calls.prf (bytes key.val) (labelled l) (encode (parts p.val))))
/-- SHAKE256 at the rate 136 and SHAKE128 at the rate 168. -/
def shake (rate : Usize) (p : Slice (Slice U8)) : Result Stream :=
  if rate.val = 136 then ok (opened rate (X.calls.shake256 (parts p.val).flatten))
  else if rate.val = 168 then ok (opened rate (X.calls.shake128 (parts p.val).flatten)) else fail .panic
def Stream.refill (s : Stream) : Result Stream :=
  let held : alloc.vec.Vec U8 := s.held
  ok ⟨⟨s.sponge.out.past held.val.length, 0⟩,
    alloc.vec.Vec.from (unbytes (s.sponge.out.first held.val.length)) (by simp), 0#usize⟩
/-- Fails on more than four streams, and on a stream that has given a block or has another rate than 136. -/
def Four.join (s : Slice Stream) : Result Four :=
  if s.val.length ≤ 4 ∧ ∀ x ∈ s.val, x.sponge.place = 136 then
    ok ⟨fun l => if l < 4 then (s.val[l]?.map (·.sponge.out)).getD (X.calls.shake256 []) else 0⟩
  else fail .panic
def Four.words (f : Four) (out : Slice U64) : Result (Four × Slice U64) :=
  let n := out.val.length / 4
  ok (⟨fun l => (f.lanes l).past (8 * n)⟩, Slice.from
    (out.val.mapIdx fun j x => if j < 4 * n then ⟨BitVec.ofNat 64 (wordOfFour f.lanes j)⟩ else x) (by simp))
/-- In Rust a spent draw leaves a mark that ends the run at its next message or write. The model does not return. -/
def spend : Result Unit := div
end moulin_majority_full.hash
