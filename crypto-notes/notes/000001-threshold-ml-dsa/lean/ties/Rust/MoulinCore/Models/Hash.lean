import Rust.MoulinCore.Types
import Rust.Std.Funs
import Fips204.Proof.Keccak
/-! # The calls that hash or squeeze

A hash gives the digest of a label and parts. g, g_under, prf and shake give a stream at its start: it holds one block of
zeros, its place stands at the end of that block, and its sponge has given nothing yet. refill takes the next block. join
sets up to four unread streams side by side, and words reads them. A second translation reads the bodies of these calls,
and Refine.MoulinCore shows that they compute these models where Ext holds the standard functions. -/
set_option linter.dupNamespace false
open Aeneas Aeneas.Std Result Rust
open Common (Bytes)

namespace moulin_core
/-- The bytes from place n on, and the first n bytes. -/
def Xof.past (s : Xof) (n : ℕ) : Xof := fun i => s (n + i)
def Xof.first (s : Xof) (n : ℕ) : Bytes := (List.range n).map s
/-- The first n bytes as a number, lowest byte first. -/
def Xof.lead (t : Xof) (n : ℕ) : ℕ := ∑ i ∈ Finset.range n, (t i).val * 256 ^ i
/-- encode_string of SP 800-185 on each part. -/
def encoded (parts : List Bytes) : Bytes := parts.flatMap Fips204.Keccak.encodeString
/-- The same, written out. -/
theorem encoded_fun : encoded = fun parts => parts.flatMap fun p =>
    let n := (8 * p.length).log2 / 8 + 1; .ofNat 256 n :: (le n (8 * p.length)).reverse ++ p := by
  unfold encoded; rw [funext Fips204.Keccak.encodeString_log2]; rfl
theorem encoded_form (parts : List Bytes) : encoded parts = parts.flatMap fun p =>
    let n := (8 * p.length).log2 / 8 + 1; .ofNat 256 n :: (le n (8 * p.length)).reverse ++ p := congrFun encoded_fun parts
/-- The blocks of 136 bytes with the numbers lane, lane + 4 and so on, in the first rounds of four blocks. -/
def laneInput (y : Bytes) (rounds lane : ℕ) : Bytes :=
  (List.range rounds).flatMap fun r => (y.drop (136 * (4 * r + lane))).take 136
/-- Word j of four outputs, where word 4 i + l holds the bytes 8 i to 8 i + 7 of output l. -/
def wordOfFour (t : ℕ → Xof) (j : ℕ) : ℕ := ((t (j % 4)).past (8 * (j / 4))).lead 8
/-- The bytes of a name, and the label that it gives after the prefix "moulin-". -/
def hash.spelled (l : Str) : Bytes := bytes (show Slice U8 from l).val
def hash.labelled (l : Str) : Bytes := [109, 111, 117, 108, 105, 110, 45] ++ hash.spelled l
/-- A stream of this output, with this many bytes a block. -/
def hash.opened (rate : Usize) (out : Xof) : hash.Stream :=
  ⟨⟨out, rate.val⟩, alloc.vec.Vec.from (List.replicate rate.val 0#u8) (by rw [List.length_replicate]; scalar_tac), rate⟩
def hash.Stream.refill (s : hash.Stream) : Result hash.Stream :=
  let held : alloc.vec.Vec U8 := s.held
  ok ⟨⟨s.sponge.out.past held.val.length, 0⟩,
    alloc.vec.Vec.from (unbytes (s.sponge.out.first held.val.length)) (by simp [Xof.first]), 0#usize⟩
def hash.Four.words (f : hash.Four) (out : Slice U64) : Result (hash.Four × Slice U64) :=
  let n := out.val.length / 4
  ok (⟨fun l => (f.lanes l).past (8 * n)⟩, Slice.from
    (out.val.mapIdx fun j x => if j < 4 * n then ⟨BitVec.ofNat 64 (wordOfFour f.lanes j)⟩ else x) (by simp))

variable [X : Ext]
def hash.digestOf (y : Bytes) : Result (Std.Array U8 64#usize) := ok (arr _ (X.hash y))
def hash.hash (l : Str) (p : Slice (Slice U8)) : Result (Std.Array U8 64#usize) :=
  hash.digestOf (X := X) (encoded (hash.labelled l :: parts p.val))
def hash.hash_owned (l : Str) (p : Slice (alloc.vec.Vec U8)) : Result (Std.Array U8 64#usize) :=
  hash.digestOf (X := X) (encoded (hash.labelled l :: owned p.val))
def hash.hash_encoded (l : Str) (y : Slice U8) : Result (Std.Array U8 64#usize) :=
  hash.digestOf (X := X) (encoded [hash.labelled l] ++ bytes y.val)
/-- The first 64 bytes of SHAKE256 on each lane, word by word. It fails if the rounds pass the end of the bytes. -/
def hash.lanes (y : Slice U8) (rounds : Usize) : Result (alloc.vec.Vec U8) :=
  if 544 * rounds.val ≤ y.val.length then
    vec ((List.range 32).flatMap fun j => le 8 (wordOfFour (fun l => X.shake256 (laneInput (bytes y.val) rounds.val l)) j))
  else fail .panic
def hash.g (l : Str) (p : Slice (Slice U8)) : Result hash.Stream :=
  ok (hash.opened 136#usize (X.g (hash.labelled l) (encoded (parts p.val))))
def hash.g_under (key : Slice U8) (l : Str) (p : Slice (Slice U8)) : Result hash.Stream :=
  ok (hash.opened 136#usize (X.g (hash.labelled l) (encoded (bytes key.val :: parts p.val))))
def hash.prf (key : Slice U8) (l : Str) (p : Slice (Slice U8)) : Result hash.Stream :=
  ok (hash.opened 136#usize (X.prf (bytes key.val) (hash.labelled l) (encoded (parts p.val))))
def hash.prf_owned (key : Slice U8) (l : Str) (p : Slice (alloc.vec.Vec U8)) : Result hash.Stream :=
  ok (hash.opened 136#usize (X.prf (bytes key.val) (hash.labelled l) (encoded (owned p.val))))
def hash.seeded (new hedge : Slice U8) (calls : U64) : Result hash.Stream :=
  ok (hash.opened 136#usize
    (X.g (hash.labelled (Rust.toStr "core/seed")) (encoded [bytes new.val, bytes hedge.val, le 8 calls.val])))
/-- The model covers the rates of SHAKE256 and SHAKE128, and fails at each other rate. -/
def hash.shake (rate : Usize) (p : Slice (Slice U8)) : Result hash.Stream :=
  if rate.val = 136 then ok (hash.opened rate (X.shake256 (parts p.val).flatten))
  else if rate.val = 168 then ok (hash.opened rate (X.shake128 (parts p.val).flatten)) else fail .panic
/-- It fails on more than four streams, and on a stream that has given a block or has another rate than 136. -/
def hash.Four.join (s : Slice hash.Stream) : Result hash.Four :=
  if s.val.length ≤ 4 ∧ ∀ x ∈ s.val, x.sponge.place = 136 then
    ok ⟨fun l => if l < 4 then (s.val[l]?.map (·.sponge.out)).getD (X.shake256 []) else 0⟩
  else fail .panic
end moulin_core
