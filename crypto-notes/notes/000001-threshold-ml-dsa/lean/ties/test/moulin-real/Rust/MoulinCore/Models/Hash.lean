import Rust.MoulinCore.Types
import Rust.Std.Funs
/-! For runs on vectors: each call that hashes or squeezes runs its translated body. -/
open Aeneas Aeneas.Std Result Rust

namespace moulin_core
instance : moulin_core_hash.Ext := ⟨0⟩
@[inline] def hash.Stream.inner (s : hash.Stream) : moulin_core_hash.hash.Stream := ⟨s.sponge, s.held, s.at⟩
@[inline] def hash.outer (r : Result moulin_core_hash.hash.Stream) : Result hash.Stream := do
  let s ← r
  ok ⟨s.sponge, s.held, s.at⟩
def hash.Stream.refill (s : hash.Stream) : Result hash.Stream := hash.outer s.inner.refill
def hash.Four.words (f : hash.Four) (out : Slice U64) : Result (hash.Four × Slice U64) := moulin_core_hash.hash.Four.words f out

variable [X : Ext]
include X
def hash.hash (l : Str) (p : Slice (Slice U8)) : Result (Std.Array U8 64#usize) := let _ := X; moulin_core_hash.hash.hash l p
def hash.hash_owned (l : Str) (p : Slice (alloc.vec.Vec U8)) : Result (Std.Array U8 64#usize) :=
  let _ := X; moulin_core_hash.hash.hash_owned l p
def hash.hash_encoded (l : Str) (y : Slice U8) : Result (Std.Array U8 64#usize) :=
  let _ := X; moulin_core_hash.hash.hash_encoded l y
def hash.lanes (y : Slice U8) (rounds : Usize) : Result (alloc.vec.Vec U8) := let _ := X; moulin_core_hash.hash.lanes y rounds
def hash.g (l : Str) (p : Slice (Slice U8)) : Result hash.Stream := let _ := X; hash.outer (moulin_core_hash.hash.g l p)
def hash.g_under (key : Slice U8) (l : Str) (p : Slice (Slice U8)) : Result hash.Stream :=
  let _ := X; hash.outer (moulin_core_hash.hash.g_under key l p)
def hash.prf (key : Slice U8) (l : Str) (p : Slice (Slice U8)) : Result hash.Stream :=
  let _ := X; hash.outer (moulin_core_hash.hash.prf key l p)
def hash.prf_owned (key : Slice U8) (l : Str) (p : Slice (alloc.vec.Vec U8)) : Result hash.Stream :=
  let _ := X; hash.outer (moulin_core_hash.hash.prf_owned key l p)
def hash.seeded (new hedge : Slice U8) (calls : U64) : Result hash.Stream :=
  let _ := X; hash.outer (moulin_core_hash.hash.seeded new hedge calls)
def hash.shake (rate : Usize) (p : Slice (Slice U8)) : Result hash.Stream :=
  let _ := X; hash.outer (moulin_core_hash.hash.shake rate p)
def hash.Four.join (s : Slice hash.Stream) : Result hash.Four :=
  let _ := X; moulin_core_hash.hash.Four.join (Slice.from (s.val.map (·.inner)) (by simp))
end moulin_core
