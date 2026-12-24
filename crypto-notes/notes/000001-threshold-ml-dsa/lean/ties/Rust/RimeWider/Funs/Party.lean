-- Written by code/translate.sh from the crate rime-wider. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.RimeWider.Types
import Rust.RimeWider.Ext
import Rust.RimeWider.Funs.Accept
import Rust.RimeWider.Funs.CoreSrcSliceCmp
import Rust.RimeWider.Funs.Dealer
import Rust.RimeWider.Funs.Family
import Rust.RimeWider.Funs.Group
import Rust.RimeWider.Funs.Keycheck
import Rust.RimeWider.Funs.Lists
import Rust.RimeWider.Funs.Own
import Rust.RimeWider.Funs.Pack
import Rust.RimeWider.Funs.Padded
import Rust.RimeWider.Funs.Params
import Rust.RimeWider.Funs.Piece
import Rust.RimeWider.Funs.Sets
import Rust.RimeWider.Funs.Share
import Rust.RimeWider.Funs.Wipe
import Rust.RimeWider.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace rime_wider

variable [X : Ext]

/-- [rime_wider::party::{rime_wider::party::Signer}::block_passes]: loop body 0:
    Source: 'rime-wider/src/party.rs' -/
@[rust_loop_body]
def _root_.rime_wider.party.Signer.block_passes_loop.body
  (row : params.Row)
  (rests : alloc.vec.Vec ((wipe.Wiped (alloc.vec.Vec (Array Std.I64
  256#usize))) × (wipe.Wiped (alloc.vec.Vec (Array Std.I64 256#usize)))))
  (iter : core.ops.range.Range Std.Usize) (fine : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done fine)
  | some b =>
    let (_, w) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ((wipe.Wiped
        (alloc.vec.Vec (Array Std.I64 256#usize))) × (wipe.Wiped (alloc.vec.Vec
        (Array Std.I64 256#usize))))) rests b
    let b1 ← keycheck.passes row w
    ok (cont (iter1, fine && b1))

/-- [rime_wider::party::{rime_wider::party::Signer}::block_passes]: loop 0:
    Source: 'rime-wider/src/party.rs' -/
@[rust_loop]
def _root_.rime_wider.party.Signer.block_passes_loop
  (iter : core.ops.range.Range Std.Usize) (row : params.Row)
  (rests : alloc.vec.Vec ((wipe.Wiped (alloc.vec.Vec (Array Std.I64
  256#usize))) × (wipe.Wiped (alloc.vec.Vec (Array Std.I64 256#usize)))))
  (fine : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, fine1) => party.Signer.block_passes_loop.body row rests iter1
      fine1)
    (iter, fine)

/-- [rime_wider::party::{rime_wider::party::Signer}::block_passes]:
    Source: 'rime-wider/src/party.rs' -/
def _root_.rime_wider.party.Signer.block_passes
  (self : party.Signer) (block : Slice Std.U64) : Result Bool := do
  let s := alloc.vec.Vec.deref self.held
  let v := self.pieces
  let s1 := alloc.vec.Vec.deref v
  let s2 := alloc.vec.Vec.deref self.noises
  let v1 := self.residuals
  let s3 := alloc.vec.Vec.deref v1
  let rests ← share.shares_and_rests self.g.row self.i block s s1 s2 s3
  let i := alloc.vec.Vec.len rests
  party.Signer.block_passes_loop { start := 0#usize, «end» := i } self.g.row
    rests true

/-- [rime_wider::party::BLOCK]
    Source: 'rime-wider/src/party.rs' -/
@[global_simps, irreducible] def _root_.rime_wider.party.BLOCK : Std.Usize := 24#usize

/-- [rime_wider::party::{rime_wider::party::Signer}::blocks_pass]: loop body 0:
    Source: 'rime-wider/src/party.rs' -/
@[rust_loop_body]
def _root_.rime_wider.party.Signer.blocks_pass_loop.body
  (self : party.Signer) (list : Slice Std.U64) (fine : Bool)
  (start : Std.Usize) :
  Result (ControlFlow (Bool × Std.Usize) Bool)
  := do
  let i := Slice.len list
  if start < i
  then
    let i1 := Slice.len list
    let i2 ← start + party.BLOCK
    let «end» ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize i1 i2
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U64) list { start, «end» }
    let b ← party.Signer.block_passes self s
    ok (cont (fine && b, «end»))
  else ok (done fine)

/-- [rime_wider::party::{rime_wider::party::Signer}::blocks_pass]: loop 0:
    Source: 'rime-wider/src/party.rs' -/
@[rust_loop]
def _root_.rime_wider.party.Signer.blocks_pass_loop
  (self : party.Signer) (list : Slice Std.U64) (fine : Bool)
  (start : Std.Usize) :
  Result Bool
  := do
  loop
    (fun (fine1, start1) => party.Signer.blocks_pass_loop.body self list fine1
      start1)
    (fine, start)

/-- [rime_wider::party::{rime_wider::party::Signer}::blocks_pass]:
    Source: 'rime-wider/src/party.rs' -/
@[reducible]
def _root_.rime_wider.party.Signer.blocks_pass
  (self : party.Signer) (list : Slice Std.U64) : Result Bool := do
  party.Signer.blocks_pass_loop self list true 0#usize

/-- [rime_wider::party::all_same]: loop body 0:
    Source: 'rime-wider/src/party.rs' -/
@[rust_loop_body]
def _root_.rime_wider.party.all_same_loop.body
  (list : Slice Std.U64) (s : Std.U64) (iter : core.ops.range.Range Std.Usize)
  (all : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some a =>
    let i ← Slice.index_usize list a
    ok (cont (iter1, all && (i = s)))

/-- [rime_wider::party::all_same]: loop 0:
    Source: 'rime-wider/src/party.rs' -/
@[rust_loop]
def _root_.rime_wider.party.all_same_loop
  (iter : core.ops.range.Range Std.Usize) (list : Slice Std.U64) (s : Std.U64)
  (all : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, all1) => party.all_same_loop.body list s iter1 all1)
    (iter, all)

/-- [rime_wider::party::all_same]:
    Source: 'rime-wider/src/party.rs' -/
def _root_.rime_wider.party.all_same (list : Slice Std.U64) (s : Std.U64) : Result Bool := do
  let i := Slice.len list
  party.all_same_loop { start := 0#usize, «end» := i } list s true

/-- [rime_wider::party::{rime_wider::party::Signer}::checked_in]:
    Source: 'rime-wider/src/party.rs' -/
def _root_.rime_wider.party.Signer.checked_in
  (self : party.Signer) (list : Slice Std.U64) : Result Bool := do
  let b ← lists.quorums self.g.row.t self.g.row.n list self.i
  if b
  then
    match self.fixed with
    | none => party.Signer.blocks_pass self list
    | some t =>
      let (fixed, _, rest) := t
      let b1 ← party.all_same list fixed
      if b1
      then keycheck.passes self.g.row rest
      else ok false
  else ok false

/-- [rime_wider::party::{rime_wider::party::Signer}::sets]:
    Source: 'rime-wider/src/party.rs' -/
def _root_.rime_wider.party.Signer.sets
  (self : party.Signer) : Result (alloc.vec.Vec Std.U64) := do
  let v ← lists.all self.g.row.n self.g.row.t
  let s := alloc.vec.Vec.deref v
  lists.with s self.i

/-- [rime_wider::party::{rime_wider::party::Signer}::checked]:
    Source: 'rime-wider/src/party.rs' -/
def _root_.rime_wider.party.Signer.checked (self : party.Signer) : Result Bool := do
  let v ← party.Signer.sets self
  let s := alloc.vec.Vec.deref v
  party.Signer.checked_in self s

/-- [rime_wider::party::noise]:
    Source: 'rime-wider/src/party.rs' -/
def _root_.rime_wider.party.noise
  (shape : gauss.Shape) (key : Array Std.U8 32#usize)
  (salt : Array Std.U8 64#usize) (m : Std.Usize) :
  Result ((wipe.Wiped (alloc.vec.Vec (Array Std.I32 256#usize))) × Bool)
  := do
  let i ← lift (UScalar.cast .U64 m)
  let i1 ← gauss.Shape.blocks shape
  let w ← hash.noise key salt i i1
  let s := alloc.vec.Vec.deref w
  piece.draw shape s

/-- [rime_wider::party::noise_of]:
    Source: 'rime-wider/src/party.rs' -/
def _root_.rime_wider.party.noise_of
  (g : group.Group) (every : gauss.Shape) (group1 : Std.U64)
  (key : Array Std.U8 32#usize) (m : Std.Usize) :
  Result ((wipe.Wiped (alloc.vec.Vec (Array Std.I32 256#usize))) × Bool)
  := do
  let i ← core.num.U64.count_ones group1
  let i1 ← lift (UScalar.cast .U16 i)
  let o ← params.Estimates.noise_of g.row.estimates i1
  match o with
  | none => party.noise every key g.salt m
  | some v => let s ← piece.shape v
              party.noise s key g.salt m

/-- [rime_wider::party::seeds_of]: loop body 0:
    Source: 'rime-wider/src/party.rs' -/
@[rust_loop_body]
def _root_.rime_wider.party.seeds_of_loop.body
  (seeds : Slice Std.U8) (places : Slice Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : wipe.Wiped (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (wipe.Wiped
    (alloc.vec.Vec Std.U8))) (wipe.Wiped (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some m =>
    let i ← 32#usize * m
    let i1 ← 32#usize * m
    let i2 ← i1 + 32#usize
    let (s, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) out { start := i, «end» := i2 }
    let i3 ← Slice.index_usize places m
    let i4 ← 32#usize * i3
    let i5 ← Slice.index_usize places m
    let i6 ← 32#usize * i5
    let i7 ← i6 + 32#usize
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) seeds { start := i4, «end» := i7 }
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
    let v := index_mut_back s2
    ok (cont (iter1, v))

/-- [rime_wider::party::seeds_of]: loop 0:
    Source: 'rime-wider/src/party.rs' -/
@[rust_loop]
def _root_.rime_wider.party.seeds_of_loop
  (iter : core.ops.range.Range Std.Usize) (seeds : Slice Std.U8)
  (places : Slice Std.Usize) (out : wipe.Wiped (alloc.vec.Vec Std.U8)) :
  Result (wipe.Wiped (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, out1) => party.seeds_of_loop.body seeds places iter1 out1)
    (iter, out)

/-- [rime_wider::party::seeds_of]:
    Source: 'rime-wider/src/party.rs' -/
def _root_.rime_wider.party.seeds_of
  (seeds : Slice Std.U8) (places : Slice Std.Usize) :
  Result (wipe.Wiped (alloc.vec.Vec Std.U8))
  := do
  let i := Slice.len places
  let i1 ← 32#usize * i
  let v ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i1
  let out ←
    wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) v
  let i2 := Slice.len places
  party.seeds_of_loop { start := 0#usize, «end» := i2 } seeds places out

/-- [rime_wider::party::common_key]:
    Source: 'rime-wider/src/party.rs' -/
def _root_.rime_wider.party.common_key
  (set : Std.U64) (held : Slice Std.U64) (seeds : Slice Std.U8) :
  Result (wipe.Wiped (Array Std.U8 32#usize))
  := do
  let v ← sets.holding held set
  let s := alloc.vec.Vec.deref v
  let w ← party.seeds_of seeds s
  let s1 := alloc.vec.Vec.deref w
  hash.group_key set s1

/-- [rime_wider::party::noises]: loop body 0:
    Source: 'rime-wider/src/party.rs' -/
@[rust_loop_body]
def _root_.rime_wider.party.noises_loop.body
  (r : params.Row) (a : Array Std.U8 64#usize) (v : alloc.vec.Vec Std.U8)
  (pk : mldsa.verify.PublicKey) (v1 : alloc.vec.Vec (Array Std.U32 256#usize))
  (a1 : Array Std.U8 64#usize) (a2 : Array Std.U8 64#usize)
  (a3 : Array Std.U8 64#usize) (v2 : alloc.vec.Vec Std.U8)
  (v3 : alloc.vec.Vec Std.U64) (v4 : alloc.vec.Vec (Array Std.I32 256#usize))
  (t : all_live.steer.Table) (s : gauss.Shape) (s1 : gauss.Shape)
  (a4 : Array Std.U64 64#usize) (i : Std.U16) (held : Slice Std.U64)
  (seeds : Slice Std.U8) (every : gauss.Shape) (all : alloc.vec.Vec Std.U64)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Std.U64 × (wipe.Wiped (alloc.vec.Vec (Array Std.I32
  256#usize))))) (drawn : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Std.U64 × (wipe.Wiped (alloc.vec.Vec (Array Std.I32 256#usize))))) × Bool)
    ((alloc.vec.Vec (Std.U64 × (wipe.Wiped (alloc.vec.Vec (Array Std.I32
    256#usize))))) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, drawn))
  | some m =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) all m
    let b ← sets.has i1 i
    if b
    then
      let i2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) all
          m
      let i3 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) all
          m
      let w ← party.common_key i3 held seeds
      let (x, good) ←
        party.noise_of
          {
            row := r,
            gid := a,
            pk := v,
            key := pk,
            fraction := v1,
            salt := a1,
            head := a2,
            origin := a3,
            digests := v2,
            holders := v3,
            low := v4,
            steer := t,
            nonce := s,
            pad := s1,
            trials := a4
          } every i2 w m
      let b1 ← ct.open core.core.marker.CopyBool good
      let i4 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) all
          m
      let out1 ← alloc.vec.Vec.push out (i4, x)
      ok (cont (iter1, out1, drawn && b1))
    else ok (cont (iter1, out, drawn))

/-- [rime_wider::party::noises]: loop 0:
    Source: 'rime-wider/src/party.rs' -/
@[rust_loop]
def _root_.rime_wider.party.noises_loop
  (iter : core.ops.range.Range Std.Usize) (r : params.Row)
  (a : Array Std.U8 64#usize) (v : alloc.vec.Vec Std.U8)
  (pk : mldsa.verify.PublicKey) (v1 : alloc.vec.Vec (Array Std.U32 256#usize))
  (a1 : Array Std.U8 64#usize) (a2 : Array Std.U8 64#usize)
  (a3 : Array Std.U8 64#usize) (v2 : alloc.vec.Vec Std.U8)
  (v3 : alloc.vec.Vec Std.U64) (v4 : alloc.vec.Vec (Array Std.I32 256#usize))
  (t : all_live.steer.Table) (s : gauss.Shape) (s1 : gauss.Shape)
  (a4 : Array Std.U64 64#usize) (i : Std.U16) (held : Slice Std.U64)
  (seeds : Slice Std.U8) (every : gauss.Shape)
  (out : alloc.vec.Vec (Std.U64 × (wipe.Wiped (alloc.vec.Vec (Array Std.I32
  256#usize))))) (drawn : Bool) (all : alloc.vec.Vec Std.U64) :
  Result ((alloc.vec.Vec (Std.U64 × (wipe.Wiped (alloc.vec.Vec (Array Std.I32
    256#usize))))) × Bool)
  := do
  loop
    (fun (iter1, out1, drawn1) => party.noises_loop.body r a v pk v1 a1 a2 a3
      v2 v3 v4 t s s1 a4 i held seeds every all iter1 out1 drawn1)
    (iter, out, drawn)

/-- [rime_wider::party::noises]:
    Source: 'rime-wider/src/party.rs' -/
def _root_.rime_wider.party.noises
  (g : group.Group) (i : Std.U16) (held : Slice Std.U64) (seeds : Slice Std.U8)
  :
  Result (core.result.Result (alloc.vec.Vec (Std.U64 × (wipe.Wiped
    (alloc.vec.Vec (Array Std.I32 256#usize))))) Abort)
  := do
  let every ← piece.noise_shape g.row
  let all ← family.groups g.row
  let i1 := alloc.vec.Vec.len all
  let (out, drawn) ←
    party.noises_loop { start := 0#usize, «end» := i1 } g.row g.gid g.pk 
      g.key g.fraction g.salt g.head g.origin g.digests g.holders g.low 
      g.steer g.nonce g.pad g.trials i held seeds every (alloc.vec.Vec.new
      (Std.U64 × (wipe.Wiped (alloc.vec.Vec (Array Std.I32 256#usize))))) true
      all
  if drawn
  then ok (core.result.Result.Ok out)
  else ok (core.result.Result.Err Abort.Nobody)

/-- [rime_wider::party::groups_of]: loop body 0:
    Source: 'rime-wider/src/party.rs' -/
@[rust_loop_body]
def _root_.rime_wider.party.groups_of_loop.body
  (noises : Slice (Std.U64 × (wipe.Wiped (alloc.vec.Vec (Array Std.I32
  256#usize))))) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some m =>
    let (i, _) ← Slice.index_usize noises m
    let out1 ← alloc.vec.Vec.push out i
    ok (cont (iter1, out1))

/-- [rime_wider::party::groups_of]: loop 0:
    Source: 'rime-wider/src/party.rs' -/
@[rust_loop]
def _root_.rime_wider.party.groups_of_loop
  (iter : core.ops.range.Range Std.Usize)
  (noises : Slice (Std.U64 × (wipe.Wiped (alloc.vec.Vec (Array Std.I32
  256#usize))))) (out : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => party.groups_of_loop.body noises iter1 out1)
    (iter, out)

/-- [rime_wider::party::groups_of]:
    Source: 'rime-wider/src/party.rs' -/
def _root_.rime_wider.party.groups_of
  (noises : Slice (Std.U64 × (wipe.Wiped (alloc.vec.Vec (Array Std.I32
  256#usize))))) :
  Result (alloc.vec.Vec Std.U64)
  := do
  let i := Slice.len noises
  let out := alloc.vec.Vec.with_capacity Std.U64 i
  let i1 := Slice.len noises
  party.groups_of_loop { start := 0#usize, «end» := i1 } noises out

/-- [rime_wider::party::residuals_of]:
    Source: 'rime-wider/src/party.rs' -/
def _root_.rime_wider.party.residuals_of
  (row : params.Row) (held : Slice Std.U64) (pieces : Slice Std.I32)
  (noises : Slice (Std.U64 × (wipe.Wiped (alloc.vec.Vec (Array Std.I32
  256#usize))))) :
  Result (wipe.Wiped (alloc.vec.Vec Std.I64))
  := do
  match row.estimates with
  | params.Estimates.Every _ _ =>
    wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      I64.Insts.ZeroizeDefaultIsZeroes)) (alloc.vec.Vec.new Std.I64)
  | params.Estimates.Family _ fixed =>
    let v ← party.groups_of noises
    let s := alloc.vec.Vec.deref v
    let weights ← posterior.of row held s fixed
    let s1 := alloc.vec.Vec.deref weights
    share.residuals held pieces noises s1

/-- [rime_wider::party::key_of]:
    Source: 'rime-wider/src/party.rs' -/
def _root_.rime_wider.party.key_of
  (i : Std.U16) (j : Std.U16) (held : Slice Std.U64) (seeds : Slice Std.U8) :
  Result (wipe.Wiped (Array Std.U8 32#usize))
  := do
  if j = i
  then hash.own_key i seeds
  else
    let i1 ← sets.one i
    let i2 ← sets.one j
    let i3 ← lift (i1 ||| i2)
    party.common_key i3 held seeds

/-- [rime_wider::party::keys_of]: loop body 0:
    Source: 'rime-wider/src/party.rs' -/
@[rust_loop_body]
def _root_.rime_wider.party.keys_of_loop.body
  (i : Std.U16) (held : Slice Std.U64) (seeds : Slice Std.U8)
  (iter : core.ops.range.Range Std.U16)
  (keys : alloc.vec.Vec (wipe.Wiped (Array Std.U8 32#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.U16) × (alloc.vec.Vec
    (wipe.Wiped (Array Std.U8 32#usize)))) (alloc.vec.Vec (wipe.Wiped (Array
    Std.U8 32#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU16 iter
  match o with
  | none => ok (done keys)
  | some j =>
    let w ← party.key_of i j held seeds
    let keys1 ← alloc.vec.Vec.push keys w
    ok (cont (iter1, keys1))

/-- [rime_wider::party::keys_of]: loop 0:
    Source: 'rime-wider/src/party.rs' -/
@[rust_loop]
def _root_.rime_wider.party.keys_of_loop
  (iter : core.ops.range.Range Std.U16) (i : Std.U16) (held : Slice Std.U64)
  (seeds : Slice Std.U8)
  (keys : alloc.vec.Vec (wipe.Wiped (Array Std.U8 32#usize))) :
  Result (alloc.vec.Vec (wipe.Wiped (Array Std.U8 32#usize)))
  := do
  loop
    (fun (iter1, keys1) => party.keys_of_loop.body i held seeds iter1 keys1)
    (iter, keys)

/-- [rime_wider::party::keys_of]:
    Source: 'rime-wider/src/party.rs' -/
def _root_.rime_wider.party.keys_of
  (n : Std.U16) (i : Std.U16) (held : Slice Std.U64) (seeds : Slice Std.U8) :
  Result (alloc.vec.Vec (wipe.Wiped (Array Std.U8 32#usize)))
  := do
  let i1 ← n + 1#u16
  party.keys_of_loop { start := 1#u16, «end» := i1 } i held seeds
    (alloc.vec.Vec.new (wipe.Wiped (Array Std.U8 32#usize)))

/-- [rime_wider::party::held_at]: loop body 0:
    Source: 'rime-wider/src/party.rs' -/
@[rust_loop_body]
def _root_.rime_wider.party.held_at_loop.body
  (holders : Slice Std.U64) (mine : Slice Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (held : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done held)
  | some m =>
    let i ← Slice.index_usize mine m
    let i1 ← Slice.index_usize holders i
    let held1 ← alloc.vec.Vec.push held i1
    ok (cont (iter1, held1))

/-- [rime_wider::party::held_at]: loop 0:
    Source: 'rime-wider/src/party.rs' -/
@[rust_loop]
def _root_.rime_wider.party.held_at_loop
  (iter : core.ops.range.Range Std.Usize) (holders : Slice Std.U64)
  (mine : Slice Std.Usize) (held : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, held1) => party.held_at_loop.body holders mine iter1 held1)
    (iter, held)

/-- [rime_wider::party::held_at]:
    Source: 'rime-wider/src/party.rs' -/
def _root_.rime_wider.party.held_at
  (holders : Slice Std.U64) (mine : Slice Std.Usize) :
  Result (alloc.vec.Vec Std.U64)
  := do
  let i := Slice.len mine
  party.held_at_loop { start := 0#usize, «end» := i } holders mine
    (alloc.vec.Vec.new Std.U64)

/-- [rime_wider::party::store]: loop body 0:
    Source: 'rime-wider/src/party.rs' -/
@[rust_loop_body]
def _root_.rime_wider.party.store_loop.body
  («at» : Std.Usize) (x : Slice (Array Std.I32 256#usize))
  (iter : core.ops.range.Range Std.Usize) (pieces : Slice Std.I32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.I32))
    (Slice Std.I32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done pieces)
  | some l =>
    let i ← 256#usize * l
    let i1 ← «at» + i
    let i2 ← l + 1#usize
    let i3 ← 256#usize * i2
    let i4 ← «at» + i3
    let (s, index_mut_back) ←
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeUsizeSlice Std.I32) pieces
        { start := i1, «end» := i4 }
    let a ← Slice.index_usize x l
    let s1 ← lift (Array.to_slice a)
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyI32 s s1
    let pieces1 := index_mut_back s2
    ok (cont (iter1, pieces1))

/-- [rime_wider::party::store]: loop 0:
    Source: 'rime-wider/src/party.rs' -/
@[rust_loop]
def _root_.rime_wider.party.store_loop
  (iter : core.ops.range.Range Std.Usize) (pieces : Slice Std.I32)
  («at» : Std.Usize) (x : Slice (Array Std.I32 256#usize)) :
  Result (Slice Std.I32)
  := do
  loop
    (fun (iter1, pieces1) => party.store_loop.body «at» x iter1 pieces1)
    (iter, pieces)

/-- [rime_wider::party::store]:
    Source: 'rime-wider/src/party.rs' -/
def _root_.rime_wider.party.store
  (pieces : Slice Std.I32) («at» : Std.Usize)
  (x : Slice (Array Std.I32 256#usize)) :
  Result (Slice Std.I32)
  := do
  let i ← params.L + params.K
  party.store_loop { start := 0#usize, «end» := i } pieces «at» x

/-- [rime_wider::party::pieces_of]: loop body 0:
    Source: 'rime-wider/src/party.rs' -/
@[rust_loop_body]
def _root_.rime_wider.party.pieces_of_loop.body
  (a : Array Std.U8 64#usize) (mine : Slice Std.Usize) (seeds : Slice Std.U8)
  (shape : gauss.Shape) (iter : core.ops.range.Range Std.Usize) (drawn : Bool)
  (pieces : wipe.Wiped (alloc.vec.Vec Std.I32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool × (wipe.Wiped
    (alloc.vec.Vec Std.I32))) ((wipe.Wiped (alloc.vec.Vec Std.I32)) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (pieces, drawn))
  | some m =>
    let i ← 32#usize * m
    let i1 ← 32#usize * m
    let i2 ← i1 + 32#usize
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) seeds { start := i, «end» := i2 }
    let i3 ← Slice.index_usize mine m
    let (x, good) ← piece.piece shape s a i3
    let b ← ct.open core.core.marker.CopyBool good
    let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut pieces)
    let i4 ← share.SIZE
    let i5 ← i4 * m
    let s2 := alloc.vec.Vec.deref x
    let s3 ← party.store s1 i5 s2
    let v := deref_mut_back s3
    ok (cont (iter1, drawn && b, v))

/-- [rime_wider::party::pieces_of]: loop 0:
    Source: 'rime-wider/src/party.rs' -/
@[rust_loop]
def _root_.rime_wider.party.pieces_of_loop
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U8 64#usize)
  (mine : Slice Std.Usize) (seeds : Slice Std.U8) (shape : gauss.Shape)
  (drawn : Bool) (pieces : wipe.Wiped (alloc.vec.Vec Std.I32)) :
  Result ((wipe.Wiped (alloc.vec.Vec Std.I32)) × Bool)
  := do
  loop
    (fun (iter1, drawn1, pieces1) => party.pieces_of_loop.body a mine seeds
      shape iter1 drawn1 pieces1)
    (iter, drawn, pieces)

/-- [rime_wider::party::pieces_of]:
    Source: 'rime-wider/src/party.rs' -/
def _root_.rime_wider.party.pieces_of
  (g : group.Group) (mine : Slice Std.Usize) (seeds : Slice Std.U8) :
  Result ((wipe.Wiped (alloc.vec.Vec Std.I32)) × Bool)
  := do
  let shape ← piece.piece_shape g.row
  let i := Slice.len mine
  let i1 ← share.SIZE
  let i2 ← i1 * i
  let v ← alloc.vec.from_elem core.clone.CloneI32 0#i32 i2
  let pieces ←
    wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      I32.Insts.ZeroizeDefaultIsZeroes)) v
  let i3 := Slice.len mine
  party.pieces_of_loop { start := 0#usize, «end» := i3 } g.salt mine seeds
    shape true pieces

/-- [rime_wider::party::{rime_wider::party::Signer}::unchecked]:
    Source: 'rime-wider/src/party.rs' -/
def _root_.rime_wider.party.Signer.unchecked
  (g : group.Group) (i : Std.U16) (seeds : Slice Std.U8) :
  Result (core.result.Result party.Signer Abort)
  := do
  let s := alloc.vec.Vec.deref g.holders
  let i1 ← sets.one i
  let mine ← sets.holding s i1
  let i2 := Slice.len seeds
  let i3 := alloc.vec.Vec.len mine
  let i4 ← 32#usize * i3
  if i2 != i4
  then ok (core.result.Result.Err Abort.Malformed)
  else
    let s1 := alloc.vec.Vec.deref g.holders
    let s2 := alloc.vec.Vec.deref mine
    let held ← party.held_at s1 s2
    let s3 := alloc.vec.Vec.deref mine
    let (pieces, drawn) ← party.pieces_of g s3 seeds
    let s4 := alloc.vec.Vec.deref held
    let r ← party.noises g i s4 seeds
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let s5 := alloc.vec.Vec.deref held
      let keys ← party.keys_of g.row.n i s5 seeds
      if drawn
      then
        let s6 := alloc.vec.Vec.deref held
        let s7 := alloc.vec.Vec.deref pieces
        let s8 := alloc.vec.Vec.deref val
        let residuals ← party.residuals_of g.row s6 s7 s8
        ok (core.result.Result.Ok
          {
            g,
            i,
            held,
            pieces := pieces,
            fixed := none,
            «only» := none,
            noises := val,
            residuals,
            keys
          })
      else ok (core.result.Result.Err Abort.Nobody)
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        party.Signer (core.convert.FromSame Abort) residual

/-- [rime_wider::party::{rime_wider::party::Signer}::assemble]:
    Source: 'rime-wider/src/party.rs' -/
def _root_.rime_wider.party.Signer.assemble
  (g : group.Group) (i : Std.U16) (seeds : Slice Std.U8) :
  Result (core.result.Result party.Signer Abort)
  := do
  let r ← party.Signer.unchecked g i seeds
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let b ← party.Signer.checked val
    if b
    then ok (core.result.Result.Ok val)
    else ok (core.result.Result.Err Abort.Check)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      party.Signer (core.convert.FromSame Abort) residual

/-- [rime_wider::party::half]:
    Source: 'rime-wider/src/party.rs' -/
def _root_.rime_wider.party.half (b : Slice Std.U8) («at» : Std.Usize) : Result Std.U64 := do
  let i ← Slice.index_usize b «at»
  let i1 ← lift (core.convert.num.FromU64U8.from i)
  let i2 ← «at» + 1#usize
  let i3 ← Slice.index_usize b i2
  let i4 ← lift (core.convert.num.FromU64U8.from i3)
  let i5 ← i4 <<< 8#i32
  let i6 ← lift (i1 ||| i5)
  let i7 ← «at» + 2#usize
  let i8 ← Slice.index_usize b i7
  let i9 ← lift (core.convert.num.FromU64U8.from i8)
  let i10 ← i9 <<< 16#i32
  let low ← lift (i6 ||| i10)
  let i11 ← «at» + 3#usize
  let i12 ← Slice.index_usize b i11
  let i13 ← lift (core.convert.num.FromU64U8.from i12)
  let i14 ← i13 <<< 24#i32
  let i15 ← lift (low ||| i14)
  let i16 ← «at» + 4#usize
  let i17 ← Slice.index_usize b i16
  let i18 ← lift (core.convert.num.FromU64U8.from i17)
  let i19 ← i18 <<< 32#i32
  ok (i15 ||| i19)

/-- [rime_wider::party::HIGH]
    Source: 'rime-wider/src/party.rs' -/
@[global_simps, irreducible]
def _root_.rime_wider.party.HIGH : Result Std.U64 := do let i ← 1#u64 <<< 40#i32
                                                        i % 8380417#u64

/-- [rime_wider::party::add_mask]: loop body 0:
    Source: 'rime-wider/src/party.rs' -/
@[rust_loop_body]
def _root_.rime_wider.party.add_mask_loop.body
  (bytes : Slice Std.U8) (up : Bool) (iter : core.ops.range.Range Std.Usize)
  (z : Slice (Array Std.U32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.U32
    256#usize))) (Slice (Array Std.U32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done z)
  | some p =>
    let i ← 10#usize * p
    let i1 ← i + 5#usize
    let i2 ← party.half bytes i1
    let i3 ← mldsa.ring.reduce i2
    let high ← lift (core.convert.num.FromU64U32.from i3)
    let i4 ← 10#usize * p
    let i5 ← party.half bytes i4
    let i6 ← party.HIGH
    let i7 ← lift (core.num.U64.wrapping_mul high i6)
    let i8 ← lift (core.num.U64.wrapping_add i5 i7)
    let m ← mldsa.ring.reduce i8
    let i9 ← p / 256#usize
    let i10 ← p % 256#usize
    let a ← Slice.index_usize z i9
    let x ← Array.index_usize a i10
    let i11 ← if up
              then mldsa.ring.add x m
              else mldsa.ring.sub x m
    let i12 ← p / 256#usize
    let i13 ← p % 256#usize
    let (a1, index_mut_back) ← Slice.index_mut_usize z i12
    let a2 ← Array.update a1 i13 i11
    let s := index_mut_back a2
    ok (cont (iter1, s))

/-- [rime_wider::party::add_mask]: loop 0:
    Source: 'rime-wider/src/party.rs' -/
@[rust_loop]
def _root_.rime_wider.party.add_mask_loop
  (iter : core.ops.range.Range Std.Usize) (bytes : Slice Std.U8) (up : Bool)
  (z : Slice (Array Std.U32 256#usize)) :
  Result (Slice (Array Std.U32 256#usize))
  := do
  loop
    (fun (iter1, z1) => party.add_mask_loop.body bytes up iter1 z1)
    (iter, z)

/-- [rime_wider::party::add_mask]:
    Source: 'rime-wider/src/party.rs' -/
def _root_.rime_wider.party.add_mask
  (bytes : Slice Std.U8) (up : Bool) (z : Slice (Array Std.U32 256#usize)) :
  Result (Slice (Array Std.U32 256#usize))
  := do
  let i := Slice.len z
  let i1 ← 256#usize * i
  party.add_mask_loop { start := 0#usize, «end» := i1 } bytes up z

/-- [rime_wider::party::{rime_wider::party::Revealed}::session]:
    Source: 'rime-wider/src/party.rs' -/
def _root_.rime_wider.party.Revealed.impl.session
  (self : party.Revealed) : Result (Array Std.U8 64#usize) := do
  ok self.session

/-- [rime_wider::party::{rime_wider::party::Signer}::owns]:
    Source: 'rime-wider/src/party.rs' -/
def _root_.rime_wider.party.Signer.owns
  (self : party.Signer) (o : party.Owner) :
  Result (core.result.Result Unit Abort)
  := do
  let s ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) o.gid ()
  let s1 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) self.g.gid ()
  let b ← core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 s s1
  if b
  then
    if o.i = self.i
    then ok (core.result.Result.Ok ())
    else ok (core.result.Result.Err Abort.Refused)
  else ok (core.result.Result.Err Abort.Refused)

/-- [rime_wider::party::{rime_wider::party::Signer}::key]:
    Source: 'rime-wider/src/party.rs' -/
def _root_.rime_wider.party.Signer.key
  (self : party.Signer) (j : Std.U16) : Result (Array Std.U8 32#usize) := do
  let i ← j - 1#u16
  let i1 ← lift (core.convert.num.FromUsizeU16.from i)
  alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (wipe.Wiped (Array
    Std.U8 32#usize))) self.keys i1

/-- [rime_wider::party::attempt]: loop body 0:
    Source: 'rime-wider/src/party.rs' -/
@[rust_loop_body]
def _root_.rime_wider.party.attempt_loop0.body
  (iter : core.ops.range.Range Std.Usize)
  (y : wipe.Wiped (alloc.vec.Vec (Array Std.I32 256#usize)))
  (lifted : wipe.Wiped (alloc.vec.Vec (Array Std.U32 256#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (wipe.Wiped
    (alloc.vec.Vec (Array Std.I32 256#usize))) × (wipe.Wiped (alloc.vec.Vec
    (Array Std.U32 256#usize)))) ((wipe.Wiped (alloc.vec.Vec (Array Std.I32
    256#usize))) × (wipe.Wiped (alloc.vec.Vec (Array Std.U32 256#usize)))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (y, lifted))
  | some l =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.I32
        256#usize)) y l
    let a1 ← mldsa.ring.lifted a
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U32 256#usize)) lifted l
    let v := index_mut_back a1
    ok (cont (iter1, y, v))

/-- [rime_wider::party::attempt]: loop 0:
    Source: 'rime-wider/src/party.rs' -/
@[rust_loop]
def _root_.rime_wider.party.attempt_loop0
  (iter : core.ops.range.Range Std.Usize)
  (y : wipe.Wiped (alloc.vec.Vec (Array Std.I32 256#usize)))
  (lifted : wipe.Wiped (alloc.vec.Vec (Array Std.U32 256#usize))) :
  Result ((wipe.Wiped (alloc.vec.Vec (Array Std.I32 256#usize))) × (wipe.Wiped
    (alloc.vec.Vec (Array Std.U32 256#usize))))
  := do
  loop
    (fun (iter1, y1, lifted1) => party.attempt_loop0.body iter1 y1 lifted1)
    (iter, y, lifted)

/-- [rime_wider::party::attempt]: loop body 1:
    Source: 'rime-wider/src/party.rs' -/
@[rust_loop_body]
def _root_.rime_wider.party.attempt_loop1.body
  (r : params.Row) (iter : core.ops.range.Range Std.Usize)
  (w : wipe.Wiped (alloc.vec.Vec (Array Std.U32 256#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (wipe.Wiped
    (alloc.vec.Vec (Array Std.U32 256#usize)))) (params.Row × (wipe.Wiped
    (alloc.vec.Vec (Array Std.U32 256#usize)))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (r, w))
  | some l =>
    let (a, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U32 256#usize)) w l
    let a1 ← padded.high r.bits a
    let v := index_mut_back a1
    ok (cont (iter1, v))

/-- [rime_wider::party::attempt]: loop 1:
    Source: 'rime-wider/src/party.rs' -/
@[rust_loop]
def _root_.rime_wider.party.attempt_loop1
  (iter : core.ops.range.Range Std.Usize) (r : params.Row)
  (w : wipe.Wiped (alloc.vec.Vec (Array Std.U32 256#usize))) :
  Result (params.Row × (wipe.Wiped (alloc.vec.Vec (Array Std.U32 256#usize))))
  := do
  loop
    (fun (iter1, w1) => party.attempt_loop1.body r iter1 w1)
    (iter, w)

/-- [rime_wider::party::attempt]:
    Source: 'rime-wider/src/party.rs' -/
def _root_.rime_wider.party.attempt
  (g : group.Group) (token : Array Std.U8 64#usize) (k : Std.Usize)
  (cells : Slice (Array Std.U32 256#usize)) :
  Result (((wipe.Wiped (alloc.vec.Vec (Array Std.I32 256#usize))) × Bool) ×
    (Slice (Array Std.U32 256#usize)))
  := do
  let i ← lift (UScalar.cast .U16 k)
  let i1 ← gauss.Shape.blocks g.nonce
  let w ← hash.nonce token i i1
  let s := alloc.vec.Vec.deref w
  let (y, fine) ← piece.draw g.nonce s
  let a := Array.repeat 256#usize 0#u32
  let i2 ← params.L + params.K
  let v ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneU32) a
      i2
  let lifted ←
    wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes))) v
  let i3 ← params.L + params.K
  let (y1, lifted1) ←
    party.attempt_loop0 { start := 0#usize, «end» := i3 } y lifted
  let s1 := alloc.vec.Vec.deref lifted1
  let w1 ← piece.image g.key.a s1
  let (r, w2) ←
    party.attempt_loop1 { start := 0#usize, «end» := params.K } g.row w1
  let s2 := alloc.vec.Vec.deref w2
  let cells1 ← padded.add s2 r.bits cells
  ok ((y1, fine), cells1)

/-- [rime_wider::party::{rime_wider::party::Signer}::commit]: loop body 0:
    Source: 'rime-wider/src/party.rs' -/
@[rust_loop_body]
def _root_.rime_wider.party.Signer.commit_loop.body
  (row : params.Row) (a : Array Std.U8 64#usize) (v : alloc.vec.Vec Std.U8)
  (pk : mldsa.verify.PublicKey) (v1 : alloc.vec.Vec (Array Std.U32 256#usize))
  (a1 : Array Std.U8 64#usize) (a2 : Array Std.U8 64#usize)
  (a3 : Array Std.U8 64#usize) (v2 : alloc.vec.Vec Std.U8)
  (v3 : alloc.vec.Vec Std.U64) (v4 : alloc.vec.Vec (Array Std.I32 256#usize))
  (t : all_live.steer.Table) (s : gauss.Shape) (s1 : gauss.Shape)
  (a4 : Array Std.U64 64#usize) (a5 : Array Std.U8 64#usize)
  (iter : core.ops.range.Range Std.Usize)
  (cells : wipe.Wiped (alloc.vec.Vec (Array Std.U32 256#usize)))
  (nonces : alloc.vec.Vec (wipe.Wiped (alloc.vec.Vec (Array Std.I32
  256#usize)))) (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (wipe.Wiped
    (alloc.vec.Vec (Array Std.U32 256#usize))) × (alloc.vec.Vec (wipe.Wiped
    (alloc.vec.Vec (Array Std.I32 256#usize)))) × Bool) ((wipe.Wiped
    (alloc.vec.Vec (Array Std.U32 256#usize))) × (alloc.vec.Vec (wipe.Wiped
    (alloc.vec.Vec (Array Std.I32 256#usize)))) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (cells, nonces, good))
  | some k =>
    let i ← params.K * k
    let i1 ← k + 1#usize
    let i2 ← params.K * i1
    let (s2, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
        (Array Std.U32 256#usize)) cells { start := i, «end» := i2 }
    let ((y, fine), s3) ←
      party.attempt
        {
          row,
          gid := a,
          pk := v,
          key := pk,
          fraction := v1,
          salt := a1,
          head := a2,
          origin := a3,
          digests := v2,
          holders := v3,
          low := v4,
          steer := t,
          nonce := s,
          pad := s1,
          trials := a4
        } a5 k s2
    let nonces1 ← alloc.vec.Vec.push nonces y
    let v5 := index_mut_back s3
    ok (cont (iter1, v5, nonces1, good && fine))

/-- [rime_wider::party::{rime_wider::party::Signer}::commit]: loop 0:
    Source: 'rime-wider/src/party.rs' -/
@[rust_loop]
def _root_.rime_wider.party.Signer.commit_loop
  (iter : core.ops.range.Range Std.Usize) (row : params.Row)
  (a : Array Std.U8 64#usize) (v : alloc.vec.Vec Std.U8)
  (pk : mldsa.verify.PublicKey) (v1 : alloc.vec.Vec (Array Std.U32 256#usize))
  (a1 : Array Std.U8 64#usize) (a2 : Array Std.U8 64#usize)
  (a3 : Array Std.U8 64#usize) (v2 : alloc.vec.Vec Std.U8)
  (v3 : alloc.vec.Vec Std.U64) (v4 : alloc.vec.Vec (Array Std.I32 256#usize))
  (t : all_live.steer.Table) (s : gauss.Shape) (s1 : gauss.Shape)
  (a4 : Array Std.U64 64#usize) (a5 : Array Std.U8 64#usize)
  (cells : wipe.Wiped (alloc.vec.Vec (Array Std.U32 256#usize)))
  (nonces : alloc.vec.Vec (wipe.Wiped (alloc.vec.Vec (Array Std.I32
  256#usize)))) (good : Bool) :
  Result ((wipe.Wiped (alloc.vec.Vec (Array Std.U32 256#usize))) ×
    (alloc.vec.Vec (wipe.Wiped (alloc.vec.Vec (Array Std.I32 256#usize)))) ×
    Bool)
  := do
  loop
    (fun (iter1, cells1, nonces1, good1) => party.Signer.commit_loop.body row a
      v pk v1 a1 a2 a3 v2 v3 v4 t s s1 a4 a5 iter1 cells1 nonces1 good1)
    (iter, cells, nonces, good)

/-- [rime_wider::party::{rime_wider::party::Signer}::commit]:
    Source: 'rime-wider/src/party.rs' -/
def _root_.rime_wider.party.Signer.commit
  (self : party.Signer) (fresh : Array Std.U8 48#usize) :
  Result (core.result.Result (party.Committed × (alloc.vec.Vec Std.U8)) Abort)
  := do
  let (t, b) ←
    match self.g.row.test with
    | params.Test.Matched _ _ _ _ => ok (self.g.row.test, false)
    | params.Test.Own _ _ _ _ _ => ok (self.g.row.test, false)
    | params.Test.None => ok (params.Test.None, true)
  if b
  then ok (core.result.Result.Err Abort.Refused)
  else
    let a ← party.Signer.key self self.i
    let token ← hash.token self.g.gid self.i a fresh
    let seed ← hash.seed token
    let s ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U8)) seed ()
    let i ← params.Row.padded_len { self.g.row with test := t }
    let pads ←
      hash.commit_pad self.g.gid self.i s 0#usize self.g.row.attempts i
    let s1 := alloc.vec.Vec.deref pads
    let i1 ← params.K * self.g.row.attempts
    let v ← pack.take s1 self.g.row.bits i1
    let cells ←
      wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes))) v
    let (cells1, nonces, good) ←
      party.Signer.commit_loop
        { start := 0#usize, «end» := self.g.row.attempts } self.g.row
        self.g.gid self.g.pk self.g.key self.g.fraction self.g.salt self.g.head
        self.g.origin self.g.digests self.g.holders self.g.low self.g.steer
        self.g.nonce self.g.pad self.g.trials token cells (alloc.vec.Vec.new
        (wipe.Wiped (alloc.vec.Vec (Array Std.I32 256#usize)))) true
    let b1 ← ct.open core.core.marker.CopyBool good
    if b1
    then
      let s2 ←
        core.array.Array.index (core.ops.index.IndexSlice
          (core.slice.index.SliceIndexRangeFullSlice Std.U8)) seed ()
      let a1 ← hash.commit self.g.gid self.i s2
      let digest ←
        ct.open (Array.Insts.CoreMarkerCopy 64#usize core.marker.CopyU8) a1
      let i2 ← params.Row.padded_len { self.g.row with test := t }
      let i3 ← self.g.row.attempts * i2
      let i4 ← 64#usize + i3
      let out ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i4
      let (s3, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice
          Std.U8) out { «end» := 64#usize }
      let s4 ← lift (Array.to_slice digest)
      let s5 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s3 s4
      let s6 := alloc.vec.Vec.deref cells1
      let out1 := index_mut_back s5
      let (s7, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out1)
      let s8 ← pack.put s6 self.g.row.bits s7 64#usize
      let out2 := deref_mut_back s8
      ok (core.result.Result.Ok
        ({
           owner := { gid := self.g.gid, i := self.i },
           token := token,
           nonces,
           seed := seed,
           digest
         }, out2))
    else ok (core.result.Result.Err Abort.Nobody)

/-- [rime_wider::party::{rime_wider::party::Signer}::party]:
    Source: 'rime-wider/src/party.rs' -/
def _root_.rime_wider.party.Signer.party (self : party.Signer) : Result Std.U16 := do
  ok self.i

/-- [rime_wider::party::{rime_wider::party::Signer}::group]:
    Source: 'rime-wider/src/party.rs' -/
def _root_.rime_wider.party.Signer.group (self : party.Signer) : Result group.Group := do
  ok self.g

/-- [rime_wider::party::{rime_wider::party::Signer}::serves]:
    Source: 'rime-wider/src/party.rs' -/
def _root_.rime_wider.party.Signer.serves (self : party.Signer) (s : Std.U64) : Result Bool := do
  match self.only with
  | none => ok true
  | some «only» => let s1 := alloc.vec.Vec.deref «only»
                   lists.listed s1 s

/-- [rime_wider::party::signer_set]:
    Source: 'rime-wider/src/party.rs' -/
def _root_.rime_wider.party.signer_set
  (g : group.Group) (i : Std.U16) (bytes : Slice Std.U8) :
  Result (Option (Std.U64 × (alloc.vec.Vec Std.U16)))
  := do
  let word := Array.repeat 8#usize 0#u8
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut word)
  let s1 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s bytes
  let word1 := to_slice_mut_back s1
  let s2 ← lift (core.num.U64.from_le_bytes word1)
  let b ← sets.quorum g.row.t g.row.n s2 i
  if b
  then let v ← sets.members s2
       ok (some (s2, v))
  else ok none

/-- [rime_wider::party::{rime_wider::party::Signer}::reveal]:
    Source: 'rime-wider/src/party.rs' -/
def _root_.rime_wider.party.Signer.reveal
  (self : party.Signer) (c : party.Committed) (request : Slice Std.U8)
  (ctx : Slice Std.U8) (msg : Slice Std.U8) :
  Result (core.result.Result (party.Revealed × (alloc.vec.Vec Std.U8)) Abort)
  := do
  let r ← party.Signer.owns self c.owner
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let r1 ← pack.Reader.new Abort.Malformed
    let (r2, r3) ← pack.Reader.take r1 request 8#usize
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r2
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let o ← party.signer_set self.g self.i val
      match o with
      | none => ok (core.result.Result.Err Abort.Refused)
      | some x =>
        let (set, signers) := x
        let b ← party.Signer.serves self set
        if b
        then
          let i := alloc.vec.Vec.len signers
          let i1 ← 64#usize * i
          let (r4, r5) ← pack.Reader.take r3 request i1
          let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r4
          match cf2 with
          | core.ops.control_flow.ControlFlow.Continue val1 =>
            let digests ← alloc.slice.Slice.to_vec core.clone.CloneU8 val1
            let i2 ← params.Row.padded_len self.g.row
            let i3 ← self.g.row.attempts * i2
            let (r6, r7) ← pack.Reader.take r5 request i3
            let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r6
            match cf3 with
            | core.ops.control_flow.ControlFlow.Continue val2 =>
              let sum ← alloc.slice.Slice.to_vec core.clone.CloneU8 val2
              let r8 ← pack.Reader.done r7 request
              let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r8
              match cf4 with
              | core.ops.control_flow.ControlFlow.Continue _ =>
                let i4 ← sets.place set self.i
                let «at» ← 64#usize * i4
                let i5 ← «at» + 64#usize
                let s ←
                  alloc.vec.Vec.index
                    (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) digests
                    { start := «at», «end» := i5 }
                let s1 ←
                  core.array.Array.index (core.ops.index.IndexSlice
                    (core.slice.index.SliceIndexRangeFullSlice Std.U8))
                    c.digest ()
                let b1 ←
                  core.cmp.PartialEq.ne.trait_default
                    (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8) s
                    s1
                if b1
                then ok (core.result.Result.Err Abort.Coordinator)
                else
                  let r9 ← group.Group.mu self.g ctx msg
                  let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r9
                  match cf5 with
                  | core.ops.control_flow.ControlFlow.Continue val3 =>
                    let s2 := alloc.vec.Vec.deref digests
                    let s3 := alloc.vec.Vec.deref sum
                    let session ← hash.session self.g.gid val3 set s2 s3
                    let a := c.seed
                    let s4 ← lift (Array.to_slice a)
                    let seed ← alloc.slice.Slice.to_vec core.clone.CloneU8 s4
                    ok (core.result.Result.Ok
                      ({ c, signers, set, mu := val3, session, digests, sum },
                      seed))
                  | core.ops.control_flow.ControlFlow.Break residual =>
                    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                      (party.Revealed × (alloc.vec.Vec Std.U8))
                      (core.convert.FromSame Abort) residual
              | core.ops.control_flow.ControlFlow.Break residual =>
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  (party.Revealed × (alloc.vec.Vec Std.U8))
                  (core.convert.FromSame Abort) residual
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                (party.Revealed × (alloc.vec.Vec Std.U8))
                (core.convert.FromSame Abort) residual
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (party.Revealed × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
              Abort) residual
        else ok (core.result.Result.Err Abort.Refused)
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (party.Revealed × (alloc.vec.Vec Std.U8)) (core.convert.FromSame Abort)
        residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (party.Revealed × (alloc.vec.Vec Std.U8)) (core.convert.FromSame Abort)
      residual

/-- [rime_wider::party::{rime_wider::party::Committed}::digest]:
    Source: 'rime-wider/src/party.rs' -/
def _root_.rime_wider.party.Committed.impl.digest
  (self : party.Committed) : Result (Array Std.U8 64#usize) := do
  ok self.digest

/-- [rime_wider::party::{rime_wider::party::Committed}::owner]:
    Source: 'rime-wider/src/party.rs' -/
def _root_.rime_wider.party.Committed.impl.owner
  (self : party.Committed) : Result party.Owner := do
  ok self.owner

/-- [rime_wider::party::first_part_mod_q]:
    Source: 'rime-wider/src/party.rs' -/
def _root_.rime_wider.party.first_part_mod_q
  (g : group.Group) (x : alloc.vec.Vec (Array Std.I64 256#usize)) :
  Result (wipe.Wiped (alloc.vec.Vec (Array Std.U32 256#usize)))
  := do
  let i ← share.scale g.row
  let i1 ← lift (IScalar.hcast .U32 i)
  let i2 ← mldsa.ring.Q - 2#u32
  let inverse ← group.power i1 i2
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice (Array
      Std.I64 256#usize)) x { «end» := params.L }
  let v ←
    alloc.slice.Slice.to_vec (core.clone.CloneArray 256#usize
      core.clone.CloneI64) s
  let first ←
    wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
      I64.Insts.ZeroizeDefaultIsZeroes))) v
  let out ← piece.reduce first
  let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out)
  let s2 ← piece.scale_by s1 inverse
  let v1 := deref_mut_back s2
  ok v1

/-- [rime_wider::party::{rime_wider::party::Signer}::test]:
    Source: 'rime-wider/src/party.rs' -/
def _root_.rime_wider.party.Signer.test
  (self : party.Signer) (y : alloc.vec.Vec (Array Std.I32 256#usize))
  (c : Array Std.U32 256#usize)
  (rest : alloc.vec.Vec (Array Std.I64 256#usize)) (pad : Std.I64)
  (coin : Slice Std.U8) :
  Result Std.U8
  := do
  match self.g.row.test with
  | params.Test.Matched _ _ _ _ =>
    let v ← piece.shift c rest
    let i ← accept.weighed y v
    let i1 ← accept.weighed_self v
    let entry ← accept.entry self.g.row i i1 pad
    let w ← wipe.cut 8#usize coin 0#usize
    let i2 ← lift (core.num.U64.from_le_bytes w)
    let i3 ← accept.accept entry i2
    ct.open core.marker.CopyU8 i3
  | params.Test.Own ln_mz _ _ _ _ =>
    let i ← share.scale self.g.row
    let den ← lift (IScalar.hcast .U64 i)
    own.accept den ln_mz self.g.trials y c rest coin
  | params.Test.None => ok 0#u8

/-- [rime_wider::party::value]:
    Source: 'rime-wider/src/party.rs' -/
def _root_.rime_wider.party.value
  (v : Slice (Array Std.I32 256#usize)) (p : Std.Usize) : Result Std.I32 := do
  let i ← p / 256#usize
  let i1 ← p % 256#usize
  let a ← Slice.index_usize v i
  Array.index_usize a i1

/-- [rime_wider::party::pad_of]: loop body 0:
    Source: 'rime-wider/src/party.rs' -/
@[rust_loop_body]
def _root_.rime_wider.party.pad_of_loop.body
  (pads : Slice (Array Std.I32 256#usize)) (k : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (draws : Array Std.I32 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I32
    4#usize)) (Array Std.I32 4#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done draws)
  | some d =>
    let i ← accept.PAD_DRAWS * k
    let i1 ← i + d
    let i2 ← party.value pads i1
    let a ← Array.update draws d i2
    ok (cont (iter1, a))

/-- [rime_wider::party::pad_of]: loop 0:
    Source: 'rime-wider/src/party.rs' -/
@[rust_loop]
def _root_.rime_wider.party.pad_of_loop
  (iter : core.ops.range.Range Std.Usize)
  (pads : Slice (Array Std.I32 256#usize)) (k : Std.Usize)
  (draws : Array Std.I32 4#usize) :
  Result (Array Std.I32 4#usize)
  := do
  loop
    (fun (iter1, draws1) => party.pad_of_loop.body pads k iter1 draws1)
    (iter, draws)

/-- [rime_wider::party::pad_of]:
    Source: 'rime-wider/src/party.rs' -/
def _root_.rime_wider.party.pad_of
  (pads : Slice (Array Std.I32 256#usize)) (k : Std.Usize) :
  Result Std.I64
  := do
  let draws := Array.repeat 4#usize 0#i32
  let draws1 ←
    party.pad_of_loop { start := 0#usize, «end» := accept.PAD_DRAWS } pads k
      draws
  let s ← lift (Array.to_slice draws1)
  accept.pad s

/-- [rime_wider::party::coin_len]:
    Source: 'rime-wider/src/party.rs' -/
def _root_.rime_wider.party.coin_len (row : params.Row) : Result Std.Usize := do
  let b : Bool ←
    match row.test with
    | params.Test.Matched _ _ _ _ => ok true
    | params.Test.Own _ _ _ _ _ => ok false
    | params.Test.None => ok false
  if b
  then ok 8#usize
  else ok 512#usize

/-- [rime_wider::party::{rime_wider::party::Signer}::bits]: loop body 0:
    Source: 'rime-wider/src/party.rs' -/
@[rust_loop_body]
def _root_.rime_wider.party.Signer.bits_loop.body
  (r : params.Row) (a : Array Std.U8 64#usize) (v : alloc.vec.Vec Std.U8)
  (pk : mldsa.verify.PublicKey) (v1 : alloc.vec.Vec (Array Std.U32 256#usize))
  (a1 : Array Std.U8 64#usize) (a2 : Array Std.U8 64#usize)
  (a3 : Array Std.U8 64#usize) (v2 : alloc.vec.Vec Std.U8)
  (v3 : alloc.vec.Vec Std.U64) (v4 : alloc.vec.Vec (Array Std.I32 256#usize))
  (t : all_live.steer.Table) (s : gauss.Shape) (s1 : gauss.Shape)
  (a4 : Array Std.U64 64#usize) (i : Std.U16) (v5 : alloc.vec.Vec Std.U64)
  (w : wipe.Wiped (alloc.vec.Vec Std.I32))
  (o : Option (Std.U64 × (wipe.Wiped (alloc.vec.Vec (Array Std.I64 256#usize)))
  × (wipe.Wiped (alloc.vec.Vec (Array Std.I64 256#usize)))))
  (o1 : Option (alloc.vec.Vec Std.U64))
  (v6 : alloc.vec.Vec (Std.U64 × (wipe.Wiped (alloc.vec.Vec (Array Std.I32
  256#usize))))) (w1 : wipe.Wiped (alloc.vec.Vec Std.I64))
  (v7 : alloc.vec.Vec (wipe.Wiped (Array Std.U8 32#usize)))
  (nonces : Slice (wipe.Wiped (alloc.vec.Vec (Array Std.I32 256#usize))))
  (picks : Slice (Option all_live.steer.Pick))
  (rest : alloc.vec.Vec (Array Std.I64 256#usize))
  (pads : Slice (Array Std.I32 256#usize)) (coins : Slice Std.U8)
  (each : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (bits : wipe.Wiped (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (wipe.Wiped
    (alloc.vec.Vec Std.U8))) (wipe.Wiped (alloc.vec.Vec Std.U8)))
  := do
  let (o2, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o2 with
  | none => ok (done bits)
  | some k =>
    let o3 ← Slice.index_usize picks k
    match o3 with
    | none => ok (cont (iter1, bits))
    | some p =>
      let i1 ← each * k
      let i2 ← k + 1#usize
      let i3 ← each * i2
      let coin ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) coins
          { start := i1, «end» := i3 }
      let w2 ← Slice.index_usize nonces k
      let i4 ← party.pad_of pads k
      let i5 ←
        party.Signer.test
          {
            g :=
              {
                row := r,
                gid := a,
                pk := v,
                key := pk,
                fraction := v1,
                salt := a1,
                head := a2,
                origin := a3,
                digests := v2,
                holders := v3,
                low := v4,
                steer := t,
                nonce := s,
                pad := s1,
                trials := a4
              },
            i,
            held := v5,
            pieces := w,
            fixed := o,
            «only» := o1,
            noises := v6,
            residuals := w1,
            keys := v7
          } w2 p.c rest i4 coin
      let (_, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U8)
          bits k
      let v8 := index_mut_back i5
      ok (cont (iter1, v8))

/-- [rime_wider::party::{rime_wider::party::Signer}::bits]: loop 0:
    Source: 'rime-wider/src/party.rs' -/
@[rust_loop]
def _root_.rime_wider.party.Signer.bits_loop
  (iter : core.ops.range.Range Std.Usize) (r : params.Row)
  (a : Array Std.U8 64#usize) (v : alloc.vec.Vec Std.U8)
  (pk : mldsa.verify.PublicKey) (v1 : alloc.vec.Vec (Array Std.U32 256#usize))
  (a1 : Array Std.U8 64#usize) (a2 : Array Std.U8 64#usize)
  (a3 : Array Std.U8 64#usize) (v2 : alloc.vec.Vec Std.U8)
  (v3 : alloc.vec.Vec Std.U64) (v4 : alloc.vec.Vec (Array Std.I32 256#usize))
  (t : all_live.steer.Table) (s : gauss.Shape) (s1 : gauss.Shape)
  (a4 : Array Std.U64 64#usize) (i : Std.U16) (v5 : alloc.vec.Vec Std.U64)
  (w : wipe.Wiped (alloc.vec.Vec Std.I32))
  (o : Option (Std.U64 × (wipe.Wiped (alloc.vec.Vec (Array Std.I64 256#usize)))
  × (wipe.Wiped (alloc.vec.Vec (Array Std.I64 256#usize)))))
  (o1 : Option (alloc.vec.Vec Std.U64))
  (v6 : alloc.vec.Vec (Std.U64 × (wipe.Wiped (alloc.vec.Vec (Array Std.I32
  256#usize))))) (w1 : wipe.Wiped (alloc.vec.Vec Std.I64))
  (v7 : alloc.vec.Vec (wipe.Wiped (Array Std.U8 32#usize)))
  (nonces : Slice (wipe.Wiped (alloc.vec.Vec (Array Std.I32 256#usize))))
  (picks : Slice (Option all_live.steer.Pick))
  (rest : alloc.vec.Vec (Array Std.I64 256#usize))
  (pads : Slice (Array Std.I32 256#usize)) (coins : Slice Std.U8)
  (each : Std.Usize) (bits : wipe.Wiped (alloc.vec.Vec Std.U8)) :
  Result (wipe.Wiped (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, bits1) => party.Signer.bits_loop.body r a v pk v1 a1 a2 a3 v2
      v3 v4 t s s1 a4 i v5 w o o1 v6 w1 v7 nonces picks rest pads coins each
      iter1 bits1)
    (iter, bits)

/-- [rime_wider::party::{rime_wider::party::Signer}::bits]:
    Source: 'rime-wider/src/party.rs' -/
def _root_.rime_wider.party.Signer.bits
  (self : party.Signer)
  (nonces : Slice (wipe.Wiped (alloc.vec.Vec (Array Std.I32 256#usize))))
  (picks : Slice (Option all_live.steer.Pick))
  (rest : alloc.vec.Vec (Array Std.I64 256#usize))
  (pads : Slice (Array Std.I32 256#usize)) (coins : Slice Std.U8) :
  Result (wipe.Wiped (alloc.vec.Vec Std.U8))
  := do
  let each ← party.coin_len self.g.row
  let i := Slice.len picks
  let v ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i
  let bits ←
    wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) v
  let i1 := Slice.len picks
  party.Signer.bits_loop { start := 0#usize, «end» := i1 } self.g.row
    self.g.gid self.g.pk self.g.key self.g.fraction self.g.salt self.g.head
    self.g.origin self.g.digests self.g.holders self.g.low self.g.steer
    self.g.nonce self.g.pad self.g.trials self.i self.held self.pieces
    self.fixed self.only self.noises self.residuals self.keys nonces picks rest
    pads coins each bits

/-- [rime_wider::party::{rime_wider::party::Signer}::pads]: loop body 0:
    Source: 'rime-wider/src/party.rs' -/
@[rust_loop_body]
def _root_.rime_wider.party.Signer.pads_loop.body
  (s : gauss.Shape) (token : Array Std.U8 64#usize)
  (label : Array Std.U8 64#usize) (iter : core.ops.range.Range Std.Usize)
  (out : wipe.Wiped (alloc.vec.Vec (Array Std.I32 256#usize)))
  (spare : wipe.Wiped (alloc.vec.Vec (Array Std.I32 256#usize))) (good : Bool)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (wipe.Wiped
    (alloc.vec.Vec (Array Std.I32 256#usize))) × (wipe.Wiped (alloc.vec.Vec
    (Array Std.I32 256#usize))) × Bool) ((wipe.Wiped (alloc.vec.Vec (Array
    Std.I32 256#usize))) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, good))
  | some d =>
    let i ← lift (UScalar.cast .U16 d)
    let i1 ← gauss.Shape.blocks s
    let blocks ← hash.pad token label i i1
    let s1 := alloc.vec.Vec.deref blocks
    let i2 ← params.L * d
    let i3 ← d + 1#usize
    let i4 ← params.L * i3
    let (s2, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
        (Array Std.I32 256#usize)) out { start := i2, «end» := i4 }
    let (s3, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut spare)
    let (b, s4, s5) ← gauss.Shape.sample s s1 s2 s3
    let v := deref_mut_back s5
    let v1 := index_mut_back s4
    ok (cont (iter1, v1, v, good && b))

/-- [rime_wider::party::{rime_wider::party::Signer}::pads]: loop 0:
    Source: 'rime-wider/src/party.rs' -/
@[rust_loop]
def _root_.rime_wider.party.Signer.pads_loop
  (iter : core.ops.range.Range Std.Usize) (s : gauss.Shape)
  (token : Array Std.U8 64#usize) (label : Array Std.U8 64#usize)
  (out : wipe.Wiped (alloc.vec.Vec (Array Std.I32 256#usize)))
  (spare : wipe.Wiped (alloc.vec.Vec (Array Std.I32 256#usize))) (good : Bool)
  :
  Result ((wipe.Wiped (alloc.vec.Vec (Array Std.I32 256#usize))) × Bool)
  := do
  loop
    (fun (iter1, out1, spare1, good1) => party.Signer.pads_loop.body s token
      label iter1 out1 spare1 good1)
    (iter, out, spare, good)

/-- [rime_wider::party::{rime_wider::party::Signer}::pads]:
    Source: 'rime-wider/src/party.rs' -/
def _root_.rime_wider.party.Signer.pads
  (self : party.Signer) (token : Array Std.U8 64#usize)
  (label : Array Std.U8 64#usize) :
  Result ((wipe.Wiped (alloc.vec.Vec (Array Std.I32 256#usize))) × Bool)
  := do
  let i ← accept.PAD_DRAWS * self.g.row.attempts
  let i1 ← 256#usize * params.L
  let draws ← core.num.Usize.div_ceil i i1
  let a := Array.repeat 256#usize 0#i32
  let i2 ← params.L * draws
  let v ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneI32) a
      i2
  let out ←
    wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
      I32.Insts.ZeroizeDefaultIsZeroes))) v
  let a1 := Array.repeat 256#usize 0#i32
  let v1 ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneI32)
      a1 params.K
  let spare ←
    wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
      I32.Insts.ZeroizeDefaultIsZeroes))) v1
  party.Signer.pads_loop { start := 0#usize, «end» := draws } self.g.pad token
    label out spare true

/-- [rime_wider::party::{rime_wider::party::Signer}::share]:
    Source: 'rime-wider/src/party.rs' -/
def _root_.rime_wider.party.Signer.share
  (self : party.Signer) (s : Std.U64) :
  Result ((wipe.Wiped (alloc.vec.Vec (Array Std.I64 256#usize))) × (wipe.Wiped
    (alloc.vec.Vec (Array Std.I64 256#usize))))
  := do
  match self.fixed with
  | none =>
    let s1 := alloc.vec.Vec.deref self.held
    let v := self.pieces
    let s2 := alloc.vec.Vec.deref v
    let s3 := alloc.vec.Vec.deref self.noises
    let v1 := self.residuals
    let s4 := alloc.vec.Vec.deref v1
    share.share_and_rest self.g.row self.i s s1 s2 s3 s4
  | some t =>
    let (fixed, x, rest) := t
    massert (fixed = s)
    let v ←
      alloc.vec.CloneVec.clone (core.clone.CloneArray 256#usize
        core.clone.CloneI64) x
    let w ←
      wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
        I64.Insts.ZeroizeDefaultIsZeroes))) v
    let v1 ←
      alloc.vec.CloneVec.clone (core.clone.CloneArray 256#usize
        core.clone.CloneI64) rest
    let w1 ←
      wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
        I64.Insts.ZeroizeDefaultIsZeroes))) v1
    ok (w, w1)

/-- [rime_wider::party::picks_of]: loop body 0:
    Source: 'rime-wider/src/party.rs' -/
@[rust_loop_body]
def _root_.rime_wider.party.picks_of_loop.body
  (i : Std.U64) (t : all_live.steer.Table) (mu : Array Std.U8 64#usize)
  (w : Slice (Array Std.U32 256#usize)) (iter : core.ops.range.Range Std.Usize)
  (picks : alloc.vec.Vec (Option all_live.steer.Pick)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Option all_live.steer.Pick))) (alloc.vec.Vec (Option
    all_live.steer.Pick)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done picks)
  | some k =>
    let i1 ← params.K * k
    let i2 ← k + 1#usize
    let i3 ← params.K * i2
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        (Array Std.U32 256#usize)) w { start := i1, «end» := i3 }
    let o1 ← all_live.steer.steer t i mu s
    let picks1 ← alloc.vec.Vec.push picks o1
    ok (cont (iter1, picks1))

/-- [rime_wider::party::picks_of]: loop 0:
    Source: 'rime-wider/src/party.rs' -/
@[rust_loop]
def _root_.rime_wider.party.picks_of_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.U64)
  (t : all_live.steer.Table) (mu : Array Std.U8 64#usize)
  (w : Slice (Array Std.U32 256#usize))
  (picks : alloc.vec.Vec (Option all_live.steer.Pick)) :
  Result (alloc.vec.Vec (Option all_live.steer.Pick))
  := do
  loop
    (fun (iter1, picks1) => party.picks_of_loop.body i t mu w iter1 picks1)
    (iter, picks)

/-- [rime_wider::party::picks_of]:
    Source: 'rime-wider/src/party.rs' -/
@[reducible]
def _root_.rime_wider.party.picks_of
  (g : group.Group) (mu : Array Std.U8 64#usize)
  (w : Slice (Array Std.U32 256#usize)) :
  Result (alloc.vec.Vec (Option all_live.steer.Pick))
  := do
  party.picks_of_loop { start := 0#usize, «end» := g.row.attempts }
    g.row.hidden g.steer mu w (alloc.vec.Vec.new (Option all_live.steer.Pick))

/-- [rime_wider::party::hashes]: loop body 0:
    Source: 'rime-wider/src/party.rs' -/
@[rust_loop_body]
def _root_.rime_wider.party.hashes_loop.body
  (picks : Slice (Option all_live.steer.Pick))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let o1 ← Slice.index_usize picks k
    match o1 with
    | none => ok (cont (iter1, out))
    | some p =>
      let i ← 1#usize + params.HASH
      let «at» ← i * k
      let (_, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U8)
          out «at»
      let out1 := index_mut_back 1#u8
      let i1 ← «at» + 1#usize
      let i2 ← «at» + 1#usize
      let i3 ← i2 + params.HASH
      let (s, index_mut_back1) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
          Std.U8) out1 { start := i1, «end» := i3 }
      let s1 ← lift (Array.to_slice p.hash)
      let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
      let out2 := index_mut_back1 s2
      ok (cont (iter1, out2))

/-- [rime_wider::party::hashes]: loop 0:
    Source: 'rime-wider/src/party.rs' -/
@[rust_loop]
def _root_.rime_wider.party.hashes_loop
  (iter : core.ops.range.Range Std.Usize)
  (picks : Slice (Option all_live.steer.Pick)) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => party.hashes_loop.body picks iter1 out1)
    (iter, out)

/-- [rime_wider::party::hashes]:
    Source: 'rime-wider/src/party.rs' -/
def _root_.rime_wider.party.hashes
  (picks : Slice (Option all_live.steer.Pick)) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i ← 1#usize + params.HASH
  let i1 := Slice.len picks
  let i2 ← i * i1
  let out ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i2
  let i3 := Slice.len picks
  party.hashes_loop { start := 0#usize, «end» := i3 } picks out

/-- [rime_wider::party::{rime_wider::party::Signer}::flag]:
    Source: 'rime-wider/src/party.rs' -/
def _root_.rime_wider.party.Signer.flag
  (self : party.Signer) (r : party.Revealed) (seeds : Slice Std.U8) :
  Result (core.result.Result (party.Flagged × (alloc.vec.Vec Std.U8)) Abort)
  := do
  let r1 ← party.Signer.owns self r.c.owner
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let b ← party.Signer.serves self r.set
    if b
    then
      let i := Slice.len seeds
      let i1 := alloc.vec.Vec.len r.signers
      let i2 ← 48#usize * i1
      if i != i2
      then ok (core.result.Result.Err Abort.Malformed)
      else
        let s := alloc.vec.Vec.deref r.signers
        let s1 := alloc.vec.Vec.deref r.digests
        let i3 ← padded.unopened self.g s s1 seeds
        if i3 != 0#u16
        then ok (core.result.Result.Err Abort.Coordinator)
        else
          let s2 := alloc.vec.Vec.deref r.signers
          let s3 := alloc.vec.Vec.deref r.sum
          let w ← padded.open self.g s2 s3 seeds 0#usize self.g.row.attempts
          let s4 := alloc.vec.Vec.deref w
          let picks ← party.picks_of self.g r.mu s4
          let s5 := alloc.vec.Vec.deref picks
          let v ← party.hashes s5
          let s6 := alloc.vec.Vec.deref v
          let label ← hash.label r.session s6
          let a := r.c.token
          let (pads, good) ← party.Signer.pads self a label
          let b1 ← ct.open core.core.marker.CopyBool good
          if b1
          then
            let i4 ← party.coin_len self.g.row
            let i5 ← i4 * self.g.row.attempts
            let coins ← hash.coins a label i5
            let (x, rest) ← party.Signer.share self r.set
            let s7 := alloc.vec.Vec.deref r.c.nonces
            let s8 := alloc.vec.Vec.deref picks
            let s9 := alloc.vec.Vec.deref pads
            let s10 := alloc.vec.Vec.deref coins
            let bits ← party.Signer.bits self s7 s8 rest s9 s10
            let s11 := alloc.vec.Vec.deref bits
            let out ← pack.put_bits s11
            let share1 ← party.first_part_mod_q self.g x
            ok (core.result.Result.Ok
              ({
                 owner := r.c.owner,
                 label,
                 signers := r.signers,
                 nonces := r.c.nonces,
                 share := share1,
                 picks,
                 bits := bits
               }, out))
          else ok (core.result.Result.Err Abort.Nobody)
    else ok (core.result.Result.Err Abort.Refused)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (party.Flagged × (alloc.vec.Vec Std.U8)) (core.convert.FromSame Abort)
      residual

/-- [rime_wider::party::{rime_wider::party::Revealed}::set]:
    Source: 'rime-wider/src/party.rs' -/
def _root_.rime_wider.party.Revealed.impl.set (self : party.Revealed) : Result Std.U64 := do
  ok self.set

/-- [rime_wider::party::{rime_wider::party::Revealed}::owner]:
    Source: 'rime-wider/src/party.rs' -/
def _root_.rime_wider.party.Revealed.owner (self : party.Revealed) : Result party.Owner := do
  ok self.c.owner

/-- [rime_wider::party::{rime_wider::party::Signer}::response]: loop body 0:
    Source: 'rime-wider/src/party.rs' -/
@[rust_loop_body]
def _root_.rime_wider.party.Signer.response_loop0.body
  (f : party.Flagged) (k : Std.Usize) (c : Array Std.U32 256#usize)
  (iter : core.ops.range.Range Std.Usize)
  (z : wipe.Wiped (alloc.vec.Vec (Array Std.U32 256#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (wipe.Wiped
    (alloc.vec.Vec (Array Std.U32 256#usize)))) (party.Flagged × (wipe.Wiped
    (alloc.vec.Vec (Array Std.U32 256#usize)))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (f, z))
  | some l =>
    let w ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (wipe.Wiped
        (alloc.vec.Vec (Array Std.I32 256#usize)))) f.nonces k
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.I32
        256#usize)) w l
    let a1 ← mldsa.ring.lifted a
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U32 256#usize)) z l
    let v := index_mut_back a1
    let (a2, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U32 256#usize)) v l
    let v1 := f.share
    let a3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U32
        256#usize)) v1 l
    let a4 ← piece.times_challenge c a3
    let a5 ← mldsa.ring.add_assign a2 a4
    let v2 := index_mut_back1 a5
    ok (cont (iter1, v2))

/-- [rime_wider::party::{rime_wider::party::Signer}::response]: loop 0:
    Source: 'rime-wider/src/party.rs' -/
@[rust_loop]
def _root_.rime_wider.party.Signer.response_loop0
  (iter : core.ops.range.Range Std.Usize) (f : party.Flagged) (k : Std.Usize)
  (c : Array Std.U32 256#usize)
  (z : wipe.Wiped (alloc.vec.Vec (Array Std.U32 256#usize))) :
  Result (party.Flagged × (wipe.Wiped (alloc.vec.Vec (Array Std.U32
    256#usize))))
  := do
  loop
    (fun (iter1, z1) => party.Signer.response_loop0.body f k c iter1 z1)
    (iter, z)

/-- [rime_wider::party::{rime_wider::party::Signer}::response]: loop body 1:
    Source: 'rime-wider/src/party.rs' -/
@[rust_loop_body]
def _root_.rime_wider.party.Signer.response_loop1.body
  (self : party.Signer) (a : Array Std.U8 64#usize) (v : alloc.vec.Vec Std.U16)
  (k : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (z : wipe.Wiped (alloc.vec.Vec (Array Std.U32 256#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (wipe.Wiped
    (alloc.vec.Vec (Array Std.U32 256#usize)))) (wipe.Wiped (alloc.vec.Vec
    (Array Std.U32 256#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done z)
  | some m =>
    let j ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U16) v m
    if j != self.i
    then
      let a1 ← party.Signer.key self j
      let s ← lift (Array.to_slice a1)
      let i ← lift (UScalar.cast .U16 k)
      let i1 ← 2560#usize * params.L
      let w ← hash.mask s a i i1
      let s1 := alloc.vec.Vec.deref w
      let (s2, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut z)
      let s3 ← party.add_mask s1 (self.i < j) s2
      let v1 := deref_mut_back s3
      ok (cont (iter1, v1))
    else ok (cont (iter1, z))

/-- [rime_wider::party::{rime_wider::party::Signer}::response]: loop 1:
    Source: 'rime-wider/src/party.rs' -/
@[rust_loop]
def _root_.rime_wider.party.Signer.response_loop1
  (iter : core.ops.range.Range Std.Usize) (self : party.Signer)
  (a : Array Std.U8 64#usize) (v : alloc.vec.Vec Std.U16) (k : Std.Usize)
  (z : wipe.Wiped (alloc.vec.Vec (Array Std.U32 256#usize))) :
  Result (wipe.Wiped (alloc.vec.Vec (Array Std.U32 256#usize)))
  := do
  loop
    (fun (iter1, z1) => party.Signer.response_loop1.body self a v k iter1 z1)
    (iter, z)

/-- [rime_wider::party::{rime_wider::party::Signer}::response]:
    Source: 'rime-wider/src/party.rs' -/
def _root_.rime_wider.party.Signer.response
  (self : party.Signer) (f : party.Flagged) (k : Std.Usize)
  (c : Array Std.U32 256#usize) :
  Result (wipe.Wiped (alloc.vec.Vec (Array Std.U32 256#usize)))
  := do
  let a := Array.repeat 256#usize 0#u32
  let v ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneU32) a
      params.L
  let z ←
    wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes))) v
  let (f1, z1) ←
    party.Signer.response_loop0 { start := 0#usize, «end» := params.L } f k c z
  let i := alloc.vec.Vec.len f1.signers
  party.Signer.response_loop1 { start := 0#usize, «end» := i } self f1.label
    f1.signers k z1

/-- [rime_wider::party::wanted]: loop body 0:
    Source: 'rime-wider/src/party.rs' -/
@[rust_loop_body]
def _root_.rime_wider.party.wanted_loop.body
  (request : Slice Std.U8) (count : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.Usize)
  (fine : Bool) (least : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize) × Bool × Std.Usize) ((alloc.vec.Vec Std.Usize) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, fine))
  | some m =>
    let i ← 2#usize * m
    let i1 ← Slice.index_usize request i
    let i2 ← lift (core.convert.num.FromUsizeU8.from i1)
    let i3 ← 2#usize * m
    let i4 ← i3 + 1#usize
    let i5 ← Slice.index_usize request i4
    let i6 ← lift (core.convert.num.FromUsizeU8.from i5)
    let i7 ← 256#usize * i6
    let k ← i2 + i7
    let b ← if least <= k
            then ok (k < count)
            else ok false
    let least1 ← k + 1#usize
    let out1 ← alloc.vec.Vec.push out k
    ok (cont (iter1, out1, fine && b, least1))

/-- [rime_wider::party::wanted]: loop 0:
    Source: 'rime-wider/src/party.rs' -/
@[rust_loop]
def _root_.rime_wider.party.wanted_loop
  (iter : core.ops.range.Range Std.Usize) (request : Slice Std.U8)
  (count : Std.Usize) (out : alloc.vec.Vec Std.Usize) (fine : Bool)
  (least : Std.Usize) :
  Result ((alloc.vec.Vec Std.Usize) × Bool)
  := do
  loop
    (fun (iter1, out1, fine1, least1) => party.wanted_loop.body request count
      iter1 out1 fine1 least1)
    (iter, out, fine, least)

/-- [rime_wider::party::wanted]:
    Source: 'rime-wider/src/party.rs' -/
def _root_.rime_wider.party.wanted
  (request : Slice Std.U8) (count : Std.Usize) :
  Result (Option (alloc.vec.Vec Std.Usize))
  := do
  let b ← core.slice.Slice.is_empty request
  if b
  then ok none
  else
    let i := Slice.len request
    let i1 ← 2#usize * params.ANSWERS
    if i > i1
    then ok none
    else
      let i2 := Slice.len request
      let i3 ← i2 % 2#usize
      if i3 = 1#usize
      then ok none
      else
        let i4 := Slice.len request
        let i5 ← i4 / 2#usize
        let (out, fine) ←
          party.wanted_loop { start := 0#usize, «end» := i5 } request count
            (alloc.vec.Vec.new Std.Usize) true 0#usize
        if fine
        then ok (some out)
        else ok none

/-- [rime_wider::party::accepted]: loop body 0:
    Source: 'rime-wider/src/party.rs' -/
@[rust_loop_body]
def _root_.rime_wider.party.accepted_loop.body
  (bits : Slice Std.U8) (list : Slice Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (all : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some m =>
    let i ← Slice.index_usize list m
    let i1 ← Slice.index_usize bits i
    ok (cont (iter1, all && (i1 = 1#u8)))

/-- [rime_wider::party::accepted]: loop 0:
    Source: 'rime-wider/src/party.rs' -/
@[rust_loop]
def _root_.rime_wider.party.accepted_loop
  (iter : core.ops.range.Range Std.Usize) (bits : Slice Std.U8)
  (list : Slice Std.Usize) (all : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, all1) => party.accepted_loop.body bits list iter1 all1)
    (iter, all)

/-- [rime_wider::party::accepted]:
    Source: 'rime-wider/src/party.rs' -/
def _root_.rime_wider.party.accepted
  (bits : Slice Std.U8) (list : Slice Std.Usize) : Result Bool := do
  let i := Slice.len list
  party.accepted_loop { start := 0#usize, «end» := i } bits list true

/-- [rime_wider::party::{rime_wider::party::Signer}::respond]: loop body 0:
    Source: 'rime-wider/src/party.rs' -/
@[rust_loop_body]
def _root_.rime_wider.party.Signer.respond_loop.body
  (i : Std.U8) (i1 : Std.U16) (i2 : Std.U16) (i3 : Std.U16) (i4 : Std.Usize)
  (i5 : Std.U32) (a : Array (Std.U64 × Std.U64) 2#usize)
  (a1 : Array (Std.U64 × Std.U64) 2#usize) (e : params.Estimates)
  (t : params.Test) (i6 : Std.U64) (i7 : Std.U32) (i8 : Std.U64)
  (i9 : Std.Usize) (b : Bool) (a2 : Array Std.U8 64#usize)
  (v : alloc.vec.Vec Std.U8) (pk : mldsa.verify.PublicKey)
  (v1 : alloc.vec.Vec (Array Std.U32 256#usize)) (a3 : Array Std.U8 64#usize)
  (a4 : Array Std.U8 64#usize) (a5 : Array Std.U8 64#usize)
  (v2 : alloc.vec.Vec Std.U8) (v3 : alloc.vec.Vec Std.U64)
  (v4 : alloc.vec.Vec (Array Std.I32 256#usize)) (t1 : all_live.steer.Table)
  (s : gauss.Shape) (s1 : gauss.Shape) (a6 : Array Std.U64 64#usize)
  (i10 : Std.U16) (v5 : alloc.vec.Vec Std.U64)
  (w : wipe.Wiped (alloc.vec.Vec Std.I32))
  (o : Option (Std.U64 × (wipe.Wiped (alloc.vec.Vec (Array Std.I64 256#usize)))
  × (wipe.Wiped (alloc.vec.Vec (Array Std.I64 256#usize)))))
  (o1 : Option (alloc.vec.Vec Std.U64))
  (v6 : alloc.vec.Vec (Std.U64 × (wipe.Wiped (alloc.vec.Vec (Array Std.I32
  256#usize))))) (w1 : wipe.Wiped (alloc.vec.Vec Std.I64))
  (v7 : alloc.vec.Vec (wipe.Wiped (Array Std.U8 32#usize))) (o2 : party.Owner)
  (a7 : Array Std.U8 64#usize) (v8 : alloc.vec.Vec Std.U16)
  (v9 : alloc.vec.Vec (wipe.Wiped (alloc.vec.Vec (Array Std.I32 256#usize))))
  (w2 : wipe.Wiped (alloc.vec.Vec (Array Std.U32 256#usize)))
  (v10 : alloc.vec.Vec (Option all_live.steer.Pick))
  (v11 : alloc.vec.Vec Std.U8) (list : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o3, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o3 with
  | none => ok (done out)
  | some m =>
    let i11 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        list m
    let o4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option
        all_live.steer.Pick)) v10 i11
    match o4 with
    | none => ok (cont (iter1, out))
    | some p =>
      let i12 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
          list m
      let z ←
        party.Signer.response
          {
            g :=
              {
                row :=
                  {
                    form := i,
                    t := i1,
                    n := i2,
                    f := i3,
                    family := i4,
                    grid := i5,
                    piece := a,
                    noise := a1,
                    estimates := e,
                    test := t,
                    variance := i6,
                    bits := i7,
                    hidden := i8,
                    attempts := i9,
                    proved := b
                  },
                gid := a2,
                pk := v,
                key := pk,
                fraction := v1,
                salt := a3,
                head := a4,
                origin := a5,
                digests := v2,
                holders := v3,
                low := v4,
                steer := t1,
                nonce := s,
                pad := s1,
                trials := a6
              },
            i := i10,
            held := v5,
            pieces := w,
            fixed := o,
            «only» := o1,
            noises := v6,
            residuals := w1,
            keys := v7
          }
          {
            owner := o2,
            label := a7,
            signers := v8,
            nonces := v9,
            share := w2,
            picks := v10,
            bits := v11
          } i12 p.c
      let s2 := alloc.vec.Vec.deref z
      let (s3, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out)
      let i13 ← params.RESPONSE
      let i14 ← i13 * m
      let s4 ← pack.put s2 23#u32 s3 i14
      let out1 := deref_mut_back s4
      ok (cont (iter1, out1))

/-- [rime_wider::party::{rime_wider::party::Signer}::respond]: loop 0:
    Source: 'rime-wider/src/party.rs' -/
@[rust_loop]
def _root_.rime_wider.party.Signer.respond_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.U8) (i1 : Std.U16)
  (i2 : Std.U16) (i3 : Std.U16) (i4 : Std.Usize) (i5 : Std.U32)
  (a : Array (Std.U64 × Std.U64) 2#usize)
  (a1 : Array (Std.U64 × Std.U64) 2#usize) (e : params.Estimates)
  (t : params.Test) (i6 : Std.U64) (i7 : Std.U32) (i8 : Std.U64)
  (i9 : Std.Usize) (b : Bool) (a2 : Array Std.U8 64#usize)
  (v : alloc.vec.Vec Std.U8) (pk : mldsa.verify.PublicKey)
  (v1 : alloc.vec.Vec (Array Std.U32 256#usize)) (a3 : Array Std.U8 64#usize)
  (a4 : Array Std.U8 64#usize) (a5 : Array Std.U8 64#usize)
  (v2 : alloc.vec.Vec Std.U8) (v3 : alloc.vec.Vec Std.U64)
  (v4 : alloc.vec.Vec (Array Std.I32 256#usize)) (t1 : all_live.steer.Table)
  (s : gauss.Shape) (s1 : gauss.Shape) (a6 : Array Std.U64 64#usize)
  (i10 : Std.U16) (v5 : alloc.vec.Vec Std.U64)
  (w : wipe.Wiped (alloc.vec.Vec Std.I32))
  (o : Option (Std.U64 × (wipe.Wiped (alloc.vec.Vec (Array Std.I64 256#usize)))
  × (wipe.Wiped (alloc.vec.Vec (Array Std.I64 256#usize)))))
  (o1 : Option (alloc.vec.Vec Std.U64))
  (v6 : alloc.vec.Vec (Std.U64 × (wipe.Wiped (alloc.vec.Vec (Array Std.I32
  256#usize))))) (w1 : wipe.Wiped (alloc.vec.Vec Std.I64))
  (v7 : alloc.vec.Vec (wipe.Wiped (Array Std.U8 32#usize))) (o2 : party.Owner)
  (a7 : Array Std.U8 64#usize) (v8 : alloc.vec.Vec Std.U16)
  (v9 : alloc.vec.Vec (wipe.Wiped (alloc.vec.Vec (Array Std.I32 256#usize))))
  (w2 : wipe.Wiped (alloc.vec.Vec (Array Std.U32 256#usize)))
  (v10 : alloc.vec.Vec (Option all_live.steer.Pick))
  (v11 : alloc.vec.Vec Std.U8) (list : alloc.vec.Vec Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => party.Signer.respond_loop.body i i1 i2 i3 i4 i5 a a1
      e t i6 i7 i8 i9 b a2 v pk v1 a3 a4 a5 v2 v3 v4 t1 s s1 a6 i10 v5 w o o1
      v6 w1 v7 o2 a7 v8 v9 w2 v10 v11 list iter1 out1)
    (iter, out)

/-- [rime_wider::party::{rime_wider::party::Signer}::respond]:
    Source: 'rime-wider/src/party.rs' -/
def _root_.rime_wider.party.Signer.respond
  (self : party.Signer) (f : party.Flagged) (request : Slice Std.U8) :
  Result (core.result.Result (alloc.vec.Vec Std.U8) Abort)
  := do
  let r ← party.Signer.owns self f.owner
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let o ← party.wanted request self.g.row.attempts
    match o with
    | none => ok (core.result.Result.Err Abort.Malformed)
    | some list =>
      let v := f.bits
      let s := alloc.vec.Vec.deref v
      let s1 := alloc.vec.Vec.deref list
      let b ← party.accepted s s1
      if b
      then
        let i := alloc.vec.Vec.len list
        let i1 ← params.RESPONSE
        let i2 ← i1 * i
        let out ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i2
        let i3 := alloc.vec.Vec.len list
        let out1 ←
          party.Signer.respond_loop { start := 0#usize, «end» := i3 }
            self.g.row.form self.g.row.t self.g.row.n self.g.row.f
            self.g.row.family self.g.row.grid self.g.row.piece self.g.row.noise
            self.g.row.estimates self.g.row.test self.g.row.variance
            self.g.row.bits self.g.row.hidden self.g.row.attempts
            self.g.row.proved self.g.gid self.g.pk self.g.key self.g.fraction
            self.g.salt self.g.head self.g.origin self.g.digests self.g.holders
            self.g.low self.g.steer self.g.nonce self.g.pad self.g.trials
            self.i self.held self.pieces self.fixed self.only self.noises
            self.residuals self.keys f.owner f.label f.signers f.nonces 
            f.share f.picks v list out
        ok (core.result.Result.Ok out1)
      else ok (core.result.Result.Err Abort.Refused)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual

/-- [rime_wider::party::{rime_wider::party::Flagged}::owner]:
    Source: 'rime-wider/src/party.rs' -/
def _root_.rime_wider.party.Flagged.impl.owner (self : party.Flagged) : Result party.Owner := do
  ok self.owner

/-- [rime_wider::party::opened]:
    Source: 'rime-wider/src/party.rs' -/
def _root_.rime_wider.party.opened
  (g : group.Group) (seed : Array Std.U8 64#usize) (i : Std.U16)
  (parcel : Slice Std.U8) :
  Result (core.result.Result (wipe.Wiped (alloc.vec.Vec Std.U8)) Abort)
  := do
  let s := alloc.vec.Vec.deref g.holders
  let i1 ← sets.one i
  let v ← sets.holding s i1
  let count := alloc.vec.Vec.len v
  let «end» ← 32#usize * count
  let i2 ← 32#usize * count
  let i3 ← params.KEM + i2
  let «seal» ← i3 + 64#usize
  let i4 := Slice.len parcel
  let i5 ← «seal» + 32#usize
  if i4 != i5
  then ok (core.result.Result.Err Abort.Malformed)
  else
    let i6 ← i - 1#u16
    let i7 ← lift (core.convert.num.FromUsizeU16.from i6)
    let «at» ← 64#usize * i7
    let i8 ← «at» + 64#usize
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
        g.digests { start := «at», «end» := i8 }
    let s2 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) parcel
        { «end» := «seal» }
    let a ← hash.parcel_digest s2
    let s3 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a ()
    let b ←
      core.cmp.PartialEq.ne.trait_default (Slice.Insts.CoreCmpPartialEqSlice
        core.cmp.PartialEqU8) s1 s3
    if b
    then ok (core.result.Result.Err Abort.Coordinator)
    else
      let s4 ←
        lift (Array.to_slice (Array.make 3#usize [ 107#u8, 101#u8, 109#u8 ]))
      let w ← hash.sub_seed64 seed s4
      let s5 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) parcel
          { «end» := params.KEM }
      let shared ← ext.decaps w s5
      let i9 ← «end» + 64#usize
      let seeds ← hash.parcel_pad shared i9
      let (s6, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut seeds)
      let s7 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) parcel
          { start := params.KEM, «end» := «seal» }
      let s8 ← wipe.xor s6 s7
      let v1 := deref_mut_back s8
      let s9 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
          Std.U8) v1 { «end» }
      let a1 ← hash.seeds_tag g.head i s9
      let s10 ← lift (Array.to_slice a1)
      let s11 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
          Std.U8) v1 { start := «end» }
      let b1 ← wipe.same s10 s11
      if b1
      then
        let a2 ← labels.record_tag shared i g.gid
        let s12 ← lift (Array.to_slice a2)
        let s13 ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) parcel
            { start := «seal» }
        let b2 ← wipe.same s12 s13
        if b2
        then ok (core.result.Result.Ok v1)
        else ok (core.result.Result.Err Abort.Coordinator)
      else ok (core.result.Result.Err Abort.Nobody)

/-- [rime_wider::party::{rime_wider::party::Signer}::load_group]:
    Source: 'rime-wider/src/party.rs' -/
def _root_.rime_wider.party.Signer.load_group
  (g : group.Group) (seed : Array Std.U8 64#usize) (i : Std.U16)
  (parcel : Slice Std.U8) :
  Result (core.result.Result party.Signer Abort)
  := do
  if i = 0#u16
  then ok (core.result.Result.Err Abort.Refused)
  else
    if i > g.row.n
    then ok (core.result.Result.Err Abort.Refused)
    else
      let r ← party.opened g seed i parcel
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let i1 := alloc.vec.Vec.len val
        let i2 ← i1 - 64#usize
        let s ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
            Std.U8) val { «end» := i2 }
        party.Signer.assemble g i s
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          party.Signer (core.convert.FromSame Abort) residual

/-- [rime_wider::party::{rime_wider::party::Signer}::load_on]:
    Source: 'rime-wider/src/party.rs' -/
def _root_.rime_wider.party.Signer.load_on
  (row : params.Row) (seed : Array Std.U8 64#usize) (i : Std.U16)
  (record : Slice Std.U8) (enrolments : Slice (alloc.vec.Vec Std.U8))
  (parcel : Slice Std.U8) :
  Result (core.result.Result party.Signer Abort)
  := do
  let r ← params.Row.Insts.CoreCloneClone.clone row
  let r1 ← dealer.trusted r record enrolments
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    party.Signer.load_group val seed i parcel
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      party.Signer (core.convert.FromSame Abort) residual

/-- [rime_wider::party::add_to_class]: loop body 0:
    Source: 'rime-wider/src/party.rs' -/
@[rust_loop_body]
def _root_.rime_wider.party.add_to_class_loop.body
  («at» : Std.Usize) (x : Slice (Array Std.I32 256#usize))
  (iter : core.ops.range.Range Std.Usize) («class» : Slice Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.I64))
    (Slice Std.I64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «class»)
  | some c =>
    let i ← «at» + c
    let i1 ← Slice.index_usize «class» i
    let i2 ← c / 256#usize
    let i3 ← c % 256#usize
    let a ← Slice.index_usize x i2
    let i4 ← Array.index_usize a i3
    let i5 ← lift (core.convert.num.FromI64I32.from i4)
    let i6 ← lift (core.num.I64.wrapping_add i1 i5)
    let i7 ← «at» + c
    let s ← Slice.update «class» i7 i6
    ok (cont (iter1, s))

/-- [rime_wider::party::add_to_class]: loop 0:
    Source: 'rime-wider/src/party.rs' -/
@[rust_loop]
def _root_.rime_wider.party.add_to_class_loop
  (iter : core.ops.range.Range Std.Usize) («class» : Slice Std.I64)
  («at» : Std.Usize) (x : Slice (Array Std.I32 256#usize)) :
  Result (Slice Std.I64)
  := do
  loop
    (fun (iter1, class1) => party.add_to_class_loop.body «at» x iter1 class1)
    (iter, «class»)

/-- [rime_wider::party::add_to_class]:
    Source: 'rime-wider/src/party.rs' -/
def _root_.rime_wider.party.add_to_class
  («class» : Slice Std.I64) («at» : Std.Usize)
  (x : Slice (Array Std.I32 256#usize)) :
  Result (Slice Std.I64)
  := do
  let i ← share.SIZE
  party.add_to_class_loop { start := 0#usize, «end» := i } «class» «at» x

/-- [rime_wider::party::classes_of]: loop body 0:
    Source: 'rime-wider/src/party.rs' -/
@[rust_loop_body]
def _root_.rime_wider.party.classes_of_loop.body
  (a : Array Std.U8 64#usize) (v : alloc.vec.Vec Std.U64)
  (mine : Slice Std.Usize) (seeds : Slice Std.U8) (s : Std.U64)
  (shape : gauss.Shape) (iter : core.ops.range.Range Std.Usize) (drawn : Bool)
  («class» : wipe.Wiped (alloc.vec.Vec Std.I64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool × (wipe.Wiped
    (alloc.vec.Vec Std.I64))) ((wipe.Wiped (alloc.vec.Vec Std.I64)) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done («class», drawn))
  | some m =>
    let i ← 32#usize * m
    let i1 ← 32#usize * m
    let i2 ← i1 + 32#usize
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) seeds { start := i, «end» := i2 }
    let i3 ← Slice.index_usize mine m
    let (x, good) ← piece.piece shape s1 a i3
    let b ← ct.open core.core.marker.CopyBool good
    let i4 ← Slice.index_usize mine m
    let i5 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) v i4
    let i6 ← lift (i5 &&& s)
    let i7 ← core.num.U64.count_ones i6
    let i8 ← lift (UScalar.cast .Usize i7)
    let i9 ← i8 - 1#usize
    let i10 ← share.SIZE
    let «at» ← i9 * i10
    let (s2, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut «class»)
    let s3 := alloc.vec.Vec.deref x
    let s4 ← party.add_to_class s2 «at» s3
    let v1 := deref_mut_back s4
    ok (cont (iter1, drawn && b, v1))

/-- [rime_wider::party::classes_of]: loop 0:
    Source: 'rime-wider/src/party.rs' -/
@[rust_loop]
def _root_.rime_wider.party.classes_of_loop
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U8 64#usize)
  (v : alloc.vec.Vec Std.U64) (mine : Slice Std.Usize) (seeds : Slice Std.U8)
  (s : Std.U64) (shape : gauss.Shape) (drawn : Bool)
  («class» : wipe.Wiped (alloc.vec.Vec Std.I64)) :
  Result ((wipe.Wiped (alloc.vec.Vec Std.I64)) × Bool)
  := do
  loop
    (fun (iter1, drawn1, class1) => party.classes_of_loop.body a v mine seeds s
      shape iter1 drawn1 class1)
    (iter, drawn, «class»)

/-- [rime_wider::party::classes_of]:
    Source: 'rime-wider/src/party.rs' -/
def _root_.rime_wider.party.classes_of
  (g : group.Group) (mine : Slice Std.Usize) (seeds : Slice Std.U8)
  (s : Std.U64) :
  Result ((wipe.Wiped (alloc.vec.Vec Std.I64)) × Bool)
  := do
  let shape ← piece.piece_shape g.row
  let i ← share.kinds g.row
  let i1 ← share.SIZE
  let i2 ← i * i1
  let v ← alloc.vec.from_elem core.clone.CloneI64 0#i64 i2
  let «class» ←
    wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      I64.Insts.ZeroizeDefaultIsZeroes)) v
  let i3 := Slice.len mine
  party.classes_of_loop { start := 0#usize, «end» := i3 } g.salt g.holders mine
    seeds s shape true «class»

/-- [rime_wider::party::{rime_wider::party::Signer}::for_set]:
    Source: 'rime-wider/src/party.rs' -/
def _root_.rime_wider.party.Signer.for_set
  (g : group.Group) (i : Std.U16) (seeds : Slice Std.U8) (s : Std.U64) :
  Result (core.result.Result party.Signer Abort)
  := do
  let (e, b) ←
    match g.row.estimates with
    | params.Estimates.Every _ _ => ok (g.row.estimates, true)
    | params.Estimates.Family _ _ => ok (g.row.estimates, false)
  if b
  then
    let s1 := alloc.vec.Vec.deref g.holders
    let i1 ← sets.one i
    let mine ← sets.holding s1 i1
    let i2 := Slice.len seeds
    let i3 := alloc.vec.Vec.len mine
    let i4 ← 32#usize * i3
    if i2 != i4
    then ok (core.result.Result.Err Abort.Malformed)
    else
      let b1 ← sets.has s i
      if b1
      then
        let s2 := alloc.vec.Vec.deref g.holders
        let s3 := alloc.vec.Vec.deref mine
        let held ← party.held_at s2 s3
        let s4 := alloc.vec.Vec.deref mine
        let («class», drawn) ←
          party.classes_of { g with row := { g.row with estimates := e } } s4
            seeds s
        let s5 := alloc.vec.Vec.deref held
        let r ←
          party.noises { g with row := { g.row with estimates := e } } i s5
            seeds
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | core.ops.control_flow.ControlFlow.Continue val =>
          let s6 := alloc.vec.Vec.deref held
          let keys ← party.keys_of g.row.n i s6 seeds
          if drawn
          then
            let s7 := alloc.vec.Vec.deref «class»
            let s8 := alloc.vec.Vec.deref val
            let (x, rest) ←
              share.finish { g.row with estimates := e } i s s7 s8
            let pieces ←
              wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
                (zeroize.Zeroize.Blanket I32.Insts.ZeroizeDefaultIsZeroes))
                (alloc.vec.Vec.new Std.I32)
            let residuals ←
              wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
                (zeroize.Zeroize.Blanket I64.Insts.ZeroizeDefaultIsZeroes))
                (alloc.vec.Vec.new Std.I64)
            let y ←
              lift (Std.Array.to_slice (Array.make 1#usize [ s ] : Array
                Std.U64 1#usize))
            let ret := alloc.slice.Slice.into_vec y
            ok (core.result.Result.Ok
              {
                g := { g with row := { g.row with estimates := e } },
                i,
                held,
                pieces,
                fixed := (some (s, x, rest)),
                «only» := (some ret),
                noises := val,
                residuals,
                keys
              })
          else ok (core.result.Result.Err Abort.Nobody)
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            party.Signer (core.convert.FromSame Abort) residual
      else ok (core.result.Result.Err Abort.Malformed)
  else ok (core.result.Result.Err Abort.Refused)

/-- [rime_wider::party::{impl core::clone::Clone for rime_wider::party::Owner}::clone]:
    Source: 'rime-wider/src/party.rs' -/
def _root_.rime_wider.party.Owner.Insts.CoreCloneClone.clone
  (self : party.Owner) : Result party.Owner := do
  ok self

/-- Trait implementation: [rime_wider::party::{impl core::clone::Clone for rime_wider::party::Owner}]
    Source: 'rime-wider/src/party.rs' -/
@[reducible]
def _root_.rime_wider.party.Owner.Insts.CoreCloneClone : core.clone.Clone party.Owner := {
  clone := party.Owner.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [rime_wider::party::{impl core::marker::Copy for rime_wider::party::Owner}]
    Source: 'rime-wider/src/party.rs' -/
@[reducible]
def _root_.rime_wider.party.Owner.Insts.CoreMarkerCopy : core.marker.Copy party.Owner := {
  cloneInst := party.Owner.Insts.CoreCloneClone
}

/-- [rime_wider::party::{rime_wider::party::Signer}::load]:
    Source: 'rime-wider/src/party.rs' -/
def _root_.rime_wider.party.Signer.load
  (row : params.Row) (seed : Array Std.U8 64#usize) (i : Std.U16)
  (record : Slice Std.U8) (enrolments : Slice (alloc.vec.Vec Std.U8))
  (parcel : Slice Std.U8) :
  Result (core.result.Result party.Signer Abort)
  := do
  let b ← params.Row.tested row
  if b
  then party.Signer.load_on row seed i record enrolments parcel
  else ok (core.result.Result.Err Abort.Refused)

/-- [rime_wider::party::{rime_wider::party::Signer}::cached]:
    Source: 'rime-wider/src/party.rs' -/
def _root_.rime_wider.party.Signer.cached (self : party.Signer) : Result Bool := do
  ok (core.option.Option.is_some self.fixed)

/-- [rime_wider::party::{rime_wider::party::Signer}::stored]:
    Source: 'rime-wider/src/party.rs' -/
def _root_.rime_wider.party.Signer.stored (self : party.Signer) : Result Std.Usize := do
  let i := alloc.vec.Vec.len self.noises
  let i1 ← share.SIZE
  let i2 ← 4#usize * i1
  let i3 ← 8#usize + i2
  let noises ← i * i3
  let v := self.pieces
  let i4 := alloc.vec.Vec.len v
  let i5 ← 4#usize * i4
  let i6 ← i5 + noises
  let v1 := self.residuals
  let i7 := alloc.vec.Vec.len v1
  let i8 ← 8#usize * i7
  let i9 ← i6 + i8
  let i10 := alloc.vec.Vec.len self.keys
  let i11 ← 32#usize * i10
  let i12 ← i9 + i11
  let i13 := alloc.vec.Vec.len self.held
  let i14 ← 8#usize * i13
  i12 + i14

end rime_wider
