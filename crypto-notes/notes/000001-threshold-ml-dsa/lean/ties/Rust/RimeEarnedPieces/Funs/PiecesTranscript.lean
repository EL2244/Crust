-- Written by code/translate.sh from the crate rime-earned. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.RimeEarnedPieces.Types
import Rust.RimeEarnedPieces.Funs.PiecesDescribe
import Rust.RimeEarnedPieces.Funs.PiecesRecord
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace rime_earned

variable [X : Ext]

/-- [rime_earned::pieces::transcript::{rime_earned::pieces::transcript::Transcript}::over]:
    Source: 'rime-earned/src/pieces/transcript.rs' -/
def _root_.rime_earned.pieces.transcript.Transcript.over
  (self : pieces.transcript.Transcript) : Result (Array Std.U8 64#usize) := do
  if self.round = 8#u8
  then ok self.kid
  else ok self.view

/-- [rime_earned::pieces::transcript::{rime_earned::pieces::transcript::Transcript}::new]:
    Source: 'rime-earned/src/pieces/transcript.rs' -/
def _root_.rime_earned.pieces.transcript.Transcript.new
  (d : pieces.describe.Description) : Result pieces.transcript.Transcript := do
  let v ← pieces.family.holders d.row
  let a := Array.repeat 64#usize 0#u8
  let a1 := Array.repeat 64#usize 0#u8
  let a2 := Array.repeat 64#usize 0#u8
  let a3 := Array.repeat 32#usize 0#u8
  let a4 := Array.repeat 64#usize 0#u8
  ok
    {
      d,
      holders := v,
      round := 1#u8,
      view := d.did,
      first := a,
      fourth := a1,
      pledges := (alloc.vec.Vec.new (alloc.vec.Vec Std.U8)),
      commitments := (alloc.vec.Vec.new (alloc.vec.Vec Std.U8)),
      salt := a2,
      rho := a3,
      record := (alloc.vec.Vec.new Std.U8),
      kid := a4
    }

/-- [rime_earned::pieces::transcript::{rime_earned::pieces::transcript::Transcript}::sent]:
    Source: 'rime-earned/src/pieces/transcript.rs' -/
def _root_.rime_earned.pieces.transcript.Transcript.sent
  (self : pieces.transcript.Transcript) (j : Std.U16) : Result Std.Usize := do
  let i ← params.Row.holders self.d.row
  let others ← i - 1#usize
  let i1 ← lift (core.convert.num.FromUsizeU16.from j)
  let i2 ← self.d.row.n - i1
  let i3 ← pieces.family.choose i2 others
  others * i3

/-- [rime_earned::pieces::transcript::{rime_earned::pieces::transcript::Transcript}::sent_below]: loop body 0:
    Source: 'rime-earned/src/pieces/transcript.rs' -/
@[rust_loop_body]
def _root_.rime_earned.pieces.transcript.Transcript.sent_below_loop.body
  (self : pieces.transcript.Transcript) (j : Std.U16)
  (iter : core.ops.range.Range Std.U16) (count : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.U16) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU16 iter
  match o with
  | none => ok (done count)
  | some l =>
    let s := alloc.vec.Vec.deref self.holders
    let v ← pieces.family.dealt s j l
    let i := alloc.vec.Vec.len v
    let count1 ← count + i
    ok (cont (iter1, count1))

/-- [rime_earned::pieces::transcript::{rime_earned::pieces::transcript::Transcript}::sent_below]: loop 0:
    Source: 'rime-earned/src/pieces/transcript.rs' -/
@[rust_loop]
def _root_.rime_earned.pieces.transcript.Transcript.sent_below_loop
  (iter : core.ops.range.Range Std.U16) (self : pieces.transcript.Transcript)
  (j : Std.U16) (count : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, count1) => pieces.transcript.Transcript.sent_below_loop.body
      self j iter1 count1)
    (iter, count)

/-- [rime_earned::pieces::transcript::{rime_earned::pieces::transcript::Transcript}::sent_below]:
    Source: 'rime-earned/src/pieces/transcript.rs' -/
@[reducible]
def _root_.rime_earned.pieces.transcript.Transcript.sent_below
  (self : pieces.transcript.Transcript) (j : Std.U16) («end» : Std.U16) :
  Result Std.Usize
  := do
  pieces.transcript.Transcript.sent_below_loop { start := 1#u16, «end» } self j
    0#usize

/-- [rime_earned::pieces::transcript::image_len]:
    Source: 'rime-earned/src/pieces/transcript.rs' -/
def _root_.rime_earned.pieces.transcript.image_len (row : params.Row) : Result Std.Usize := do
  let i ← params.Row.k2 row
  736#usize * i

/-- [rime_earned::pieces::transcript::{rime_earned::pieces::transcript::Transcript}::signed]: loop body 0:
    Source: 'rime-earned/src/pieces/transcript.rs' -/
@[rust_loop_body]
def _root_.rime_earned.pieces.transcript.Transcript.signed_loop.body
  (self : pieces.transcript.Transcript)
  (entries : Slice pieces.transcript.Entry)
  (iter : core.ops.range.Range Std.Usize) (fine : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done fine)
  | some a =>
    let i ← lift (UScalar.cast .U16 a)
    let j ← i + 1#u16
    let x ← Slice.index_usize entries a
    if fine
    then
      let a1 ← pieces.transcript.Transcript.over self
      let s := alloc.vec.Vec.deref x.body
      let s1 := alloc.vec.Vec.deref x.sig
      let fine1 ←
        pieces.describe.Description.signed self.d a1 self.round j s s1
      ok (cont (iter1, fine1))
    else ok (cont (iter1, false))

/-- [rime_earned::pieces::transcript::{rime_earned::pieces::transcript::Transcript}::signed]: loop 0:
    Source: 'rime-earned/src/pieces/transcript.rs' -/
@[rust_loop]
def _root_.rime_earned.pieces.transcript.Transcript.signed_loop
  (iter : core.ops.range.Range Std.Usize) (self : pieces.transcript.Transcript)
  (entries : Slice pieces.transcript.Entry) (fine : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, fine1) => pieces.transcript.Transcript.signed_loop.body self
      entries iter1 fine1)
    (iter, fine)

/-- [rime_earned::pieces::transcript::{rime_earned::pieces::transcript::Transcript}::signed]:
    Source: 'rime-earned/src/pieces/transcript.rs' -/
def _root_.rime_earned.pieces.transcript.Transcript.signed
  (self : pieces.transcript.Transcript)
  (entries : Slice pieces.transcript.Entry) :
  Result Bool
  := do
  let i := Slice.len entries
  pieces.transcript.Transcript.signed_loop { start := 0#usize, «end» := i }
    self entries true

/-- [rime_earned::pieces::transcript::{rime_earned::pieces::transcript::Transcript}::body_len]:
    Source: 'rime-earned/src/pieces/transcript.rs' -/
def _root_.rime_earned.pieces.transcript.Transcript.body_len
  (self : pieces.transcript.Transcript) (j : Std.U16) : Result Std.Usize := do
  match self.round with
  | 1#uscalar =>
    let i ← self.d.row.n - 1#usize
    let i1 ← capped.ext.KEM * i
    64#usize + i1
  | 2#uscalar => let i ← pieces.transcript.Transcript.sent self j
                 32#usize * i
  | 3#uscalar => let i ← pieces.family.held self.d.row
                 64#usize * i
  | 4#uscalar => ok 32#usize
  | 5#uscalar => ok 64#usize
  | 7#uscalar => let i ← pieces.transcript.image_len self.d.row
                 i + 32#usize
  | _ => ok 0#usize

/-- [rime_earned::pieces::transcript::{rime_earned::pieces::transcript::Transcript}::cut_entries]: loop body 0:
    Source: 'rime-earned/src/pieces/transcript.rs' -/
@[rust_loop_body]
def _root_.rime_earned.pieces.transcript.Transcript.cut_entries_loop.body
  (d : pieces.describe.Description) (v : alloc.vec.Vec Std.U64) (i : Std.U8)
  (a : Array Std.U8 64#usize) (a1 : Array Std.U8 64#usize)
  (a2 : Array Std.U8 64#usize) (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v2 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (a3 : Array Std.U8 64#usize)
  (a4 : Array Std.U8 32#usize) (v3 : alloc.vec.Vec Std.U8)
  (a5 : Array Std.U8 64#usize) (b : Slice Std.U8)
  (iter : core.ops.range.Range Std.U16)
  (out : alloc.vec.Vec pieces.transcript.Entry) («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.U16) × (alloc.vec.Vec
    pieces.transcript.Entry) × Std.Usize) (alloc.vec.Vec
    pieces.transcript.Entry))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU16 iter
  match o with
  | none => ok (done out)
  | some j =>
    let i1 ←
      pieces.transcript.Transcript.body_len
        {
          d,
          holders := v,
          round := i,
          view := a,
          first := a1,
          fourth := a2,
          pledges := v1,
          commitments := v2,
          salt := a3,
          rho := a4,
          record := v3,
          kid := a5
        } j
    let «end» ← «at» + i1
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) b { start := «at», «end» }
    let v4 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
    let i2 ← «end» + capped.ext.SIGNATURE
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) b { start := «end», «end» := i2 }
    let v5 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s1
    let out1 ←
      alloc.vec.Vec.push out ({ body := v4, sig := v5 } :
        pieces.transcript.Entry)
    let at1 ← «end» + capped.ext.SIGNATURE
    ok (cont (iter1, out1, at1))

/-- [rime_earned::pieces::transcript::{rime_earned::pieces::transcript::Transcript}::cut_entries]: loop 0:
    Source: 'rime-earned/src/pieces/transcript.rs' -/
@[rust_loop]
def _root_.rime_earned.pieces.transcript.Transcript.cut_entries_loop
  (iter : core.ops.range.Range Std.U16) (d : pieces.describe.Description)
  (v : alloc.vec.Vec Std.U64) (i : Std.U8) (a : Array Std.U8 64#usize)
  (a1 : Array Std.U8 64#usize) (a2 : Array Std.U8 64#usize)
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v2 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (a3 : Array Std.U8 64#usize)
  (a4 : Array Std.U8 32#usize) (v3 : alloc.vec.Vec Std.U8)
  (a5 : Array Std.U8 64#usize) (b : Slice Std.U8)
  (out : alloc.vec.Vec pieces.transcript.Entry) («at» : Std.Usize) :
  Result (alloc.vec.Vec pieces.transcript.Entry)
  := do
  loop
    (fun (iter1, out1, at1) =>
      pieces.transcript.Transcript.cut_entries_loop.body d v i a a1 a2 v1 v2 a3
      a4 v3 a5 b iter1 out1 at1)
    (iter, out, «at»)

/-- [rime_earned::pieces::transcript::{rime_earned::pieces::transcript::Transcript}::cut_entries]:
    Source: 'rime-earned/src/pieces/transcript.rs' -/
def _root_.rime_earned.pieces.transcript.Transcript.cut_entries
  (self : pieces.transcript.Transcript) (b : Slice Std.U8) :
  Result (alloc.vec.Vec pieces.transcript.Entry)
  := do
  let i ← pieces.describe.Description.n self.d
  let i1 ← i + 1#u16
  pieces.transcript.Transcript.cut_entries_loop { start := 1#u16, «end» := i1 }
    self.d self.holders self.round self.view self.first self.fourth
    self.pledges self.commitments self.salt self.rho self.record self.kid b
    (alloc.vec.Vec.new pieces.transcript.Entry) 0#usize

/-- [rime_earned::pieces::transcript::{rime_earned::pieces::transcript::Transcript}::entry_len]:
    Source: 'rime-earned/src/pieces/transcript.rs' -/
def _root_.rime_earned.pieces.transcript.Transcript.entry_len
  (self : pieces.transcript.Transcript) (j : Std.U16) : Result Std.Usize := do
  let i ← pieces.transcript.Transcript.body_len self j
  i + capped.ext.SIGNATURE

/-- [rime_earned::pieces::transcript::{rime_earned::pieces::transcript::Transcript}::total_len]: loop body 0:
    Source: 'rime-earned/src/pieces/transcript.rs' -/
@[rust_loop_body]
def _root_.rime_earned.pieces.transcript.Transcript.total_len_loop.body
  (d : pieces.describe.Description) (v : alloc.vec.Vec Std.U64) (i : Std.U8)
  (a : Array Std.U8 64#usize) (a1 : Array Std.U8 64#usize)
  (a2 : Array Std.U8 64#usize) (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v2 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (a3 : Array Std.U8 64#usize)
  (a4 : Array Std.U8 32#usize) (v3 : alloc.vec.Vec Std.U8)
  (a5 : Array Std.U8 64#usize) (iter : core.ops.range.Range Std.U16)
  (sum : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.U16) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU16 iter
  match o with
  | none => ok (done sum)
  | some j =>
    let i1 ←
      pieces.transcript.Transcript.entry_len
        {
          d,
          holders := v,
          round := i,
          view := a,
          first := a1,
          fourth := a2,
          pledges := v1,
          commitments := v2,
          salt := a3,
          rho := a4,
          record := v3,
          kid := a5
        } j
    let sum1 ← sum + i1
    ok (cont (iter1, sum1))

/-- [rime_earned::pieces::transcript::{rime_earned::pieces::transcript::Transcript}::total_len]: loop 0:
    Source: 'rime-earned/src/pieces/transcript.rs' -/
@[rust_loop]
def _root_.rime_earned.pieces.transcript.Transcript.total_len_loop
  (iter : core.ops.range.Range Std.U16) (d : pieces.describe.Description)
  (v : alloc.vec.Vec Std.U64) (i : Std.U8) (a : Array Std.U8 64#usize)
  (a1 : Array Std.U8 64#usize) (a2 : Array Std.U8 64#usize)
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v2 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (a3 : Array Std.U8 64#usize)
  (a4 : Array Std.U8 32#usize) (v3 : alloc.vec.Vec Std.U8)
  (a5 : Array Std.U8 64#usize) (sum : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, sum1) => pieces.transcript.Transcript.total_len_loop.body d v
      i a a1 a2 v1 v2 a3 a4 v3 a5 iter1 sum1)
    (iter, sum)

/-- [rime_earned::pieces::transcript::{rime_earned::pieces::transcript::Transcript}::total_len]:
    Source: 'rime-earned/src/pieces/transcript.rs' -/
def _root_.rime_earned.pieces.transcript.Transcript.total_len
  (self : pieces.transcript.Transcript) : Result Std.Usize := do
  let i ← pieces.describe.Description.n self.d
  let i1 ← i + 1#u16
  pieces.transcript.Transcript.total_len_loop { start := 1#u16, «end» := i1 }
    self.d self.holders self.round self.view self.first self.fourth
    self.pledges self.commitments self.salt self.rho self.record self.kid
    0#usize

/-- [rime_earned::pieces::transcript::{rime_earned::pieces::transcript::Transcript}::entries]:
    Source: 'rime-earned/src/pieces/transcript.rs' -/
def _root_.rime_earned.pieces.transcript.Transcript.entries
  (self : pieces.transcript.Transcript) (b : Slice Std.U8) :
  Result (core.result.Result (alloc.vec.Vec pieces.transcript.Entry) Abort)
  := do
  let i := Slice.len b
  let i1 ← pieces.transcript.Transcript.total_len self
  if i = i1
  then
    let v ← pieces.transcript.Transcript.cut_entries self b
    ok (core.result.Result.Ok v)
  else ok (core.result.Result.Err Abort.Malformed)

/-- [rime_earned::pieces::transcript::unpacked]: loop body 0:
    Source: 'rime-earned/src/pieces/transcript.rs' -/
@[rust_loop_body]
def _root_.rime_earned.pieces.transcript.unpacked_loop.body
  (b : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array Std.U32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U32 256#usize))) (alloc.vec.Vec (Array Std.U32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some l =>
    let i ← 736#usize * l
    let a ← mldsa.encode.unpack b i 23#u32
    let out1 ← alloc.vec.Vec.push out a
    ok (cont (iter1, out1))

/-- [rime_earned::pieces::transcript::unpacked]: loop 0:
    Source: 'rime-earned/src/pieces/transcript.rs' -/
@[rust_loop]
def _root_.rime_earned.pieces.transcript.unpacked_loop
  (iter : core.ops.range.Range Std.Usize) (b : Slice Std.U8)
  (out : alloc.vec.Vec (Array Std.U32 256#usize)) :
  Result (alloc.vec.Vec (Array Std.U32 256#usize))
  := do
  loop
    (fun (iter1, out1) => pieces.transcript.unpacked_loop.body b iter1 out1)
    (iter, out)

/-- [rime_earned::pieces::transcript::unpacked]:
    Source: 'rime-earned/src/pieces/transcript.rs' -/
def _root_.rime_earned.pieces.transcript.unpacked
  (b : Slice Std.U8) (k : Std.Usize) :
  Result (alloc.vec.Vec (Array Std.U32 256#usize))
  := do
  let out := alloc.vec.Vec.with_capacity (Array Std.U32 256#usize) k
  pieces.transcript.unpacked_loop { start := 0#usize, «end» := k } b out

/-- [rime_earned::pieces::transcript::{rime_earned::pieces::transcript::Transcript}::in_range]:
    Source: 'rime-earned/src/pieces/transcript.rs' -/
def _root_.rime_earned.pieces.transcript.Transcript.in_range
  (self : pieces.transcript.Transcript) (body : Slice Std.U8) :
  Result Bool
  := do
  let k ← params.Row.k2 self.d.row
  let v ← pieces.transcript.unpacked body k
  let x ←
    capped.wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes))) v
  let s := alloc.vec.Vec.deref x
  mldsa.verify.reduced s k

/-- [rime_earned::pieces::transcript::{rime_earned::pieces::transcript::Transcript}::shows]:
    Source: 'rime-earned/src/pieces/transcript.rs' -/
def _root_.rime_earned.pieces.transcript.Transcript.shows
  (self : pieces.transcript.Transcript) (j : Std.U16) (body : Slice Std.U8) :
  Result Bool
  := do
  let digest ← pieces.ramp.contribution self.d.did self.fourth j body
  let s ← lift (Array.to_slice digest)
  let i ← lift (core.convert.num.FromUsizeU16.from j)
  let i1 ← i - 1#usize
  let v ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      Std.U8)) self.commitments i1
  let s1 := alloc.vec.Vec.deref v
  let b ← capped.wipe.same s s1
  if b
  then pieces.transcript.Transcript.in_range self body
  else ok false

/-- [rime_earned::pieces::transcript::{rime_earned::pieces::transcript::Transcript}::opens]:
    Source: 'rime-earned/src/pieces/transcript.rs' -/
def _root_.rime_earned.pieces.transcript.Transcript.opens
  (self : pieces.transcript.Transcript) (j : Std.U16) (body : Slice Std.U8) :
  Result Bool
  := do
  let i ← lift (core.convert.num.FromUsizeU16.from j)
  let i1 ← i - 1#usize
  let pledge ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      Std.U8)) self.pledges i1
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)
      pledge { start := 64#usize }
  let digest ← pieces.ramp.coin_commitment self.d.did j s body
  let s1 ← lift (Array.to_slice digest)
  let s2 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)
      pledge { «end» := 64#usize }
  capped.wipe.same s1 s2

/-- [rime_earned::pieces::transcript::{rime_earned::pieces::transcript::Transcript}::passes]:
    Source: 'rime-earned/src/pieces/transcript.rs' -/
def _root_.rime_earned.pieces.transcript.Transcript.passes
  (self : pieces.transcript.Transcript) (j : Std.U16) (body : Slice Std.U8) :
  Result Bool
  := do
  match self.round with
  | 4#uscalar => pieces.transcript.Transcript.opens self j body
  | 7#uscalar => pieces.transcript.Transcript.shows self j body
  | _ => ok true

/-- [rime_earned::pieces::transcript::add_image]: loop body 0:
    Source: 'rime-earned/src/pieces/transcript.rs' -/
@[rust_loop_body]
def _root_.rime_earned.pieces.transcript.add_image_loop.body
  (x : alloc.vec.Vec (Array Std.U32 256#usize))
  (iter : core.ops.range.Range Std.Usize)
  (sum : Slice (Array Std.U32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.U32
    256#usize))) (Slice (Array Std.U32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some l =>
    let (a, index_mut_back) ← Slice.index_mut_usize sum l
    let a1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U32
        256#usize)) x l
    let a2 ← mldsa.ring.add_assign a a1
    let s := index_mut_back a2
    ok (cont (iter1, s))

/-- [rime_earned::pieces::transcript::add_image]: loop 0:
    Source: 'rime-earned/src/pieces/transcript.rs' -/
@[rust_loop]
def _root_.rime_earned.pieces.transcript.add_image_loop
  (iter : core.ops.range.Range Std.Usize)
  (sum : Slice (Array Std.U32 256#usize))
  (x : alloc.vec.Vec (Array Std.U32 256#usize)) :
  Result (Slice (Array Std.U32 256#usize))
  := do
  loop
    (fun (iter1, sum1) => pieces.transcript.add_image_loop.body x iter1 sum1)
    (iter, sum)

/-- [rime_earned::pieces::transcript::add_image]:
    Source: 'rime-earned/src/pieces/transcript.rs' -/
def _root_.rime_earned.pieces.transcript.add_image
  (sum : Slice (Array Std.U32 256#usize)) (b : Slice Std.U8) :
  Result (Slice (Array Std.U32 256#usize))
  := do
  let i := Slice.len sum
  let x ← pieces.transcript.unpacked b i
  let i1 := alloc.vec.Vec.len x
  pieces.transcript.add_image_loop { start := 0#usize, «end» := i1 } sum x

/-- [rime_earned::pieces::transcript::{rime_earned::pieces::transcript::Transcript}::publish]: loop body 0:
    Source: 'rime-earned/src/pieces/transcript.rs' -/
@[rust_loop_body]
def _root_.rime_earned.pieces.transcript.Transcript.publish_loop.body
  (entries : Slice pieces.transcript.Entry)
  (iter : core.ops.range.Range Std.Usize)
  (t : alloc.vec.Vec (Array Std.U32 256#usize))
  (digests : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U32 256#usize)) × (alloc.vec.Vec Std.U8)) ((alloc.vec.Vec (Array
    Std.U32 256#usize)) × (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (t, digests))
  | some a =>
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut t)
    let e ← Slice.index_usize entries a
    let s1 := alloc.vec.Vec.deref e.body
    let s2 ← pieces.transcript.add_image s s1
    let e1 ← Slice.index_usize entries a
    let s3 := alloc.vec.Vec.deref e1.body
    let a1 ← pieces.labels.opening s3
    let s4 ← lift (Array.to_slice a1)
    let digests1 ←
      alloc.vec.Vec.extend_from_slice core.clone.CloneU8 digests s4
    let t1 := deref_mut_back s2
    ok (cont (iter1, t1, digests1))

/-- [rime_earned::pieces::transcript::{rime_earned::pieces::transcript::Transcript}::publish]: loop 0:
    Source: 'rime-earned/src/pieces/transcript.rs' -/
@[rust_loop]
def _root_.rime_earned.pieces.transcript.Transcript.publish_loop
  (iter : core.ops.range.Range Std.Usize)
  (entries : Slice pieces.transcript.Entry)
  (t : alloc.vec.Vec (Array Std.U32 256#usize))
  (digests : alloc.vec.Vec Std.U8) :
  Result ((alloc.vec.Vec (Array Std.U32 256#usize)) × (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, t1, digests1) =>
      pieces.transcript.Transcript.publish_loop.body entries iter1 t1 digests1)
    (iter, t, digests)

/-- [rime_earned::pieces::transcript::{rime_earned::pieces::transcript::Transcript}::publish]:
    Source: 'rime-earned/src/pieces/transcript.rs' -/
def _root_.rime_earned.pieces.transcript.Transcript.publish
  (self : pieces.transcript.Transcript)
  (entries : Slice pieces.transcript.Entry) :
  Result pieces.transcript.Transcript
  := do
  let a := Array.repeat 256#usize 0#u32
  let i ← params.Row.k2 self.d.row
  let t ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneU32) a
      i
  let i1 := Slice.len entries
  let (t1, digests) ←
    pieces.transcript.Transcript.publish_loop { start := 0#usize, «end» := i1 }
      entries t (alloc.vec.Vec.new Std.U8)
  let (s, _) ← lift (alloc.vec.Vec.deref_mut t1)
  let s1 := alloc.vec.Vec.deref digests
  let (v, _) ← pieces.record.record self.d self.rho s self.salt s1
  let s2 := alloc.vec.Vec.deref v
  let a1 ← pieces.record.identifier self.d self.first s2
  ok { self with record := v, kid := a1 }

/-- [rime_earned::pieces::transcript::bodies]: loop body 0:
    Source: 'rime-earned/src/pieces/transcript.rs' -/
@[rust_loop_body]
def _root_.rime_earned.pieces.transcript.bodies_loop.body
  (entries : Slice pieces.transcript.Entry)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))) (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some a =>
    let e ← Slice.index_usize entries a
    let v ← alloc.vec.CloneVec.clone core.clone.CloneU8 e.body
    let out1 ← alloc.vec.Vec.push out v
    ok (cont (iter1, out1))

/-- [rime_earned::pieces::transcript::bodies]: loop 0:
    Source: 'rime-earned/src/pieces/transcript.rs' -/
@[rust_loop]
def _root_.rime_earned.pieces.transcript.bodies_loop
  (iter : core.ops.range.Range Std.Usize)
  (entries : Slice pieces.transcript.Entry)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, out1) => pieces.transcript.bodies_loop.body entries iter1
      out1)
    (iter, out)

/-- [rime_earned::pieces::transcript::bodies]:
    Source: 'rime-earned/src/pieces/transcript.rs' -/
def _root_.rime_earned.pieces.transcript.bodies
  (entries : Slice pieces.transcript.Entry) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  let i := Slice.len entries
  pieces.transcript.bodies_loop { start := 0#usize, «end» := i } entries
    (alloc.vec.Vec.new (alloc.vec.Vec Std.U8))

/-- [rime_earned::pieces::transcript::concat]: loop body 0:
    Source: 'rime-earned/src/pieces/transcript.rs' -/
@[rust_loop_body]
def _root_.rime_earned.pieces.transcript.concat_loop.body
  (list : Slice (alloc.vec.Vec Std.U8)) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some a =>
    let v ← Slice.index_usize list a
    let s := alloc.vec.Vec.deref v
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
    ok (cont (iter1, out1))

/-- [rime_earned::pieces::transcript::concat]: loop 0:
    Source: 'rime-earned/src/pieces/transcript.rs' -/
@[rust_loop]
def _root_.rime_earned.pieces.transcript.concat_loop
  (iter : core.ops.range.Range Std.Usize) (list : Slice (alloc.vec.Vec Std.U8))
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => pieces.transcript.concat_loop.body list iter1 out1)
    (iter, out)

/-- [rime_earned::pieces::transcript::concat]:
    Source: 'rime-earned/src/pieces/transcript.rs' -/
def _root_.rime_earned.pieces.transcript.concat
  (list : Slice (alloc.vec.Vec Std.U8)) : Result (alloc.vec.Vec Std.U8) := do
  let i := Slice.len list
  pieces.transcript.concat_loop { start := 0#usize, «end» := i } list
    (alloc.vec.Vec.new Std.U8)

/-- [rime_earned::pieces::transcript::{rime_earned::pieces::transcript::Transcript}::toss]:
    Source: 'rime-earned/src/pieces/transcript.rs' -/
def _root_.rime_earned.pieces.transcript.Transcript.toss
  (self : pieces.transcript.Transcript)
  (entries : Slice pieces.transcript.Entry) :
  Result pieces.transcript.Transcript
  := do
  let v ← pieces.transcript.bodies entries
  let s := alloc.vec.Vec.deref v
  let v1 ← pieces.transcript.concat s
  let s1 := alloc.vec.Vec.deref v1
  let both ← pieces.labels.salt self.d.did self.first s1
  let s2 ← lift (Array.to_slice both)
  let a ← pack.digest_at s2 0#usize
  let (s3, to_slice_mut_back) ← lift (Array.to_slice_mut self.rho)
  let s4 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)) both
      { start := 64#usize }
  let s5 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s3 s4
  let a1 := to_slice_mut_back s5
  let a2 ← rows.matrix_seed self.d.row a1
  ok { self with fourth := self.view, salt := a, rho := a2 }

/-- [rime_earned::pieces::transcript::first]:
    Source: 'rime-earned/src/pieces/transcript.rs' -/
def _root_.rime_earned.pieces.transcript.first
  (failed : Std.U16) (j : Std.U16) (passes : Bool) : Result Std.U16 := do
  if failed = 0#u16
  then if passes
       then ok failed
       else ok j
  else ok failed

/-- [rime_earned::pieces::transcript::{rime_earned::pieces::transcript::Transcript}::failing]: loop body 0:
    Source: 'rime-earned/src/pieces/transcript.rs' -/
@[rust_loop_body]
def _root_.rime_earned.pieces.transcript.Transcript.failing_loop.body
  (self : pieces.transcript.Transcript)
  (entries : Slice pieces.transcript.Entry)
  (iter : core.ops.range.Range Std.Usize) (failed : Std.U16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U16) Std.U16)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done failed)
  | some a =>
    let i ← lift (UScalar.cast .U16 a)
    let j ← i + 1#u16
    let e ← Slice.index_usize entries a
    let s := alloc.vec.Vec.deref e.body
    let b ← pieces.transcript.Transcript.passes self j s
    let failed1 ← pieces.transcript.first failed j b
    ok (cont (iter1, failed1))

/-- [rime_earned::pieces::transcript::{rime_earned::pieces::transcript::Transcript}::failing]: loop 0:
    Source: 'rime-earned/src/pieces/transcript.rs' -/
@[rust_loop]
def _root_.rime_earned.pieces.transcript.Transcript.failing_loop
  (iter : core.ops.range.Range Std.Usize) (self : pieces.transcript.Transcript)
  (entries : Slice pieces.transcript.Entry) (failed : Std.U16) :
  Result Std.U16
  := do
  loop
    (fun (iter1, failed1) => pieces.transcript.Transcript.failing_loop.body
      self entries iter1 failed1)
    (iter, failed)

/-- [rime_earned::pieces::transcript::{rime_earned::pieces::transcript::Transcript}::failing]:
    Source: 'rime-earned/src/pieces/transcript.rs' -/
def _root_.rime_earned.pieces.transcript.Transcript.failing
  (self : pieces.transcript.Transcript)
  (entries : Slice pieces.transcript.Entry) :
  Result Std.U16
  := do
  let i := Slice.len entries
  pieces.transcript.Transcript.failing_loop { start := 0#usize, «end» := i }
    self entries 0#u16

/-- [rime_earned::pieces::transcript::require]:
    Source: 'rime-earned/src/pieces/transcript.rs' -/
def _root_.rime_earned.pieces.transcript.require
  (failed : Std.U16) : Result (core.result.Result Unit Abort) := do
  if failed = 0#u16
  then ok (core.result.Result.Ok ())
  else ok (core.result.Result.Err (Abort.Party failed))

/-- [rime_earned::pieces::transcript::{rime_earned::pieces::transcript::Transcript}::close]:
    Source: 'rime-earned/src/pieces/transcript.rs' -/
def _root_.rime_earned.pieces.transcript.Transcript.close
  (self : pieces.transcript.Transcript) (all : Slice Std.U8)
  (entries : Slice pieces.transcript.Entry) :
  Result ((core.result.Result Unit Abort) × pieces.transcript.Transcript)
  := do
  let i ← pieces.transcript.Transcript.failing self entries
  let r ← pieces.transcript.require i
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let a ← pieces.labels.view self.view self.round all
    let self1 ←
      match self.round with
      | 1#uscalar =>
        do
        let v ← pieces.transcript.bodies entries
        ok { self with view := a, first := a, pledges := v }
      | 4#uscalar =>
        pieces.transcript.Transcript.toss { self with view := a } entries
      | 5#uscalar =>
        do
        let v ← pieces.transcript.bodies entries
        ok { self with view := a, commitments := v }
      | 7#uscalar =>
        pieces.transcript.Transcript.publish { self with view := a } entries
      | _ => ok { self with view := a }
    let i1 ← self1.round + 1#u8
    ok (core.result.Result.Ok (), { self1 with round := i1 })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame Abort) residual
    ok (r1, self)

/-- [rime_earned::pieces::transcript::{rime_earned::pieces::transcript::Transcript}::fits]:
    Source: 'rime-earned/src/pieces/transcript.rs' -/
def _root_.rime_earned.pieces.transcript.Transcript.fits
  (self : pieces.transcript.Transcript) (j : Std.U16) (entry : Slice Std.U8) :
  Result Bool
  := do
  let len ← pieces.transcript.Transcript.body_len self j
  let i := Slice.len entry
  let i1 ← len + capped.ext.SIGNATURE
  if i = i1
  then
    let a ← pieces.transcript.Transcript.over self
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) entry
        { «end» := len }
    let s1 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) entry
        { start := len }
    pieces.describe.Description.signed self.d a self.round j s s1
  else ok false

end rime_earned
