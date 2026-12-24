-- Written by code/translate.sh from the crate rime. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Rime.Types
import Rust.Rime.Ext
import Rust.Rime.Funs.Accept
import Rust.Rime.Funs.Arith
import Rust.Rime.Funs.Audit
import Rust.Rime.Funs.Frame
import Rust.Rime.Funs.Group
import Rust.Rime.Funs.Pack
import Rust.Rime.Funs.Params
import Rust.Rime.Funs.Rule
import Rust.Rime.Funs.Sample
import Rust.Rime.Funs.Session
import Rust.Rime.Funs.Sets
import Rust.Rime.Funs.Share
import Rust.Rime.Funs.Spread
import Rust.Rime.Funs.Wipe
import Rust.Rime.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace rime

variable [X : Ext]

/-- [rime::open::{rime::open::OpenRequest}::signers]:
    Source: 'rime/src/open.rs' -/
def _root_.rime.open.OpenRequest.impl.signers
  (self : open.OpenRequest) : Result Std.U16 := do
  ok self.signers

/-- [rime::open::{rime::open::OpenRequest}::context]:
    Source: 'rime/src/open.rs' -/
def _root_.rime.open.OpenRequest.context
  (self : open.OpenRequest) : Result (Slice Std.U8) := do
  ok (alloc.vec.Vec.deref self.ctx)

/-- [rime::open::{rime::open::OpenRequest}::message]:
    Source: 'rime/src/open.rs' -/
def _root_.rime.open.OpenRequest.message
  (self : open.OpenRequest) : Result (Slice Std.U8) := do
  ok (alloc.vec.Vec.deref self.msg)

/-- [rime::open::{rime::session::Signer}::open_offer]: loop body 0:
    Source: 'rime/src/open.rs' -/
@[rust_loop_body]
def _root_.rime.open.Signer.open_offer_loop.body
  (self : session.Signer) (r : params.Row) (a : Array Std.U8 64#usize)
  (a1 : Array Std.U8 64#usize) (a2 : Array Std.U8 64#usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (m : mldsa.ring.Matrix)
  (v1 : alloc.vec.Vec (alloc.vec.Vec (Array Std.I32 256#usize)))
  (v2 : alloc.vec.Vec Std.U8) (s : mldsa.params.Set)
  (o : Option mldsa.verify.PublicKey) (a3 : Array Std.U8 64#usize)
  (t : steer.Table) (s1 : gauss.Shape) (v3 : alloc.vec.Vec gauss.Shape)
  (v4 : alloc.vec.Vec (Array Std.U64 64#usize))
  (v5 : alloc.vec.Vec gauss.Shape) (v6 : alloc.vec.Vec gauss.Shape)
  (iter : core.ops.range.Range Std.Usize)
  (seeds : wipe.Wiped (alloc.vec.Vec (Array Std.U8 136#usize)))
  (list : wipe.Wiped (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (wipe.Wiped
    (alloc.vec.Vec (Array Std.U8 136#usize))) × (wipe.Wiped (alloc.vec.Vec
    Std.U8))) ((wipe.Wiped (alloc.vec.Vec (Array Std.U8 136#usize))) ×
    (wipe.Wiped (alloc.vec.Vec Std.U8))))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done (seeds, list))
  | some j =>
    let a4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        136#usize)) seeds j
    let s2 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) a4
        { «end» := 48#usize }
    let w ←
      audit.nonce_seed
        {
          row := r,
          pid := a,
          gid := a1,
          sid := a2,
          ids := v,
          a := m,
          images := v1,
          pk := v2,
          set := s,
          «public» := o,
          tr := a3,
          steer := t,
          piece := s1,
          nonce := v3,
          trials := v4,
          blur := v5,
          wide := v6
        } self.share.i j s2
    let s3 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) w
        { «end» := 64#usize }
    let v7 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 list s3
    let a5 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        136#usize)) seeds j
    let s4 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) a5
        { start := 48#usize, «end» := 96#usize }
    let w1 ←
      audit.coin_seed
        {
          row := r,
          pid := a,
          gid := a1,
          sid := a2,
          ids := v,
          a := m,
          images := v1,
          pk := v2,
          set := s,
          «public» := o,
          tr := a3,
          steer := t,
          piece := s1,
          nonce := v3,
          trials := v4,
          blur := v5,
          wide := v6
        } self.share.i j s4
    let s5 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) w1
        { «end» := 64#usize }
    let v8 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v7 s5
    ok (cont (iter1, seeds, v8))

/-- [rime::open::{rime::session::Signer}::open_offer]: loop 0:
    Source: 'rime/src/open.rs' -/
@[rust_loop]
def _root_.rime.open.Signer.open_offer_loop
  (self : session.Signer) (iter : core.ops.range.Range Std.Usize)
  (r : params.Row) (a : Array Std.U8 64#usize) (a1 : Array Std.U8 64#usize)
  (a2 : Array Std.U8 64#usize) (v : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (m : mldsa.ring.Matrix)
  (v1 : alloc.vec.Vec (alloc.vec.Vec (Array Std.I32 256#usize)))
  (v2 : alloc.vec.Vec Std.U8) (s : mldsa.params.Set)
  (o : Option mldsa.verify.PublicKey) (a3 : Array Std.U8 64#usize)
  (t : steer.Table) (s1 : gauss.Shape) (v3 : alloc.vec.Vec gauss.Shape)
  (v4 : alloc.vec.Vec (Array Std.U64 64#usize))
  (v5 : alloc.vec.Vec gauss.Shape) (v6 : alloc.vec.Vec gauss.Shape)
  (seeds : wipe.Wiped (alloc.vec.Vec (Array Std.U8 136#usize)))
  (list : wipe.Wiped (alloc.vec.Vec Std.U8)) :
  Result ((wipe.Wiped (alloc.vec.Vec (Array Std.U8 136#usize))) × (wipe.Wiped
    (alloc.vec.Vec Std.U8)))
  := do
  loop
    (fun (iter1, seeds1, list1) => open.Signer.open_offer_loop.body self r a a1
      a2 v m v1 v2 s o a3 t s1 v3 v4 v5 v6 iter1 seeds1 list1)
    (iter, seeds, list)

/-- [rime::open::{rime::session::Signer}::open_offer]:
    Source: 'rime/src/open.rs' -/
def _root_.rime.open.Signer.open_offer
  (self : session.Signer) (fresh : Array Std.U8 48#usize) :
  Result (core.result.Result (open.OpenOffer × (alloc.vec.Vec Std.U8)) Abort)
  := do
  let f ← params.Row.form self.g.row
  let b ←
    core.cmp.PartialEq.ne.trait_default params.Form.Insts.CoreCmpPartialEqForm
      f params.Form.Open
  if b
  then ok (core.result.Result.Err Abort.Refused)
  else
    let s ←
      lift (Array.to_slice
        (Array.make 5#usize [ 111#u8, 102#u8, 102#u8, 101#u8, 114#u8 ]))
    let f1 ← frame.h self.g.row s
    let s1 ← lift (Array.to_slice self.g.gid)
    let f2 ← frame.Framed.part f1 s1
    let f3 ← frame.Framed.word f2 self.share.i
    let s2 ← lift (Array.to_slice fresh)
    let f4 ← frame.Framed.part f3 s2
    let label ← frame.Framed.secret 64#usize f4
    let a := self.share.key
    let i ← audit.nonces self.g
    let seeds ← hash.f a frame.SEED 0#u32 i label
    let i1 ← audit.nonces self.g
    let i2 ← 128#usize * i1
    let v := alloc.vec.Vec.with_capacity Std.U8 i2
    let list ←
      wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v
    let i3 ← audit.nonces self.g
    let (seeds1, list1) ←
      open.Signer.open_offer_loop self { start := 0#usize, «end» := i3 }
        self.g.row self.g.pid self.g.gid self.g.sid self.g.ids self.g.a
        self.g.images self.g.pk self.g.set self.g.public self.g.tr self.g.steer
        self.g.piece self.g.nonce self.g.trials self.g.blur self.g.wide seeds
        list
    let s3 := alloc.vec.Vec.deref list1
    let a1 ← audit.handle self.g s3
    let hd ←
      ct.open (Array.Insts.CoreMarkerCopy 64#usize core.marker.CopyU8) a1
    let o ← session.Signer.owner self
    let s4 ← lift (Array.to_slice hd)
    let v1 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s4
    ok (core.result.Result.Ok
      ({ owner := o, hd, seeds := seeds1, list := list1 }, v1))

/-- [rime::open::{rime::session::Signer}::open_nonces]: loop body 0:
    Source: 'rime/src/open.rs' -/
@[rust_loop_body]
def _root_.rime.open.Signer.open_nonces_loop.body
  (self : session.Signer) (s : Std.U16) (tk : Array Std.U8 64#usize)
  (seeds : Slice (Array Std.U8 136#usize)) (s1 : params.Suite) (b : Bool)
  (b1 : Bool) (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.I32) (i3 : Std.Usize)
  (i4 : Std.Usize) (i5 : Std.I128) (i6 : Std.I64) (i7 : Std.I64) (i8 : Std.U16)
  (i9 : Std.U16) (a : Array Std.U64 2#usize) (i10 : Std.Usize) (i11 : Std.U64)
  (i12 : Std.I64) (i13 : Std.I64) (i14 : Std.I64) (i15 : Std.U64)
  (v : alloc.vec.Vec params.Place) (a1 : Array Std.I64 7#usize)
  (a2 : Array Std.U64 4#usize) (v1 : alloc.vec.Vec Std.U8)
  (a3 : Array Std.Usize 2#usize) (a4 : Array Std.I64 5#usize)
  (a5 : Array Std.U8 64#usize) (a6 : Array Std.U8 64#usize)
  (a7 : Array Std.U8 64#usize) (v2 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (m : mldsa.ring.Matrix)
  (v3 : alloc.vec.Vec (alloc.vec.Vec (Array Std.I32 256#usize)))
  (v4 : alloc.vec.Vec Std.U8) (s2 : mldsa.params.Set)
  (o : Option mldsa.verify.PublicKey) (a8 : Array Std.U8 64#usize)
  (t : steer.Table) (s3 : gauss.Shape) (v5 : alloc.vec.Vec gauss.Shape)
  (v6 : alloc.vec.Vec (Array Std.U64 64#usize))
  (v7 : alloc.vec.Vec gauss.Shape) (v8 : alloc.vec.Vec gauss.Shape)
  (iter : core.ops.range.Range Std.Usize)
  (nonces : alloc.vec.Vec (wipe.Wiped arith.Pair)) (good : Bool)
  (highs : wipe.Wiped (alloc.vec.Vec (Array Std.I32 256#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (wipe.Wiped arith.Pair)) × Bool × (wipe.Wiped (alloc.vec.Vec (Array Std.I32
    256#usize)))) ((alloc.vec.Vec (wipe.Wiped arith.Pair)) × (wipe.Wiped
    (alloc.vec.Vec (Array Std.I32 256#usize))) × Bool))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done (nonces, highs, good))
  | some j =>
    let a9 ← Slice.index_usize seeds j
    let s4 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) a9
        { «end» := 48#usize }
    let opened ←
      audit.nonce_seed
        {
          row :=
            {
              suite := s1,
              bound := b,
              wanted := b1,
              level :=
                {
                  k := i,
                  l := i1,
                  eta := i2,
                  tau := i3,
                  hash := i4,
                  spread := i5,
                  cap := i6,
                  filter := i7
                },
              t := i8,
              n := i9,
              piece := a,
              attempts := i10,
              hidden := i11,
              tilt := i12,
              off := i13,
              filter := i14,
              d := i15,
              places := v,
              estimate := a1,
              wide := a2,
              bases := v1,
              modes := a3,
              shape := a4
            },
          pid := a5,
          gid := a6,
          sid := a7,
          ids := v2,
          a := m,
          images := v3,
          pk := v4,
          set := s2,
          «public» := o,
          tr := a8,
          steer := t,
          piece := s3,
          nonce := v5,
          trials := v6,
          blur := v7,
          wide := v8
        } self.share.i j s4
    let i16 ←
      params.Row.at
        {
          suite := s1,
          bound := b,
          wanted := b1,
          level :=
            {
              k := i,
              l := i1,
              eta := i2,
              tau := i3,
              hash := i4,
              spread := i5,
              cap := i6,
              filter := i7
            },
          t := i8,
          n := i9,
          piece := a,
          attempts := i10,
          hidden := i11,
          tilt := i12,
          off := i13,
          filter := i14,
          d := i15,
          places := v,
          estimate := a1,
          wide := a2,
          bases := v1,
          modes := a3,
          shape := a4
        } s self.share.i
    let (y, drawn) ←
      audit.nonce
        {
          row :=
            {
              suite := s1,
              bound := b,
              wanted := b1,
              level :=
                {
                  k := i,
                  l := i1,
                  eta := i2,
                  tau := i3,
                  hash := i4,
                  spread := i5,
                  cap := i6,
                  filter := i7
                },
              t := i8,
              n := i9,
              piece := a,
              attempts := i10,
              hidden := i11,
              tilt := i12,
              off := i13,
              filter := i14,
              d := i15,
              places := v,
              estimate := a1,
              wide := a2,
              bases := v1,
              modes := a3,
              shape := a4
            },
          pid := a5,
          gid := a6,
          sid := a7,
          ids := v2,
          a := m,
          images := v3,
          pk := v4,
          set := s2,
          «public» := o,
          tr := a8,
          steer := t,
          piece := s3,
          nonce := v5,
          trials := v6,
          blur := v7,
          wide := v8
        } i16 j opened tk
    let v9 ←
      session.put_highs
        {
          row :=
            {
              suite := s1,
              bound := b,
              wanted := b1,
              level :=
                {
                  k := i,
                  l := i1,
                  eta := i2,
                  tau := i3,
                  hash := i4,
                  spread := i5,
                  cap := i6,
                  filter := i7
                },
              t := i8,
              n := i9,
              piece := a,
              attempts := i10,
              hidden := i11,
              tilt := i12,
              off := i13,
              filter := i14,
              d := i15,
              places := v,
              estimate := a1,
              wide := a2,
              bases := v1,
              modes := a3,
              shape := a4
            },
          pid := a5,
          gid := a6,
          sid := a7,
          ids := v2,
          a := m,
          images := v3,
          pk := v4,
          set := s2,
          «public» := o,
          tr := a8,
          steer := t,
          piece := s3,
          nonce := v5,
          trials := v6,
          blur := v7,
          wide := v8
        } y highs
    let good1 ← core.hint.black_box (good && drawn)
    let nonces1 ← alloc.vec.Vec.push nonces y
    ok (cont (iter1, nonces1, good1, v9))

/-- [rime::open::{rime::session::Signer}::open_nonces]: loop 0:
    Source: 'rime/src/open.rs' -/
@[rust_loop]
def _root_.rime.open.Signer.open_nonces_loop
  (self : session.Signer) (iter : core.ops.range.Range Std.Usize) (s : Std.U16)
  (tk : Array Std.U8 64#usize) (seeds : Slice (Array Std.U8 136#usize))
  (s1 : params.Suite) (b : Bool) (b1 : Bool) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.I32) (i3 : Std.Usize) (i4 : Std.Usize) (i5 : Std.I128)
  (i6 : Std.I64) (i7 : Std.I64) (i8 : Std.U16) (i9 : Std.U16)
  (a : Array Std.U64 2#usize) (i10 : Std.Usize) (i11 : Std.U64) (i12 : Std.I64)
  (i13 : Std.I64) (i14 : Std.I64) (i15 : Std.U64)
  (v : alloc.vec.Vec params.Place) (a1 : Array Std.I64 7#usize)
  (a2 : Array Std.U64 4#usize) (v1 : alloc.vec.Vec Std.U8)
  (a3 : Array Std.Usize 2#usize) (a4 : Array Std.I64 5#usize)
  (a5 : Array Std.U8 64#usize) (a6 : Array Std.U8 64#usize)
  (a7 : Array Std.U8 64#usize) (v2 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (m : mldsa.ring.Matrix)
  (v3 : alloc.vec.Vec (alloc.vec.Vec (Array Std.I32 256#usize)))
  (v4 : alloc.vec.Vec Std.U8) (s2 : mldsa.params.Set)
  (o : Option mldsa.verify.PublicKey) (a8 : Array Std.U8 64#usize)
  (t : steer.Table) (s3 : gauss.Shape) (v5 : alloc.vec.Vec gauss.Shape)
  (v6 : alloc.vec.Vec (Array Std.U64 64#usize))
  (v7 : alloc.vec.Vec gauss.Shape) (v8 : alloc.vec.Vec gauss.Shape)
  (nonces : alloc.vec.Vec (wipe.Wiped arith.Pair)) (good : Bool)
  (highs : wipe.Wiped (alloc.vec.Vec (Array Std.I32 256#usize))) :
  Result ((alloc.vec.Vec (wipe.Wiped arith.Pair)) × (wipe.Wiped (alloc.vec.Vec
    (Array Std.I32 256#usize))) × Bool)
  := do
  loop
    (fun (iter1, nonces1, good1, highs1) => open.Signer.open_nonces_loop.body
      self s tk seeds s1 b b1 i i1 i2 i3 i4 i5 i6 i7 i8 i9 a i10 i11 i12 i13
      i14 i15 v a1 a2 v1 a3 a4 a5 a6 a7 v2 m v3 v4 s2 o a8 t s3 v5 v6 v7 v8
      iter1 nonces1 good1 highs1)
    (iter, nonces, good, highs)

/-- [rime::open::{rime::session::Signer}::open_nonces]:
    Source: 'rime/src/open.rs' -/
def _root_.rime.open.Signer.open_nonces
  (self : session.Signer) (s : Std.U16) (tk : Array Std.U8 64#usize)
  (seeds : Slice (Array Std.U8 136#usize)) :
  Result ((alloc.vec.Vec (wipe.Wiped arith.Pair)) × (wipe.Wiped (alloc.vec.Vec
    (Array Std.I32 256#usize))) × Bool)
  := do
  let i := Slice.len seeds
  let i1 ← self.g.row.level.k * i
  let v := alloc.vec.Vec.with_capacity (Array Std.I32 256#usize) i1
  let highs ←
    wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
      I32.Insts.ZeroizeDefaultIsZeroes))) v
  let i2 := Slice.len seeds
  open.Signer.open_nonces_loop self { start := 0#usize, «end» := i2 } s tk
    seeds self.g.row.suite self.g.row.bound self.g.row.wanted
    self.g.row.level.k self.g.row.level.l self.g.row.level.eta
    self.g.row.level.tau self.g.row.level.hash self.g.row.level.spread
    self.g.row.level.cap self.g.row.level.filter self.g.row.t self.g.row.n
    self.g.row.piece self.g.row.attempts self.g.row.hidden self.g.row.tilt
    self.g.row.off self.g.row.filter self.g.row.d self.g.row.places
    self.g.row.estimate self.g.row.wide self.g.row.bases self.g.row.modes
    self.g.row.shape self.g.pid self.g.gid self.g.sid self.g.ids self.g.a
    self.g.images self.g.pk self.g.set self.g.public self.g.tr self.g.steer
    self.g.piece self.g.nonce self.g.trials self.g.blur self.g.wide
    (alloc.vec.Vec.new (wipe.Wiped arith.Pair)) true highs

/-- [rime::open::{rime::session::Signer}::open_commit]:
    Source: 'rime/src/open.rs' -/
def _root_.rime.open.Signer.open_commit
  (self : session.Signer) (o : open.OpenOffer) (request : Slice Std.U8)
  (fresh : Array Std.U8 48#usize) :
  Result (core.result.Result (open.OpenCommitted × open.OpenOffer ×
    (alloc.vec.Vec Std.U8)) Abort)
  := do
  let r ← pack.Reader.new Abort.Malformed
  let (r1, r2) ← pack.Reader.array 64#usize r request
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (r3, r4) ← pack.Reader.array 32#usize r2 request
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let (r5, r6) ← pack.Reader.word r4 request
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r5
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let r7 ← pack.Reader.done r6 request
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r7
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let b ← sets.quorum self.g.row.t self.g.row.n val2 self.share.i
          if b
          then
            let b1 ←
              core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 val
                o.hd
            if b1
            then ok (core.result.Result.Err Abort.Refused)
            else
              let b2 ← session.Signer.owns self o.owner
              if b2
              then
                let r8 ← open.Signer.open_offer self fresh
                let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r8
                match cf4 with
                | core.ops.control_flow.ControlFlow.Continue val3 =>
                  let (next, next_hd) := val3
                  let tk ← audit.token self.g self.share.i val val1 val2
                  let v := o.seeds
                  let s := alloc.vec.Vec.deref v
                  let (nonces, highs, good) ←
                    open.Signer.open_nonces self val2 tk s
                  let s1 ←
                    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                      gauss.Shape) self.g.blur 0#usize
                  let a := self.share.key
                  let (blur, drawn) ←
                    sample.gaussian self.g.row.level s1 a frame.BLUR tk
                  let b3 ← core.hint.black_box (good && drawn)
                  let b4 ← ct.open core.core.marker.CopyBool b3
                  if b4
                  then
                    let w ← hash.f a frame.TAG 2#u32 1#usize tk
                    let a1 ←
                      alloc.vec.Vec.index
                        (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
                        136#usize)) w 0#usize
                    let s2 ← lift (Array.to_slice a1)
                    let sd ← wipe.cut 48#usize s2 0#usize
                    let s3 ←
                      core.array.Array.index (core.ops.index.IndexSlice
                        (core.slice.index.SliceIndexRangeFullSlice Std.U8)) sd
                        ()
                    let stream ← audit.commitment self.g self.share.i val2 s3
                    let s4 ←
                      alloc.vec.Vec.index
                        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)
                        stream { start := 64#usize }
                    let i ← params.Row.bits self.g.row
                    let i1 := alloc.vec.Vec.len highs
                    let v1 ← pack.take s4 i i1
                    let sw ←
                      wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
                        (Array.Insts.ZeroizeZeroize 256#usize
                        (zeroize.Zeroize.Blanket
                        I32.Insts.ZeroizeDefaultIsZeroes))) v1
                    let s5 := alloc.vec.Vec.deref highs
                    let i2 ← params.Row.bits self.g.row
                    let (s6, deref_mut_back) ←
                      lift (alloc.vec.Vec.deref_mut sw)
                    let s7 ← pack.add_wrapped 1#i32 s5 i2 s6
                    let cm := Array.repeat 64#usize 0#u8
                    let (s8, to_slice_mut_back) ← lift (Array.to_slice_mut cm)
                    let s9 ←
                      alloc.vec.Vec.index
                        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)
                        stream { «end» := 64#usize }
                    let s10 ←
                      core.slice.Slice.copy_from_slice core.marker.CopyU8 s8 s9
                    let cm1 := to_slice_mut_back s10
                    let cm2 ←
                      ct.open (Array.Insts.CoreMarkerCopy 64#usize
                        core.marker.CopyU8) cm1
                    let s11 ← lift (Array.to_slice cm2)
                    let out ← alloc.slice.Slice.to_vec core.clone.CloneU8 s11
                    let v2 := deref_mut_back s7
                    let s12 := alloc.vec.Vec.deref v2
                    let i3 ← params.Row.bits self.g.row
                    let out1 ← pack.put out s12 i3
                    let v3 := o.list
                    let s13 := alloc.vec.Vec.deref v3
                    let out2 ←
                      alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1
                        s13
                    let s14 := alloc.vec.Vec.deref next_hd
                    let out3 ←
                      alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out2
                        s14
                    ok (core.result.Result.Ok
                      ({
                         owner := o.owner,
                         hd := val,
                         s := val2,
                         tk,
                         seeds := o.seeds,
                         nonces,
                         highs := highs,
                         blur,
                         sd := sd,
                         cm := cm2
                       }, next, out3))
                  else ok (core.result.Result.Err Abort.Nobody)
                | core.ops.control_flow.ControlFlow.Break residual =>
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    (open.OpenCommitted × open.OpenOffer × (alloc.vec.Vec
                    Std.U8)) (core.convert.FromSame Abort) residual
              else ok (core.result.Result.Err Abort.Refused)
          else ok (core.result.Result.Err Abort.Malformed)
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (open.OpenCommitted × open.OpenOffer × (alloc.vec.Vec Std.U8))
            (core.convert.FromSame Abort) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (open.OpenCommitted × open.OpenOffer × (alloc.vec.Vec Std.U8))
          (core.convert.FromSame Abort) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (open.OpenCommitted × open.OpenOffer × (alloc.vec.Vec Std.U8))
        (core.convert.FromSame Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (open.OpenCommitted × open.OpenOffer × (alloc.vec.Vec Std.U8))
      (core.convert.FromSame Abort) residual

/-- [rime::open::{rime::session::Signer}::read_open_reveal]:
    Source: 'rime/src/open.rs' -/
def _root_.rime.open.Signer.read_open_reveal
  (self : session.Signer) (c : open.OpenCommitted) (request : Slice Std.U8) :
  Result (core.result.Result open.OpenRequest Abort)
  := do
  let r ← pack.Reader.new Abort.Malformed
  let (r1, r2) ← pack.Reader.array 64#usize r request
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (r3, r4) ← pack.Reader.array 32#usize r2 request
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let i ← lift (core.convert.num.FromUsizeU16.from self.g.row.t)
      let i1 ← 64#usize * i
      let (r5, r6) ← pack.Reader.take r4 request i1
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r5
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let i2 ← params.Row.part_len self.g.row
        let i3 ← i2 * self.g.row.attempts
        let (r7, r8) ← pack.Reader.take r6 request i3
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r7
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue val3 =>
          let (r9, r10) ← pack.Reader.byte r8 request
          let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r9
          match cf4 with
          | core.ops.control_flow.ControlFlow.Continue val4 =>
            let i4 ← core.convert.IntoFrom.into core.convert.FromUsizeU8 val4
            let (r11, r12) ← pack.Reader.take r10 request i4
            let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r11
            match cf5 with
            | core.ops.control_flow.ControlFlow.Continue val5 =>
              let (r13, _) ← pack.Reader.rest r12 request
              let cf6 ← core.result.Result.Insts.CoreOpsTry.branch r13
              match cf6 with
              | core.ops.control_flow.ControlFlow.Continue val6 =>
                let i5 ← sets.place c.s self.share.i
                let «at» ← 64#usize * i5
                let b ←
                  core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8
                    val c.hd
                if b
                then ok (core.result.Result.Err Abort.Refused)
                else
                  let b1 ← session.Signer.owns self c.owner
                  if b1
                  then
                    let i6 ← «at» + 64#usize
                    let s ←
                      alloc.vec.Vec.index
                        (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
                        val2 { start := «at», «end» := i6 }
                    let s1 ← lift (Array.to_slice c.cm)
                    let b2 ← wipe.same s s1
                    if b2
                    then
                      ok (core.result.Result.Ok
                        {
                          c,
                          aud := val1,
                          cms := val2,
                          sum := val3,
                          signers := c.s,
                          ctx := val5,
                          msg := val6
                        })
                    else ok (core.result.Result.Err Abort.Coordinator)
                  else ok (core.result.Result.Err Abort.Refused)
              | core.ops.control_flow.ControlFlow.Break residual =>
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  open.OpenRequest (core.convert.FromSame Abort) residual
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                open.OpenRequest (core.convert.FromSame Abort) residual
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              open.OpenRequest (core.convert.FromSame Abort) residual
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            open.OpenRequest (core.convert.FromSame Abort) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          open.OpenRequest (core.convert.FromSame Abort) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        open.OpenRequest (core.convert.FromSame Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      open.OpenRequest (core.convert.FromSame Abort) residual

/-- [rime::open::{rime::session::Signer}::open_reveal]: loop body 0:
    Source: 'rime/src/open.rs' -/
@[rust_loop_body]
def _root_.rime.open.Signer.open_reveal_loop.body
  (audited : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (w : wipe.Wiped (alloc.vec.Vec (Array Std.U8 136#usize)))
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (wipe.Wiped
    (alloc.vec.Vec (Array Std.U8 136#usize))) × (alloc.vec.Vec Std.U8))
    ((wipe.Wiped (alloc.vec.Vec (Array Std.U8 136#usize))) × (alloc.vec.Vec
    Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (w, out))
  | some m =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        audited m
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        136#usize)) w i
    let s ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) a
        { «end» := 48#usize }
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
    ok (cont (iter1, w, out1))

/-- [rime::open::{rime::session::Signer}::open_reveal]: loop 0:
    Source: 'rime/src/open.rs' -/
@[rust_loop]
def _root_.rime.open.Signer.open_reveal_loop
  (iter : core.ops.range.Range Std.Usize)
  (w : wipe.Wiped (alloc.vec.Vec (Array Std.U8 136#usize)))
  (audited : alloc.vec.Vec Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result ((wipe.Wiped (alloc.vec.Vec (Array Std.U8 136#usize))) ×
    (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, w1, out1) => open.Signer.open_reveal_loop.body audited iter1
      w1 out1)
    (iter, w, out)

/-- [rime::open::{rime::session::Signer}::open_reveal]:
    Source: 'rime/src/open.rs' -/
def _root_.rime.open.Signer.open_reveal
  (self : session.Signer) (q : open.OpenRequest) (gid : Array Std.U8 64#usize)
  (signers : Std.U16) (ctx : Slice Std.U8) (msg : Slice Std.U8) :
  Result (core.result.Result (open.OpenRevealed × (alloc.vec.Vec Std.U8))
    Abort)
  := do
  let b ← session.Signer.serves self gid q.c.owner
  if b
  then
    let s := alloc.vec.Vec.deref q.ctx
    let s1 := alloc.vec.Vec.deref q.msg
    let b1 ← session.approves signers ctx msg q.signers s s1
    if b1
    then
      let s2 := alloc.vec.Vec.deref q.ctx
      let s3 := alloc.vec.Vec.deref q.msg
      let mu ← group.Group.mu self.g s2 s3
      let s4 := alloc.vec.Vec.deref q.cms
      let s5 := alloc.vec.Vec.deref q.sum
      let ssid ← audit.session_id self.g mu q.c.s q.aud s4 s5
      let live ← audit.live self.g q.aud
      let i ← audit.nonces self.g
      let s6 := alloc.vec.Vec.deref live
      let audited ← audit.others i s6
      let a := self.share.key
      let w ← hash.f a frame.TAG 3#u32 1#usize q.c.tk
      let a1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
          Std.U8 136#usize)) w 0#usize
      let s7 ← lift (Array.to_slice a1)
      let rnd ← wipe.cut 32#usize s7 0#usize
      let a2 := self.share.session
      let o ← audit.sign_session self.g self.share.i ssid a2 rnd
      match o with
      | none => ok (core.result.Result.Err Abort.Nobody)
      | some sig =>
        let i1 ← 1#usize + audit.AUDITS
        let i2 ← 48#usize * i1
        let i3 ← i2 + params.SIGNATURE
        let out := alloc.vec.Vec.with_capacity Std.U8 i3
        let a3 := q.c.sd
        let s8 ←
          core.array.Array.index (core.ops.index.IndexSlice
            (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a3 ()
        let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s8
        let (w1, out2) ←
          open.Signer.open_reveal_loop
            { start := 0#usize, «end» := audit.AUDITS } q.c.seeds audited out1
        let s9 := alloc.vec.Vec.deref sig
        let out3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out2 s9
        ok (core.result.Result.Ok
          ({
             c := { q.c with seeds := w1 },
             mu,
             ssid,
             live,
             cms := q.cms,
             sum := q.sum
           }, out3))
    else ok (core.result.Result.Err Abort.Refused)
  else ok (core.result.Result.Err Abort.Refused)

/-- [rime::open::{rime::session::Signer}::open_pads]: loop body 0:
    Source: 'rime/src/open.rs' -/
@[rust_loop_body]
def _root_.rime.open.Signer.open_pads_loop.body
  (self : session.Signer) (i : Std.U16) (v : alloc.vec.Vec Std.Usize)
  (v1 : alloc.vec.Vec Std.U8) (sds : Slice Std.U8)
  (signers : alloc.vec.Vec Std.U16) (iter : core.ops.range.Range Std.Usize)
  (pads : alloc.vec.Vec (wipe.Wiped (alloc.vec.Vec Std.U8))) (failed : Std.U16)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (wipe.Wiped (alloc.vec.Vec Std.U8))) × Std.U16) ((alloc.vec.Vec (wipe.Wiped
    (alloc.vec.Vec Std.U8))) × Std.U16))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (pads, failed))
  | some m =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U16)
        signers m
    let i2 ← 48#usize * m
    let i3 ← 48#usize * m
    let i4 ← i3 + 48#usize
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) sds { start := i2, «end» := i4 }
    let stream ← audit.commitment self.g i1 i s
    let i5 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U16)
        signers m
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)
        stream { «end» := 64#usize }
    let i6 ← 64#usize * m
    let i7 ← 64#usize * m
    let i8 ← i7 + 64#usize
    let s2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
        v1 { start := i6, «end» := i8 }
    let b ← core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 s1 s2
    let failed1 ← sets.first failed i5 b
    let s3 := alloc.vec.Vec.deref stream
    let s4 := alloc.vec.Vec.deref v
    let w ← audit.live_pad self.g s3 s4
    let pads1 ← alloc.vec.Vec.push pads w
    ok (cont (iter1, pads1, failed1))

/-- [rime::open::{rime::session::Signer}::open_pads]: loop 0:
    Source: 'rime/src/open.rs' -/
@[rust_loop]
def _root_.rime.open.Signer.open_pads_loop
  (iter : core.ops.range.Range Std.Usize) (self : session.Signer) (i : Std.U16)
  (v : alloc.vec.Vec Std.Usize) (v1 : alloc.vec.Vec Std.U8)
  (sds : Slice Std.U8) (signers : alloc.vec.Vec Std.U16)
  (pads : alloc.vec.Vec (wipe.Wiped (alloc.vec.Vec Std.U8))) (failed : Std.U16)
  :
  Result ((alloc.vec.Vec (wipe.Wiped (alloc.vec.Vec Std.U8))) × Std.U16)
  := do
  loop
    (fun (iter1, pads1, failed1) => open.Signer.open_pads_loop.body self i v v1
      sds signers iter1 pads1 failed1)
    (iter, pads, failed)

/-- [rime::open::{rime::session::Signer}::open_pads]:
    Source: 'rime/src/open.rs' -/
def _root_.rime.open.Signer.open_pads
  (self : session.Signer) (r : open.OpenRevealed) (sds : Slice Std.U8) :
  Result (core.result.Result (alloc.vec.Vec (wipe.Wiped (alloc.vec.Vec
    Std.U8))) Abort)
  := do
  let signers ← sets.members r.c.s
  let i := alloc.vec.Vec.len signers
  let (pads, failed) ←
    open.Signer.open_pads_loop { start := 0#usize, «end» := i } self 
      r.c.s r.live r.cms sds signers (alloc.vec.Vec.new (wipe.Wiped
      (alloc.vec.Vec Std.U8))) 0#u16
  if failed = 0#u16
  then ok (core.result.Result.Ok pads)
  else ok (core.result.Result.Err Abort.Coordinator)

/-- [rime::open::{rime::session::Signer}::cosigned]: loop body 0:
    Source: 'rime/src/open.rs' -/
@[rust_loop_body]
def _root_.rime.open.Signer.cosigned_loop.body
  (g : group.Group) (a : Array Std.U8 64#usize) (sigs : Slice Std.U8)
  (others : alloc.vec.Vec Std.U16) (iter : core.ops.range.Range Std.Usize)
  (failed : Std.U16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U16) Std.U16)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done failed)
  | some m =>
    let i ← params.SIGNATURE * m
    let i1 ← m + 1#usize
    let i2 ← params.SIGNATURE * i1
    let sig ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) sigs { start := i, «end» := i2 }
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U16)
        others m
    let i4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U16)
        others m
    let b ← audit.signed_session g i4 a sig
    let failed1 ← sets.first failed i3 b
    ok (cont (iter1, failed1))

/-- [rime::open::{rime::session::Signer}::cosigned]: loop 0:
    Source: 'rime/src/open.rs' -/
@[rust_loop]
def _root_.rime.open.Signer.cosigned_loop
  (iter : core.ops.range.Range Std.Usize) (g : group.Group)
  (a : Array Std.U8 64#usize) (sigs : Slice Std.U8)
  (others : alloc.vec.Vec Std.U16) (failed : Std.U16) :
  Result Std.U16
  := do
  loop
    (fun (iter1, failed1) => open.Signer.cosigned_loop.body g a sigs others
      iter1 failed1)
    (iter, failed)

/-- [rime::open::{rime::session::Signer}::cosigned]:
    Source: 'rime/src/open.rs' -/
def _root_.rime.open.Signer.cosigned
  (self : session.Signer) (r : open.OpenRevealed) (sigs : Slice Std.U8) :
  Result (core.result.Result Unit Abort)
  := do
  let i ← self.share.i - 1#u16
  let i1 ← 1#u16 <<< i
  let i2 ← lift (~~~ i1)
  let i3 ← lift (r.c.s &&& i2)
  let others ← sets.members i3
  let i4 := alloc.vec.Vec.len others
  let failed ←
    open.Signer.cosigned_loop { start := 0#usize, «end» := i4 } self.g 
      r.ssid sigs others 0#u16
  if failed = 0#u16
  then ok (core.result.Result.Ok ())
  else ok (core.result.Result.Err Abort.Coordinator)

/-- [rime::open::{rime::session::Signer}::outcome]:
    Source: 'rime/src/open.rs' -/
def _root_.rime.open.Signer.outcome
  (self : session.Signer) (r : open.OpenRevealed) (v : open.Values)
  (j : Std.Usize) (p : steer.Pick) (o : open.Outcomes) :
  Result open.Outcomes
  := do
  let place ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice params.Place)
      self.g.row.places v.at
  let w ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (wipe.Wiped
      arith.Pair)) r.c.nonces j
  let p1 := v.share
  let w1 ← arith.times self.g.row.level p.c p1
  let q ← accept.energy w1
  let e ← accept.exponent 1#u64 place.ln_m w w1 q
  let v1 := r.c.seeds
  let a ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
      136#usize)) v1 j
  let s ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) a
      { start := 48#usize, «end» := 96#usize }
  let w2 ← audit.coin_seed self.g self.share.i j s
  let u ← audit.coin self.g self.share.i j w2 r.ssid
  let i ← params.Row.z self.g.row v.at
  let p2 := r.c.blur
  let i1 ← audit.blur p2 j
  let v2 := v.coins
  let i2 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) v2 j
  let code ← rule.rule place i v.table e q i1 u i2
  let s1 := alloc.vec.Vec.deref w.one
  let (s2, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut w1.one)
  let s3 ← arith.add_times 1#i32 s1 s2
  let v3 := deref_mut_back s3
  let s4 := alloc.vec.Vec.deref v3
  let s5 := alloc.vec.Vec.deref v.image
  let v4 := r.c.highs
  let i3 ← self.g.row.level.k * j
  let i4 ← j + 1#usize
  let i5 ← self.g.row.level.k * i4
  let s6 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice (Array
      Std.I32 256#usize)) v4 { start := i3, «end» := i5 }
  let res ← audit.residue self.g s4 p.c s5 s6
  let i6 ← lift (code &&& 1#u8)
  let i7 ← code >>> 1#i32
  let i8 ← lift (~~~ i7)
  let willing ← lift (i6 &&& i8)
  let s7 := alloc.vec.Vec.deref v3
  let s8 := alloc.vec.Vec.deref res
  let i9 ← spread.short place.v s7 s8
  let responds ← lift (willing &&& i9)
  let v5 := o.codes
  let i10 ← lift (willing ^^^ responds)
  let i11 ← i10 <<< 1#i32
  let i12 ← lift (code ^^^ i11)
  let v6 ← alloc.vec.Vec.push v5 i12
  let v7 := o.responses
  let s9 := alloc.vec.Vec.deref v3
  let v8 ← audit.put_response v7 s9
  let s10 := alloc.vec.Vec.deref v3
  let s11 := alloc.vec.Vec.deref res
  let s12 ← spread.Sums.add o.sums p.c s10 s11 responds
  ok { codes := v6, responses := v8, sums := s12 }

/-- [rime::open::{rime::session::Signer}::outcomes]: loop body 0:
    Source: 'rime/src/open.rs' -/
@[rust_loop_body]
def _root_.rime.open.Signer.outcomes_loop.body
  (s : params.Suite) (b : Bool) (b1 : Bool) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.I32) (i3 : Std.Usize) (i4 : Std.Usize) (i5 : Std.I128)
  (i6 : Std.I64) (i7 : Std.I64) (i8 : Std.U16) (i9 : Std.U16)
  (a : Array Std.U64 2#usize) (i10 : Std.Usize) (i11 : Std.U64) (i12 : Std.I64)
  (i13 : Std.I64) (i14 : Std.I64) (i15 : Std.U64)
  (v : alloc.vec.Vec params.Place) (a1 : Array Std.I64 7#usize)
  (a2 : Array Std.U64 4#usize) (v1 : alloc.vec.Vec Std.U8)
  (a3 : Array Std.Usize 2#usize) (a4 : Array Std.I64 5#usize)
  (a5 : Array Std.U8 64#usize) (a6 : Array Std.U8 64#usize)
  (a7 : Array Std.U8 64#usize) (v2 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (m : mldsa.ring.Matrix)
  (v3 : alloc.vec.Vec (alloc.vec.Vec (Array Std.I32 256#usize)))
  (v4 : alloc.vec.Vec Std.U8) (s1 : mldsa.params.Set)
  (o : Option mldsa.verify.PublicKey) (a8 : Array Std.U8 64#usize)
  (t : steer.Table) (s2 : gauss.Shape) (v5 : alloc.vec.Vec gauss.Shape)
  (v6 : alloc.vec.Vec (Array Std.U64 64#usize))
  (v7 : alloc.vec.Vec gauss.Shape) (v8 : alloc.vec.Vec gauss.Shape)
  (s3 : share.Share) (w : wipe.Wiped (Array Std.U8 32#usize))
  (a9 : Array Std.U8 64#usize) (r : open.OpenRevealed) (v9 : open.Values)
  (picks : Slice (Option steer.Pick)) (i16 : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (o1 : open.Outcomes) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × open.Outcomes)
    open.Outcomes)
  := do
  let (o2, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o2 with
  | none => ok (done o1)
  | some m1 =>
    let o3 ← Slice.index_usize picks m1
    match o3 with
    | none =>
      let v10 := o1.codes
      let v11 ← alloc.vec.Vec.push v10 0#u8
      let v12 := o1.responses
      let i17 ← 640#usize * i16
      let i18 ← m1 + 1#usize
      let i19 ← i17 * i18
      let v13 ← alloc.vec.Vec.resize core.clone.CloneU8 v12 i19 0#u8
      ok (cont (iter1, { o1 with codes := v11, responses := v13 }))
    | some p =>
      let i17 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
          r.live m1
      let o4 ←
        open.Signer.outcome
          {
            g :=
              {
                row :=
                  {
                    suite := s,
                    bound := b,
                    wanted := b1,
                    level :=
                      {
                        k := i,
                        l := i1,
                        eta := i2,
                        tau := i3,
                        hash := i4,
                        spread := i5,
                        cap := i6,
                        filter := i7
                      },
                    t := i8,
                    n := i9,
                    piece := a,
                    attempts := i10,
                    hidden := i11,
                    tilt := i12,
                    off := i13,
                    filter := i14,
                    d := i15,
                    places := v,
                    estimate := a1,
                    wide := a2,
                    bases := v1,
                    modes := a3,
                    shape := a4
                  },
                pid := a5,
                gid := a6,
                sid := a7,
                ids := v2,
                a := m,
                images := v3,
                pk := v4,
                set := s1,
                «public» := o,
                tr := a8,
                steer := t,
                piece := s2,
                nonce := v5,
                trials := v6,
                blur := v7,
                wide := v8
              },
            share := s3,
            seed := w,
            mac := a9
          } r v9 i17 p o1
      ok (cont (iter1, o4))

/-- [rime::open::{rime::session::Signer}::outcomes]: loop 0:
    Source: 'rime/src/open.rs' -/
@[rust_loop]
def _root_.rime.open.Signer.outcomes_loop
  (iter : core.ops.range.Range Std.Usize) (s : params.Suite) (b : Bool)
  (b1 : Bool) (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.I32) (i3 : Std.Usize)
  (i4 : Std.Usize) (i5 : Std.I128) (i6 : Std.I64) (i7 : Std.I64) (i8 : Std.U16)
  (i9 : Std.U16) (a : Array Std.U64 2#usize) (i10 : Std.Usize) (i11 : Std.U64)
  (i12 : Std.I64) (i13 : Std.I64) (i14 : Std.I64) (i15 : Std.U64)
  (v : alloc.vec.Vec params.Place) (a1 : Array Std.I64 7#usize)
  (a2 : Array Std.U64 4#usize) (v1 : alloc.vec.Vec Std.U8)
  (a3 : Array Std.Usize 2#usize) (a4 : Array Std.I64 5#usize)
  (a5 : Array Std.U8 64#usize) (a6 : Array Std.U8 64#usize)
  (a7 : Array Std.U8 64#usize) (v2 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (m : mldsa.ring.Matrix)
  (v3 : alloc.vec.Vec (alloc.vec.Vec (Array Std.I32 256#usize)))
  (v4 : alloc.vec.Vec Std.U8) (s1 : mldsa.params.Set)
  (o : Option mldsa.verify.PublicKey) (a8 : Array Std.U8 64#usize)
  (t : steer.Table) (s2 : gauss.Shape) (v5 : alloc.vec.Vec gauss.Shape)
  (v6 : alloc.vec.Vec (Array Std.U64 64#usize))
  (v7 : alloc.vec.Vec gauss.Shape) (v8 : alloc.vec.Vec gauss.Shape)
  (s3 : share.Share) (w : wipe.Wiped (Array Std.U8 32#usize))
  (a9 : Array Std.U8 64#usize) (r : open.OpenRevealed) (v9 : open.Values)
  (picks : Slice (Option steer.Pick)) (i16 : Std.Usize) (o1 : open.Outcomes) :
  Result open.Outcomes
  := do
  loop
    (fun (iter1, o2) => open.Signer.outcomes_loop.body s b b1 i i1 i2 i3 i4 i5
      i6 i7 i8 i9 a i10 i11 i12 i13 i14 i15 v a1 a2 v1 a3 a4 a5 a6 a7 v2 m v3
      v4 s1 o a8 t s2 v5 v6 v7 v8 s3 w a9 r v9 picks i16 iter1 o2)
    (iter, o1)

/-- [rime::open::{rime::session::Signer}::outcomes]:
    Source: 'rime/src/open.rs' -/
def _root_.rime.open.Signer.outcomes
  (self : session.Signer) (r : open.OpenRevealed) (v : open.Values)
  (picks : Slice (Option steer.Pick)) :
  Result open.Outcomes
  := do
  let count := Slice.len picks
  let v1 := alloc.vec.Vec.with_capacity Std.U8 count
  let w ←
    wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) v1
  let i ← 640#usize * self.g.row.level.l
  let i1 ← i * count
  let v2 := alloc.vec.Vec.with_capacity Std.U8 i1
  let w1 ←
    wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) v2
  let s ← spread.Sums.new self.g.row.level
  open.Signer.outcomes_loop { start := 0#usize, «end» := count }
    self.g.row.suite self.g.row.bound self.g.row.wanted self.g.row.level.k
    self.g.row.level.l self.g.row.level.eta self.g.row.level.tau
    self.g.row.level.hash self.g.row.level.spread self.g.row.level.cap
    self.g.row.level.filter self.g.row.t self.g.row.n self.g.row.piece
    self.g.row.attempts self.g.row.hidden self.g.row.tilt self.g.row.off
    self.g.row.filter self.g.row.d self.g.row.places self.g.row.estimate
    self.g.row.wide self.g.row.bases self.g.row.modes self.g.row.shape
    self.g.pid self.g.gid self.g.sid self.g.ids self.g.a self.g.images
    self.g.pk self.g.set self.g.public self.g.tr self.g.steer self.g.piece
    self.g.nonce self.g.trials self.g.blur self.g.wide self.share self.seed
    self.mac r v picks self.g.row.level.l
    { codes := w, responses := w1, sums := s }

/-- [rime::open::{rime::session::Signer}::release]: loop body 0:
    Source: 'rime/src/open.rs' -/
@[rust_loop_body]
def _root_.rime.open.Signer.release_loop.body
  (oc : open.OpenCommitted) (v : alloc.vec.Vec Std.Usize)
  (v1 : alloc.vec.Vec Std.U8) (len : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (w : wipe.Wiped (alloc.vec.Vec Std.U8)) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (wipe.Wiped
    (alloc.vec.Vec Std.U8)) × (alloc.vec.Vec Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some m =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) v1 m
    if i = 1#u8
    then
      let i1 ← len * m
      let i2 ← m + 1#usize
      let i3 ← len * i2
      let s ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
          w { start := i1, «end» := i3 }
      let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
      ok (cont (iter1, w, out1))
    else
      let i1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) v1 m
      if i1 = 2#u8
      then
        let v2 := oc.seeds
        let i2 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
            v m
        let a ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
            Std.U8 136#usize)) v2 i2
        let s ←
          core.array.Array.index (core.ops.index.IndexSlice
            (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) a
            { start := 48#usize, «end» := 96#usize }
        let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
        ok (cont (iter1, w, out1))
      else ok (cont (iter1, w, out))

/-- [rime::open::{rime::session::Signer}::release]: loop 0:
    Source: 'rime/src/open.rs' -/
@[rust_loop]
def _root_.rime.open.Signer.release_loop
  (iter : core.ops.range.Range Std.Usize) (oc : open.OpenCommitted)
  (v : alloc.vec.Vec Std.Usize) (v1 : alloc.vec.Vec Std.U8)
  (w : wipe.Wiped (alloc.vec.Vec Std.U8)) (len : Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, w1, out1) => open.Signer.release_loop.body oc v v1 len iter1
      w1 out1)
    (iter, w, out)

/-- [rime::open::{rime::session::Signer}::release]:
    Source: 'rime/src/open.rs' -/
def _root_.rime.open.Signer.release
  (self : session.Signer) (r : open.OpenRevealed) (o : open.Outcomes) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let v := o.codes
  let s := alloc.vec.Vec.deref v
  ct.open_slice core.marker.CopyU8 s
  let len ← 640#usize * self.g.row.level.l
  let s1 := alloc.vec.Vec.deref v
  let out ← pack.put_codes s1 2#usize
  let i := alloc.vec.Vec.len r.live
  open.Signer.release_loop { start := 0#usize, «end» := i } r.c r.live v
    o.responses len out

/-- [rime::open::{rime::session::Signer}::open_sign]:
    Source: 'rime/src/open.rs' -/
def _root_.rime.open.Signer.open_sign
  (self : session.Signer) (r : open.OpenRevealed) (request : Slice Std.U8) :
  Result (core.result.Result (alloc.vec.Vec Std.U8) Abort)
  := do
  let rd ← pack.Reader.new Abort.Malformed
  let (r1, rd1) ← pack.Reader.array 64#usize rd request
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i ← lift (core.convert.num.FromUsizeU16.from self.g.row.t)
    let i1 ← 48#usize * i
    let (r2, rd2) ← pack.Reader.take rd1 request i1
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r2
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let sds ←
        wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
          (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) val1
      let i2 ← self.g.row.t - 1#u16
      let i3 ← lift (core.convert.num.FromUsizeU16.from i2)
      let i4 ← params.SIGNATURE * i3
      let (r3, rd3) ← pack.Reader.take rd2 request i4
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r3
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let r4 ← pack.Reader.done rd3 request
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r4
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let b ←
            core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 val
              r.c.hd
          if b
          then ok (core.result.Result.Err Abort.Refused)
          else
            let b1 ← session.Signer.owns self r.c.owner
            if b1
            then
              let s := alloc.vec.Vec.deref sds
              let r5 ← open.Signer.open_pads self r s
              let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r5
              match cf4 with
              | core.ops.control_flow.ControlFlow.Continue val3 =>
                let s1 := alloc.vec.Vec.deref val2
                let r6 ← open.Signer.cosigned self r s1
                let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r6
                match cf5 with
                | core.ops.control_flow.ControlFlow.Continue _ =>
                  let s2 := alloc.vec.Vec.deref r.sum
                  let s3 := alloc.vec.Vec.deref val3
                  let picks ← session.steer_all self.g r.mu s2 s3
                  let s4 := alloc.vec.Vec.deref picks
                  let b2 ← session.some s4
                  if b2
                  then
                    let «at» ← params.Row.at self.g.row r.c.s self.share.i
                    let w ← share.Share.scaled self.share self.g.row r.c.s
                    let v ← audit.share_image self.g self.share.i r.c.s
                    let i5 ← params.Row.z self.g.row «at»
                    let a ← accept.exps i5
                    let a1 := self.share.key
                    let i6 ← audit.nonces self.g
                    let w1 ← frame.coins a1 r.c.tk i6
                    let s5 := alloc.vec.Vec.deref picks
                    let o ←
                      open.Signer.outcomes self r
                        { «at», share := w, image := v, table := a, coins := w1
                        } s5
                    let p ←
                      alloc.vec.Vec.index
                        (core.slice.index.SliceIndexUsizeSlice params.Place)
                        self.g.row.places «at»
                    let b3 ← spread.Sums.holds o.sums self.g.row.level p.v
                    let b4 ← ct.open core.core.marker.CopyBool b3
                    if b4
                    then
                      let v1 ← open.Signer.release self r o
                      ok (core.result.Result.Ok v1)
                    else ok (core.result.Result.Err Abort.Nobody)
                  else ok (core.result.Result.Err Abort.Refused)
                | core.ops.control_flow.ControlFlow.Break residual =>
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort)
                    residual
              | core.ops.control_flow.ControlFlow.Break residual =>
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
            else ok (core.result.Result.Err Abort.Refused)
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual

/-- [rime::open::{rime::session::Signer}::read_open_pair]:
    Source: 'rime/src/open.rs' -/
def _root_.rime.open.Signer.read_open_pair
  (self : session.Signer) (c : open.OpenCommitted) (request : Slice Std.U8) :
  Result (core.result.Result (open.OpenRequest × (alloc.vec.Vec Std.U8)) Abort)
  := do
  let i := Slice.len request
  let i1 ← 48#usize + params.SIGNATURE
  if i < i1
  then ok (core.result.Result.Err Abort.Malformed)
  else
    if self.g.row.t != 2#u16
    then ok (core.result.Result.Err Abort.Malformed)
    else
      let i2 := Slice.len request
      let i3 ← i2 - 48#usize
      let «at» ← i3 - params.SIGNATURE
      let s ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) request
          { «end» := «at» }
      let r ← open.Signer.read_open_reveal self c s
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let s1 ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) request
            { start := «at» }
        let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 s1
        ok (core.result.Result.Ok (val, v))
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (open.OpenRequest × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
          Abort) residual

/-- [rime::open::{rime::session::Signer}::open_reveal_and_sign]:
    Source: 'rime/src/open.rs' -/
def _root_.rime.open.Signer.open_reveal_and_sign
  (self : session.Signer) (q : open.OpenRequest) (gid : Array Std.U8 64#usize)
  (signers : Std.U16) (ctx : Slice Std.U8) (msg : Slice Std.U8)
  (other : Slice Std.U8) :
  Result (core.result.Result (alloc.vec.Vec Std.U8) Abort)
  := do
  let i := Slice.len other
  let i1 ← 48#usize + params.SIGNATURE
  if i != i1
  then ok (core.result.Result.Err Abort.Malformed)
  else
    let r ← open.Signer.open_reveal self q gid signers ctx msg
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (r1, value) := val
      let value1 ←
        wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
          (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) value
      let mine ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
          Std.U8) value1 { «end» := 48#usize }
      let theirs ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) other
          { «end» := 48#usize }
      let i2 ← sets.place r1.c.s self.share.i
      let v ←
        if i2 = 0#usize
        then pack.join mine theirs
        else pack.join theirs mine
      let sds ←
        wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
          (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v
      let s ← lift (Array.to_slice r1.c.hd)
      let s1 := alloc.vec.Vec.deref sds
      let v1 ← pack.join s s1
      let head ←
        wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
          (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v1
      let s2 := alloc.vec.Vec.deref head
      let s3 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) other
          { start := 48#usize }
      let v2 ← pack.join s2 s3
      let request ←
        wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
          (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v2
      let s4 := alloc.vec.Vec.deref value1
      let s5 := alloc.vec.Vec.deref request
      let r2 ← open.Signer.open_sign self r1 s5
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let s6 := alloc.vec.Vec.deref val1
        let v3 ← pack.join s4 s6
        ok (core.result.Result.Ok v3)
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual

end rime
