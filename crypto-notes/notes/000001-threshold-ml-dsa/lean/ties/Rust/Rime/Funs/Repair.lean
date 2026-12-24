-- Written by code/translate.sh from the crate rime. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Rime.Types
import Rust.Rime.Ext
import Rust.Rime.Funs.Confirm
import Rust.Rime.Funs.Frame
import Rust.Rime.Funs.Group
import Rust.Rime.Funs.Pack
import Rust.Rime.Funs.Params
import Rust.Rime.Funs.Sets
import Rust.Rime.Funs.Share
import Rust.Rime.Funs.Wipe
import Rust.Rime.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace rime

variable [X : Ext]

/-- [rime::repair::repair]:
    Source: 'rime/src/repair.rs' -/
def _root_.rime.repair.repair
  (seed : Array Std.U8 32#usize) (gid : Array Std.U8 64#usize) (i : Std.U16)
  (p : Std.U16) (ek : Slice Std.U8) :
  Result (wipe.Wiped (Array Std.U8 64#usize))
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 6#usize [ 114#u8, 101#u8, 112#u8, 97#u8, 105#u8, 114#u8 ]))
  let f ← frame.hk s
  let s1 ← lift (Array.to_slice seed)
  let f1 ← frame.Framed.part f s1
  let s2 ← lift (Array.to_slice gid)
  let f2 ← frame.Framed.part f1 s2
  let f3 ← frame.Framed.word f2 i
  let f4 ← frame.Framed.word f3 p
  let f5 ← frame.Framed.part f4 ek
  frame.Framed.secret 64#usize f5

/-- [rime::repair::wrap]:
    Source: 'rime/src/repair.rs' -/
def _root_.rime.repair.wrap
  (key : Array Std.U8 32#usize) (gid : Array Std.U8 64#usize) (i : Std.U16)
  (p : Std.U16) (ct1 : Slice Std.U8) (x : Slice Std.U8) :
  Result (wipe.Wiped (alloc.vec.Vec Std.U8))
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 4#usize [ 119#u8, 114#u8, 97#u8, 112#u8 ]))
  let f ← frame.hk s
  let s1 ← lift (Array.to_slice key)
  let f1 ← frame.Framed.part f s1
  let s2 ← lift (Array.to_slice gid)
  let f2 ← frame.Framed.part f1 s2
  let f3 ← frame.Framed.word f2 i
  let f4 ← frame.Framed.word f3 p
  let f5 ← frame.Framed.part f4 ct1
  let ps ← frame.Framed.secret 64#usize f5
  let s3 ← lift (Array.to_slice (Array.make 3#usize [ 112#u8, 97#u8, 100#u8 ]))
  let f6 ← frame.hk s3
  let s4 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) ps ()
  let f7 ← frame.Framed.part f6 s4
  let i1 := Slice.len x
  let out ← frame.Framed.stream f7 i1
  let (s5, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out)
  let s6 ← wipe.xor s5 x
  let v := deref_mut_back s6
  ok v

/-- [rime::repair::repairable]:
    Source: 'rime/src/repair.rs' -/
def _root_.rime.repair.repairable
  (g : group.Group) (p : Std.U16) :
  Result (core.result.Result Unit Abort)
  := do
  let b ← params.Suite.seeded g.row.suite
  if b
  then
    if p >= 1#u16
    then
      if p <= g.row.n
      then ok (core.result.Result.Ok ())
      else ok (core.result.Result.Err Abort.Refused)
    else ok (core.result.Result.Err Abort.Refused)
  else ok (core.result.Result.Err Abort.Refused)

/-- [rime::repair::repair_key]:
    Source: 'rime/src/repair.rs' -/
def _root_.rime.repair.repair_key
  (seed : Array Std.U8 32#usize) (description : Slice Std.U8)
  (confirmed : Slice Std.U8) (p : Std.U16) :
  Result (core.result.Result ((Array Std.U8 64#usize) × (alloc.vec.Vec Std.U8))
    Abort)
  := do
  let r ← confirm.check_confirmed description confirmed
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let r1 ← repair.repairable val p
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let s ← lift (Array.to_slice (Std.Array.empty Std.U8))
      let w ← repair.repair seed val.gid 0#u16 p s
      let v ← ext.kem_public w
      ok (core.result.Result.Ok (val.gid, v))
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        ((Array Std.U8 64#usize) × (alloc.vec.Vec Std.U8))
        (core.convert.FromSame Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      ((Array Std.U8 64#usize) × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
      Abort) residual

/-- [rime::repair::{rime::session::Signer}::intact]:
    Source: 'rime/src/repair.rs' -/
def _root_.rime.repair.Signer.intact (self : session.Signer) : Result Bool := do
  let s ← lift (Array.to_slice (Array.make 3#usize [ 109#u8, 97#u8, 99#u8 ]))
  let f ← frame.hk s
  let a := self.seed
  let s1 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a ()
  let f1 ← frame.Framed.part f s1
  let s2 ← lift (Array.to_slice self.g.gid)
  let f2 ← frame.Framed.part f1 s2
  let f3 ← frame.Framed.word f2 self.share.i
  let v := self.share.seeds
  let s3 := alloc.vec.Vec.deref v
  let f4 ← frame.Framed.part f3 s3
  let mac ← frame.Framed.public 64#usize f4
  let s4 ← lift (Array.to_slice mac)
  let s5 ← lift (Array.to_slice self.mac)
  let b ← wipe.same s4 s5
  let v1 ← sets.held self.g.row.t self.g.row.n self.share.i
  let b1 ←
    alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqU16 self.share.held
      v1
  ok (b && b1)

/-- [rime::repair::{rime::session::Signer}::parcel]:
    Source: 'rime/src/repair.rs' -/
def _root_.rime.repair.Signer.parcel
  (self : session.Signer) (p : Std.U16) (ek : Slice Std.U8) :
  Result (wipe.Wiped (alloc.vec.Vec Std.U8))
  := do
  let a := self.seed
  let coins ← repair.repair a self.g.gid self.share.i p ek
  let s ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) coins ()
  let w ← wipe.cut 32#usize s 0#usize
  let (ct1, key) ← ext.encaps ek w
  let ct2 ←
    wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) ct1
  let v ← sets.common self.g.row.t self.g.row.n self.share.i p
  let s1 := alloc.vec.Vec.deref v
  let x ← share.seeds_of self.share s1
  let s2 := alloc.vec.Vec.deref ct2
  let s3 := alloc.vec.Vec.deref x
  let y ← repair.wrap key self.g.gid self.share.i p s2 s3
  let a1 ← lift (core.num.U16.to_le_bytes self.share.i)
  let s4 ← lift (Array.to_slice a1)
  let s5 := alloc.vec.Vec.deref ct2
  let v1 ← pack.join s4 s5
  let w1 ←
    wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) v1
  let s6 := alloc.vec.Vec.deref w1
  let s7 := alloc.vec.Vec.deref y
  let v2 ← pack.join s6 s7
  wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
    U8.Insts.ZeroizeDefaultIsZeroes)) v2

/-- [rime::repair::{rime::session::Signer}::repair_parcel]:
    Source: 'rime/src/repair.rs' -/
def _root_.rime.repair.Signer.repair_parcel
  (self : session.Signer) (gid : Array Std.U8 64#usize) (p : Std.U16)
  (ek : Slice Std.U8) :
  Result (core.result.Result (alloc.vec.Vec Std.U8) Abort)
  := do
  let r ← repair.repairable self.g p
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let s ← lift (Array.to_slice gid)
    let s1 ← lift (Array.to_slice self.g.gid)
    let b ← wipe.same s s1
    if b
    then
      let b1 ← ext.kem_valid ek
      if b1
      then
        if p = self.share.i
        then ok (core.result.Result.Err Abort.Refused)
        else
          let first ← repair.Signer.parcel self p ek
          let i ← core.hint.black_box p
          let second ← repair.Signer.parcel self i ek
          let s2 := alloc.vec.Vec.deref first
          let s3 := alloc.vec.Vec.deref second
          let b2 ← wipe.same s2 s3
          let b3 ← repair.Signer.intact self
          if b2 && b3
          then
            let s4 := alloc.vec.Vec.deref first
            let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 s4
            ok (core.result.Result.Ok v)
          else ok (core.result.Result.Err Abort.Nobody)
      else ok (core.result.Result.Err Abort.Refused)
    else ok (core.result.Result.Err Abort.Refused)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual

/-- [rime::repair::open]: loop body 0:
    Source: 'rime/src/repair.rs' -/
@[rust_loop_body]
def _root_.rime.repair.open_loop.body
  (s : params.Suite) (b : Bool) (b1 : Bool) (l : params.Level) (i : Std.U16)
  (i1 : Std.U16) (a : Array Std.U64 2#usize) (i2 : Std.Usize) (i3 : Std.U64)
  (i4 : Std.I64) (i5 : Std.I64) (i6 : Std.I64) (i7 : Std.U64)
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
  (held : Slice Std.U16) (list : alloc.vec.Vec Std.U16)
  (iter : core.ops.range.Range Std.Usize) (found : Slice Std.U8)
  (marks : Slice Bool) (x : wipe.Wiped (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U8) ×
    (Slice Bool) × (wipe.Wiped (alloc.vec.Vec Std.U8))) ((Slice Std.U8) ×
    (Slice Bool)))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done (found, marks))
  | some m1 =>
    let i8 ← 32#usize * m1
    let i9 ← 32#usize * m1
    let i10 ← i9 + 32#usize
    let y ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) x
        { start := i8, «end» := i10 }
    let i11 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U16) list
        m1
    let «at» ← sets.index held i11
    let i12 := Slice.len held
    if «at» < i12
    then
      let s3 ← lift (Array.to_slice a7)
      let i13 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U16)
          list m1
      let a9 ←
        share.seed_id
          {
            suite := s,
            bound := b,
            wanted := b1,
            level := l,
            t := i,
            n := i1,
            piece := a,
            attempts := i2,
            hidden := i3,
            tilt := i4,
            off := i5,
            filter := i6,
            d := i7,
            places := v,
            estimate := a1,
            wide := a2,
            bases := v1,
            modes := a3,
            shape := a4
          } y s3 i13
      let s4 ← lift (Array.to_slice a9)
      let i14 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U16)
          list m1
      let s5 ←
        group.Group.seed_id
          {
            row :=
              {
                suite := s,
                bound := b,
                wanted := b1,
                level := l,
                t := i,
                n := i1,
                piece := a,
                attempts := i2,
                hidden := i3,
                tilt := i4,
                off := i5,
                filter := i6,
                d := i7,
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
          } i14
      let b2 ← wipe.same s4 s5
      if b2
      then
        let i15 ← 32#usize * «at»
        let i16 ← 32#usize * «at»
        let i17 ← i16 + 32#usize
        let (s6, index_mut_back) ←
          core.slice.index.Slice.index_mut
            (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) found
            { start := i15, «end» := i17 }
        let s7 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s6 y
        let s8 ← Slice.update marks «at» true
        let found1 := index_mut_back s7
        ok (cont (iter1, found1, s8, x))
      else ok (cont (iter1, found, marks, x))
    else ok (cont (iter1, found, marks, x))

/-- [rime::repair::open]: loop 0:
    Source: 'rime/src/repair.rs' -/
@[rust_loop]
def _root_.rime.repair.open_loop
  (iter : core.ops.range.Range Std.Usize) (s : params.Suite) (b : Bool)
  (b1 : Bool) (l : params.Level) (i : Std.U16) (i1 : Std.U16)
  (a : Array Std.U64 2#usize) (i2 : Std.Usize) (i3 : Std.U64) (i4 : Std.I64)
  (i5 : Std.I64) (i6 : Std.I64) (i7 : Std.U64) (v : alloc.vec.Vec params.Place)
  (a1 : Array Std.I64 7#usize) (a2 : Array Std.U64 4#usize)
  (v1 : alloc.vec.Vec Std.U8) (a3 : Array Std.Usize 2#usize)
  (a4 : Array Std.I64 5#usize) (a5 : Array Std.U8 64#usize)
  (a6 : Array Std.U8 64#usize) (a7 : Array Std.U8 64#usize)
  (v2 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (m : mldsa.ring.Matrix)
  (v3 : alloc.vec.Vec (alloc.vec.Vec (Array Std.I32 256#usize)))
  (v4 : alloc.vec.Vec Std.U8) (s1 : mldsa.params.Set)
  (o : Option mldsa.verify.PublicKey) (a8 : Array Std.U8 64#usize)
  (t : steer.Table) (s2 : gauss.Shape) (v5 : alloc.vec.Vec gauss.Shape)
  (v6 : alloc.vec.Vec (Array Std.U64 64#usize))
  (v7 : alloc.vec.Vec gauss.Shape) (v8 : alloc.vec.Vec gauss.Shape)
  (held : Slice Std.U16) (found : Slice Std.U8) (marks : Slice Bool)
  (list : alloc.vec.Vec Std.U16) (x : wipe.Wiped (alloc.vec.Vec Std.U8)) :
  Result ((Slice Std.U8) × (Slice Bool))
  := do
  loop
    (fun (iter1, found1, marks1, x1) => repair.open_loop.body s b b1 l i i1 a
      i2 i3 i4 i5 i6 i7 v a1 a2 v1 a3 a4 a5 a6 a7 v2 m v3 v4 s1 o a8 t s2 v5 v6
      v7 v8 held list iter1 found1 marks1 x1)
    (iter, found, marks, x)

/-- [rime::repair::open]:
    Source: 'rime/src/repair.rs' -/
def _root_.rime.repair.open
  (g : group.Group) (dz : Array Std.U8 64#usize) (p : Std.U16)
  (held : Slice Std.U16) (b : Slice Std.U8) (found : Slice Std.U8)
  (marks : Slice Bool) :
  Result ((Slice Std.U8) × (Slice Bool))
  := do
  let i := Slice.len b
  let i1 ← 2#usize + params.KEM
  if i < i1
  then ok (found, marks)
  else
    let i2 ← Slice.index_usize b 0#usize
    let i3 ← Slice.index_usize b 1#usize
    let j ← lift (core.num.U16.from_le_bytes (Array.make 2#usize [ i2, i3 ]))
    let i4 ← 2#usize + params.KEM
    let ct1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) b { start := 2#usize, «end» := i4 }
    if j < 1#u16
    then ok (found, marks)
    else
      if j > g.row.n
      then ok (found, marks)
      else
        if j = p
        then ok (found, marks)
        else
          let list ← sets.common g.row.t g.row.n j p
          let i5 := Slice.len b
          let i6 ← 2#usize + params.KEM
          let i7 := alloc.vec.Vec.len list
          let i8 ← 32#usize * i7
          let i9 ← i6 + i8
          if i5 != i9
          then ok (found, marks)
          else
            let w ← ext.decaps dz ct1
            let i10 ← 2#usize + params.KEM
            let s ←
              core.slice.index.Slice.index
                (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) b
                { start := i10 }
            let x ← repair.wrap w g.gid j p ct1 s
            let i11 := alloc.vec.Vec.len list
            repair.open_loop { start := 0#usize, «end» := i11 } g.row.suite
              g.row.bound g.row.wanted g.row.level g.row.t g.row.n g.row.piece
              g.row.attempts g.row.hidden g.row.tilt g.row.off g.row.filter
              g.row.d g.row.places g.row.estimate g.row.wide g.row.bases
              g.row.modes g.row.shape g.pid g.gid g.sid g.ids g.a g.images 
              g.pk g.set g.public g.tr g.steer g.piece g.nonce g.trials 
              g.blur g.wide held found marks list x

/-- [rime::repair::open_all]: loop body 0:
    Source: 'rime/src/repair.rs' -/
@[rust_loop_body]
def _root_.rime.repair.open_all_loop.body
  (g : group.Group) (dz : Array Std.U8 64#usize) (p : Std.U16)
  (held : Slice Std.U16) (parcels : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize) (found : Slice Std.U8)
  (marks : Slice Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U8) ×
    (Slice Bool)) ((Slice Std.U8) × (Slice Bool)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (found, marks))
  | some m =>
    let v ← Slice.index_usize parcels m
    let s := alloc.vec.Vec.deref v
    let (found1, marks1) ← repair.open g dz p held s found marks
    ok (cont (iter1, found1, marks1))

/-- [rime::repair::open_all]: loop 0:
    Source: 'rime/src/repair.rs' -/
@[rust_loop]
def _root_.rime.repair.open_all_loop
  (iter : core.ops.range.Range Std.Usize) (g : group.Group)
  (dz : Array Std.U8 64#usize) (p : Std.U16) (held : Slice Std.U16)
  (parcels : Slice (alloc.vec.Vec Std.U8)) (found : Slice Std.U8)
  (marks : Slice Bool) :
  Result ((Slice Std.U8) × (Slice Bool))
  := do
  loop
    (fun (iter1, found1, marks1) => repair.open_all_loop.body g dz p held
      parcels iter1 found1 marks1)
    (iter, found, marks)

/-- [rime::repair::open_all]:
    Source: 'rime/src/repair.rs' -/
def _root_.rime.repair.open_all
  (g : group.Group) (dz : Array Std.U8 64#usize) (p : Std.U16)
  (held : Slice Std.U16) (parcels : Slice (alloc.vec.Vec Std.U8))
  (found : Slice Std.U8) (marks : Slice Bool) :
  Result ((Slice Std.U8) × (Slice Bool))
  := do
  let i := Slice.len parcels
  repair.open_all_loop { start := 0#usize, «end» := i } g dz p held parcels
    found marks

/-- [rime::repair::all]: loop body 0:
    Source: 'rime/src/repair.rs' -/
@[rust_loop_body]
def _root_.rime.repair.all_loop.body
  (marks : Slice Bool) (iter : core.ops.range.Range Std.Usize) (all : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some m => let b ← Slice.index_usize marks m
              ok (cont (iter1, all && b))

/-- [rime::repair::all]: loop 0:
    Source: 'rime/src/repair.rs' -/
@[rust_loop]
def _root_.rime.repair.all_loop
  (iter : core.ops.range.Range Std.Usize) (marks : Slice Bool) (all : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, all1) => repair.all_loop.body marks iter1 all1)
    (iter, all)

/-- [rime::repair::all]:
    Source: 'rime/src/repair.rs' -/
def _root_.rime.repair.all (marks : Slice Bool) : Result Bool := do
  let i := Slice.len marks
  repair.all_loop { start := 0#usize, «end» := i } marks true

/-- [rime::repair::{rime::session::Signer}::take_parcels]:
    Source: 'rime/src/repair.rs' -/
def _root_.rime.repair.Signer.take_parcels
  (seed : Array Std.U8 32#usize) (description : Slice Std.U8)
  (data : Slice Std.U8) (gid : Array Std.U8 64#usize) (p : Std.U16)
  (parcels : Slice (alloc.vec.Vec Std.U8)) :
  Result (core.result.Result (alloc.vec.Vec Std.U8) Abort)
  := do
  let r ← group.check_for description data
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let r1 ← repair.repairable val.g p
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let s ← lift (Array.to_slice gid)
      let s1 ← lift (Array.to_slice val.g.gid)
      let b ← wipe.same s s1
      if b
      then
        let i := Slice.len parcels
        let i1 ← lift (core.convert.num.FromUsizeU16.from val.g.row.n)
        if i > i1
        then ok (core.result.Result.Err Abort.Refused)
        else
          let s2 ← lift (Array.to_slice (Std.Array.empty Std.U8))
          let dz ← repair.repair seed val.g.gid 0#u16 p s2
          let held ← sets.held val.g.row.t val.g.row.n p
          let i2 := alloc.vec.Vec.len held
          let i3 ← 32#usize * i2
          let v ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i3
          let found ←
            wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
              (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v
          let i4 := alloc.vec.Vec.len held
          let marks ← alloc.vec.from_elem core.clone.CloneBool false i4
          let s3 := alloc.vec.Vec.deref held
          let (s4, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut found)
          let (s5, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut marks)
          let (s6, s7) ← repair.open_all val.g dz p s3 parcels s4 s5
          let marks1 := deref_mut_back1 s7
          let s8 := alloc.vec.Vec.deref marks1
          let b1 ← repair.all s8
          if b1
          then
            let v1 := deref_mut_back s6
            let s9 := alloc.vec.Vec.deref v1
            let boxed ← share.close_box seed val.g.gid p s9
            let s10 := alloc.vec.Vec.deref boxed
            let r2 ← share.open_box seed val.g.gid p s10
            let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
            match cf2 with
            | core.ops.control_flow.ControlFlow.Continue val1 =>
              let s11 := alloc.vec.Vec.deref val1
              let r3 ← share.load val.g p s11
              let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
              match cf3 with
              | core.ops.control_flow.ControlFlow.Continue _ =>
                ok (core.result.Result.Ok boxed)
              | core.ops.control_flow.ControlFlow.Break residual =>
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
          else ok (core.result.Result.Err Abort.Refused)
      else ok (core.result.Result.Err Abort.Refused)
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual

/-- [rime::repair::{rime::session::Signer}::recover_repaired]:
    Source: 'rime/src/repair.rs' -/
def _root_.rime.repair.Signer.recover_repaired
  (seed : Array Std.U8 32#usize) (description : Slice Std.U8)
  (data : Slice Std.U8) (p : Std.U16) (boxed : Slice Std.U8) :
  Result (core.result.Result session.Signer Abort)
  := do
  let r ← group.check_for description data
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let r1 ← repair.repairable val.g p
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let i := Slice.len boxed
      let i1 ← params.Row.secret_len val.g.row
      let i2 ← i1 + 64#usize
      if i != i2
      then ok (core.result.Result.Err Abort.Malformed)
      else
        let r2 ← share.open_box seed val.g.gid p boxed
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          let s := alloc.vec.Vec.deref val1
          let r3 ← share.load val.g p s
          let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
          match cf3 with
          | core.ops.control_flow.ControlFlow.Continue val2 =>
            let s1 ← lift (Array.to_slice seed)
            let w ← wipe.cut 32#usize s1 0#usize
            let a ← share.mac_of boxed
            ok (core.result.Result.Ok
              { g := val.g, share := val2, seed := w, mac := a })
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              session.Signer (core.convert.FromSame Abort) residual
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            session.Signer (core.convert.FromSame Abort) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        session.Signer (core.convert.FromSame Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      session.Signer (core.convert.FromSame Abort) residual

end rime
