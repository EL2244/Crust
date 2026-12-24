-- Written by code/translate.sh from the crate ogive. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Ogive.Types
import Rust.Ogive.Ext
import Rust.Ogive.Funs.Describe
import Rust.Ogive.Funs.Frame
import Rust.Ogive.Funs.Keycheck
import Rust.Ogive.Funs.Pack
import Rust.Ogive.Funs.Params
import Rust.Ogive.Funs.Piece
import Rust.Ogive.Funs.Record
import Rust.Ogive.Funs.Sets
import Rust.Ogive.Funs.Signer
import Rust.Ogive.Funs.Switch
import Rust.Ogive.Funs.Wipe
import Rust.Ogive.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace ogive

variable [X : Ext]

/-- [ogive::load::seed_id]:
    Source: 'ogive/src/load.rs' -/
def _root_.ogive.load.seed_id
  (terms : describe.Terms) (seed : Slice Std.U8) (sid : Array Std.U8 64#usize)
  (c : Std.U16) :
  Result (Array Std.U8 64#usize)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 9#usize [
        112#u8, 105#u8, 101#u8, 99#u8, 101#u8, 47#u8, 107#u8, 101#u8, 121#u8
        ]))
  let f ← frame.h terms.form s
  let f1 ← frame.Framed.part f seed
  let s1 ← lift (Array.to_slice sid)
  let f2 ← frame.Framed.part f1 s1
  let f3 ← frame.Framed.word f2 c
  let both ← frame.Framed.secret 96#usize f3
  let out := Array.repeat 64#usize 0#u8
  let (s2, to_slice_mut_back) ← lift (Array.to_slice_mut out)
  let s3 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)) both
      { start := 32#usize }
  let s4 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s2 s3
  ok (to_slice_mut_back s4)

/-- [ogive::load::key_id]:
    Source: 'ogive/src/load.rs' -/
def _root_.ogive.load.key_id
  (terms : describe.Terms) (key : Array Std.U8 32#usize)
  (sid : Array Std.U8 64#usize) (i : Std.U16) (j : Std.U16) :
  Result (Array Std.U8 64#usize)
  := do
  let s ← lift (Array.to_slice (Array.make 2#usize [ 105#u8, 100#u8 ]))
  let f ← frame.h terms.form s
  let s1 ← lift (Array.to_slice sid)
  let f1 ← frame.Framed.part f s1
  let label ← frame.Framed.public 64#usize f1
  let i1 ← frame.pair_number i j
  frame.f 64#usize key frame.ID i1 label

/-- [ogive::load::root_key]:
    Source: 'ogive/src/load.rs' -/
def _root_.ogive.load.root_key
  (terms : describe.Terms) (root : Slice Std.U8) :
  Result (wipe.Wiped (Array Std.U8 32#usize))
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 8#usize [
        114#u8, 111#u8, 111#u8, 116#u8, 47#u8, 107#u8, 101#u8, 121#u8
        ]))
  let f ← frame.h terms.form s
  let f1 ← frame.Framed.part f root
  frame.Framed.secret 32#usize f1

/-- [ogive::load::short_in]: loop body 0:
    Source: 'ogive/src/load.rs' -/
@[rust_loop_body]
def _root_.ogive.load.short_in_loop.body
  (f : params.Form) (r : params.Row) (i : Std.U16) (i1 : Std.U16)
  (i2 : Std.U16) (v : alloc.vec.Vec Std.U16) (a : Array Std.U8 64#usize)
  (a1 : Array Std.U8 64#usize) (a2 : Array Std.U8 64#usize)
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v2 : alloc.vec.Vec (alloc.vec.Vec (Array Std.U32 256#usize)))
  (m : mldsa.ring.Matrix) (v3 : alloc.vec.Vec Std.U8)
  (a3 : Array Std.U8 64#usize) (pk : mldsa.verify.PublicKey)
  (s : group.Steering) (s1 : nonce.Sampler) (s2 : score.Scale)
  (a4 : Array Std.U64 64#usize) (i3 : Std.U16)
  (v4 : alloc.vec.Vec (wipe.Wiped (Array Std.U8 32#usize)))
  (v5 : alloc.vec.Vec Std.U16) (w : wipe.Wiped (alloc.vec.Vec Std.U8))
  (v6 : alloc.vec.Vec rime.parts.Vector) (a5 : Array Std.U8 14#usize)
  (set : Std.U16) (iter : core.ops.range.Range Std.U16) (fine : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.U16) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU16 iter
  match o with
  | none => ok (done fine)
  | some m1 =>
    let b ← sets.has set i3
    if b
    then
      let b1 ← sets.has set m1
      if b1
      then
        if m1 != i3
        then
          let v7 ←
            signer.Signer.triple
              {
                g :=
                  {
                    terms :=
                      {
                        form := f,
                        row := r,
                        t := i,
                        n := i1,
                        team := i2,
                        blocks := v
                      },
                    did := a,
                    gid := a1,
                    sid := a2,
                    ids := v1,
                    images := v2,
                    a := m,
                    pk := v3,
                    tr := a3,
                    «public» := pk,
                    steering := s,
                    sampler := s1,
                    scale := s2,
                    trials := a4
                  },
                i := i3,
                keys := v4,
                held := v5,
                seeds := w,
                pieces := v6,
                _fill := a5
              } set m1
          let b2 ← keycheck.passes r v7
          ok (cont (iter1, fine && b2))
        else ok (cont (iter1, fine))
      else ok (cont (iter1, fine))
    else ok (cont (iter1, fine))

/-- [ogive::load::short_in]: loop 0:
    Source: 'ogive/src/load.rs' -/
@[rust_loop]
def _root_.ogive.load.short_in_loop
  (iter : core.ops.range.Range Std.U16) (f : params.Form) (r : params.Row)
  (i : Std.U16) (i1 : Std.U16) (i2 : Std.U16) (v : alloc.vec.Vec Std.U16)
  (a : Array Std.U8 64#usize) (a1 : Array Std.U8 64#usize)
  (a2 : Array Std.U8 64#usize) (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v2 : alloc.vec.Vec (alloc.vec.Vec (Array Std.U32 256#usize)))
  (m : mldsa.ring.Matrix) (v3 : alloc.vec.Vec Std.U8)
  (a3 : Array Std.U8 64#usize) (pk : mldsa.verify.PublicKey)
  (s : group.Steering) (s1 : nonce.Sampler) (s2 : score.Scale)
  (a4 : Array Std.U64 64#usize) (i3 : Std.U16)
  (v4 : alloc.vec.Vec (wipe.Wiped (Array Std.U8 32#usize)))
  (v5 : alloc.vec.Vec Std.U16) (w : wipe.Wiped (alloc.vec.Vec Std.U8))
  (v6 : alloc.vec.Vec rime.parts.Vector) (a5 : Array Std.U8 14#usize)
  (set : Std.U16) (fine : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, fine1) => load.short_in_loop.body f r i i1 i2 v a a1 a2 v1 v2
      m v3 a3 pk s s1 s2 a4 i3 v4 v5 w v6 a5 set iter1 fine1)
    (iter, fine)

/-- [ogive::load::short_in]:
    Source: 'ogive/src/load.rs' -/
def _root_.ogive.load.short_in (s : signer.Signer) (set : Std.U16) : Result Bool := do
  let i ← s.g.terms.n + 1#u16
  load.short_in_loop { start := 1#u16, «end» := i } s.g.terms.form
    s.g.terms.row s.g.terms.t s.g.terms.n s.g.terms.team s.g.terms.blocks
    s.g.did s.g.gid s.g.sid s.g.ids s.g.images s.g.a s.g.pk s.g.tr s.g.public
    s.g.steering s.g.sampler s.g.scale s.g.trials s.i s.keys s.held s.seeds
    s.pieces s._fill set true

/-- [ogive::load::short]: loop body 0:
    Source: 'ogive/src/load.rs' -/
@[rust_loop_body]
def _root_.ogive.load.short_loop.body
  (f : params.Form) (row : params.Row) (i : Std.U16) (i1 : Std.U16)
  (i2 : Std.U16) (v : alloc.vec.Vec Std.U16) (a : Array Std.U8 64#usize)
  (a1 : Array Std.U8 64#usize) (a2 : Array Std.U8 64#usize)
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v2 : alloc.vec.Vec (alloc.vec.Vec (Array Std.U32 256#usize)))
  (m : mldsa.ring.Matrix) (v3 : alloc.vec.Vec Std.U8)
  (a3 : Array Std.U8 64#usize) (pk : mldsa.verify.PublicKey)
  (s : group.Steering) (s1 : nonce.Sampler) (s2 : score.Scale)
  (a4 : Array Std.U64 64#usize) (i3 : Std.U16)
  (v4 : alloc.vec.Vec (wipe.Wiped (Array Std.U8 32#usize)))
  (v5 : alloc.vec.Vec Std.U16) (w : wipe.Wiped (alloc.vec.Vec Std.U8))
  (v6 : alloc.vec.Vec rime.parts.Vector) (a5 : Array Std.U8 14#usize)
  (all : alloc.vec.Vec Std.U16) (iter : core.ops.range.Range Std.Usize)
  (fine : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done fine)
  | some a6 =>
    let i4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U16) all
        a6
    let b ←
      load.short_in
        {
          g :=
            {
              terms :=
                { form := f, row, t := i, n := i1, team := i2, blocks := v },
              did := a,
              gid := a1,
              sid := a2,
              ids := v1,
              images := v2,
              a := m,
              pk := v3,
              tr := a3,
              «public» := pk,
              steering := s,
              sampler := s1,
              scale := s2,
              trials := a4
            },
          i := i3,
          keys := v4,
          held := v5,
          seeds := w,
          pieces := v6,
          _fill := a5
        } i4
    ok (cont (iter1, fine && b))

/-- [ogive::load::short]: loop 0:
    Source: 'ogive/src/load.rs' -/
@[rust_loop]
def _root_.ogive.load.short_loop
  (iter : core.ops.range.Range Std.Usize) (f : params.Form) (row : params.Row)
  (i : Std.U16) (i1 : Std.U16) (i2 : Std.U16) (v : alloc.vec.Vec Std.U16)
  (a : Array Std.U8 64#usize) (a1 : Array Std.U8 64#usize)
  (a2 : Array Std.U8 64#usize) (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v2 : alloc.vec.Vec (alloc.vec.Vec (Array Std.U32 256#usize)))
  (m : mldsa.ring.Matrix) (v3 : alloc.vec.Vec Std.U8)
  (a3 : Array Std.U8 64#usize) (pk : mldsa.verify.PublicKey)
  (s : group.Steering) (s1 : nonce.Sampler) (s2 : score.Scale)
  (a4 : Array Std.U64 64#usize) (i3 : Std.U16)
  (v4 : alloc.vec.Vec (wipe.Wiped (Array Std.U8 32#usize)))
  (v5 : alloc.vec.Vec Std.U16) (w : wipe.Wiped (alloc.vec.Vec Std.U8))
  (v6 : alloc.vec.Vec rime.parts.Vector) (a5 : Array Std.U8 14#usize)
  (all : alloc.vec.Vec Std.U16) (fine : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, fine1) => load.short_loop.body f row i i1 i2 v a a1 a2 v1 v2 m
      v3 a3 pk s s1 s2 a4 i3 v4 v5 w v6 a5 all iter1 fine1)
    (iter, fine)

/-- [ogive::load::short]:
    Source: 'ogive/src/load.rs' -/
def _root_.ogive.load.short (s : signer.Signer) : Result Bool := do
  let b ← params.Row.three s.g.terms.row
  if b
  then
    let all ← sets.sets s.g.terms.n 3#usize
    let i := alloc.vec.Vec.len all
    load.short_loop { start := 0#usize, «end» := i } s.g.terms.form
      s.g.terms.row s.g.terms.t s.g.terms.n s.g.terms.team s.g.terms.blocks
      s.g.did s.g.gid s.g.sid s.g.ids s.g.images s.g.a s.g.pk s.g.tr 
      s.g.public s.g.steering s.g.sampler s.g.scale s.g.trials s.i s.keys
      s.held s.seeds s.pieces s._fill all true
  else
    let v ← signer.Signer.scaled s
    rime.parts.key_check 65#u8 s.g.terms.row.nb s.g.terms.row.nom
      s.g.terms.row.tilt s.g.terms.row.off v

/-- [ogive::load::equal]: loop body 1:
    Source: 'ogive/src/load.rs' -/
@[rust_loop_body]
def _root_.ogive.load.equal_loop0_loop0.body
  (a : Slice (Array Std.U32 256#usize)) (b : Slice (Array Std.U32 256#usize))
  (l : Std.Usize) (iter : core.ops.range.Range Std.Usize) (d : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done d)
  | some i =>
    let a1 ← Slice.index_usize a l
    let i1 ← Array.index_usize a1 i
    let a2 ← Slice.index_usize b l
    let i2 ← Array.index_usize a2 i
    let i3 ← lift (i1 ^^^ i2)
    let d1 ← lift (d ||| i3)
    ok (cont (iter1, d1))

/-- [ogive::load::equal]: loop 1:
    Source: 'ogive/src/load.rs' -/
@[rust_loop]
def _root_.ogive.load.equal_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (a : Slice (Array Std.U32 256#usize))
  (b : Slice (Array Std.U32 256#usize)) (d : Std.U32) (l : Std.Usize) :
  Result Std.U32
  := do
  loop
    (fun (iter1, d1) => load.equal_loop0_loop0.body a b l iter1 d1)
    (iter, d)

/-- [ogive::load::equal]: loop body 0:
    Source: 'ogive/src/load.rs' -/
@[rust_loop_body]
def _root_.ogive.load.equal_loop0.body
  (a : Slice (Array Std.U32 256#usize)) (b : Slice (Array Std.U32 256#usize))
  (iter : core.ops.range.Range Std.Usize) (d : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done d)
  | some l =>
    let d1 ←
      load.equal_loop0_loop0 { start := 0#usize, «end» := 256#usize } a b d l
    ok (cont (iter1, d1))

/-- [ogive::load::equal]: loop 0:
    Source: 'ogive/src/load.rs' -/
@[rust_loop]
def _root_.ogive.load.equal_loop0
  (iter : core.ops.range.Range Std.Usize) (a : Slice (Array Std.U32 256#usize))
  (b : Slice (Array Std.U32 256#usize)) (d : Std.U32) :
  Result Std.U32
  := do
  loop
    (fun (iter1, d1) => load.equal_loop0.body a b iter1 d1)
    (iter, d)

/-- [ogive::load::equal]:
    Source: 'ogive/src/load.rs' -/
def _root_.ogive.load.equal
  (a : Slice (Array Std.U32 256#usize)) (b : Slice (Array Std.U32 256#usize)) :
  Result Bool
  := do
  let i := Slice.len a
  let d ← load.equal_loop0 { start := 0#usize, «end» := i } a b 0#u32
  let i1 ← core.hint.black_box d
  ct.open core.core.marker.CopyBool (i1 = 0#u32)

/-- [ogive::load::pieces]: loop body 0:
    Source: 'ogive/src/load.rs' -/
@[rust_loop_body]
def _root_.ogive.load.pieces_loop.body
  (g : group.Group) (held : Slice Std.U16) (seeds : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec rime.parts.Vector) (fine : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    rime.parts.Vector) × Bool) ((alloc.vec.Vec rime.parts.Vector) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, fine))
  | some m =>
    let i ← 32#usize * m
    let i1 ← 32#usize * m
    let i2 ← i1 + 32#usize
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) seeds { start := i, «end» := i2 }
    let i3 ← Slice.index_usize held m
    let o1 ← piece.piece g.terms s g.sid i3
    match o1 with
    | none => ok (cont (iter1, out, false))
    | some x =>
      let w ← piece.image g.a x
      let s1 := alloc.vec.Vec.deref w
      let s2 := alloc.vec.Vec.deref g.terms.blocks
      let i4 ← Slice.index_usize held m
      let i5 ← sets.index s2 i4
      let v ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec (Array Std.U32 256#usize))) g.images i5
      let s3 := alloc.vec.Vec.deref v
      let b ← load.equal s1 s3
      let out1 ← alloc.vec.Vec.push out x
      ok (cont (iter1, out1, fine && b))

/-- [ogive::load::pieces]: loop 0:
    Source: 'ogive/src/load.rs' -/
@[rust_loop]
def _root_.ogive.load.pieces_loop
  (iter : core.ops.range.Range Std.Usize) (g : group.Group)
  (held : Slice Std.U16) (seeds : Slice Std.U8)
  (out : alloc.vec.Vec rime.parts.Vector) (fine : Bool) :
  Result ((alloc.vec.Vec rime.parts.Vector) × Bool)
  := do
  loop
    (fun (iter1, out1, fine1) => load.pieces_loop.body g held seeds iter1 out1
      fine1)
    (iter, out, fine)

/-- [ogive::load::pieces]:
    Source: 'ogive/src/load.rs' -/
def _root_.ogive.load.pieces
  (g : group.Group) (held : Slice Std.U16) (seeds : Slice Std.U8) :
  Result ((alloc.vec.Vec rime.parts.Vector) × Bool)
  := do
  let i := Slice.len held
  load.pieces_loop { start := 0#usize, «end» := i } g held seeds
    (alloc.vec.Vec.new rime.parts.Vector) true

/-- [ogive::load::boxed_key]:
    Source: 'ogive/src/load.rs' -/
def _root_.ogive.load.boxed_key
  (g : group.Group) (i : Std.U16) (l : Std.U16) (secret : Slice Std.U8) :
  Result (wipe.Wiped (Array Std.U8 32#usize))
  := do
  if l = i
  then
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) secret
        { «end» := 32#usize }
    load.root_key g.terms s
  else
    let i1 ← lift (core.convert.num.FromU16Bool.from (l > i))
    let i2 ← l - i1
    let i3 ← lift (core.convert.num.FromUsizeU16.from i2)
    let i4 ← 32#usize * i3
    wipe.cut 32#usize secret i4

/-- [ogive::load::seeded_key]: loop body 0:
    Source: 'ogive/src/load.rs' -/
@[rust_loop_body]
def _root_.ogive.load.seeded_key_loop.body
  (l : Std.U16) (held : Slice Std.U16) (seeds : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize) (x : frame.Framed) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × frame.Framed)
    frame.Framed)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some m =>
    let i ← Slice.index_usize held m
    let b ← sets.has i l
    if b
    then ok (cont (iter1, x))
    else
      let i1 ← 32#usize * m
      let i2 ← 32#usize * m
      let i3 ← i2 + 32#usize
      let s ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) seeds
          { start := i1, «end» := i3 }
      let x1 ← frame.Framed.part x s
      ok (cont (iter1, x1))

/-- [ogive::load::seeded_key]: loop 0:
    Source: 'ogive/src/load.rs' -/
@[rust_loop]
def _root_.ogive.load.seeded_key_loop
  (iter : core.ops.range.Range Std.Usize) (l : Std.U16) (held : Slice Std.U16)
  (seeds : Slice Std.U8) (x : frame.Framed) :
  Result frame.Framed
  := do
  loop
    (fun (iter1, x1) => load.seeded_key_loop.body l held seeds iter1 x1)
    (iter, x)

/-- [ogive::load::seeded_key]:
    Source: 'ogive/src/load.rs' -/
def _root_.ogive.load.seeded_key
  (g : group.Group) (i : Std.U16) (l : Std.U16) (held : Slice Std.U16)
  (seeds : Slice Std.U8) :
  Result (wipe.Wiped (Array Std.U8 32#usize))
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 4#usize [ 112#u8, 97#u8, 105#u8, 114#u8 ]))
  let f ← frame.h g.terms.form s
  let s1 ← lift (Array.to_slice g.sid)
  let f1 ← frame.Framed.part f s1
  let i1 ← sets.only i
  let i2 ← sets.only l
  let i3 ← lift (i1 ||| i2)
  let x ← frame.Framed.word f1 i3
  let i4 := Slice.len held
  let x1 ←
    load.seeded_key_loop { start := 0#usize, «end» := i4 } l held seeds x
  frame.Framed.secret 32#usize x1

/-- [ogive::load::key_listed]:
    Source: 'ogive/src/load.rs' -/
def _root_.ogive.load.key_listed
  (g : group.Group) (key : Array Std.U8 32#usize) (i : Std.U16) (j : Std.U16) :
  Result Bool
  := do
  let i1 ← core.cmp.Ord.max.trait_default core.cmp.OrdU16 i j
  let i2 ← core.cmp.Ord.min.trait_default core.cmp.OrdU16 i j
  let i3 ← i1 - i2
  let i4 ← lift (core.convert.num.FromUsizeU16.from i3)
  let «at» ← 64#usize * i4
  let a ← load.key_id g.terms key g.sid i j
  let s ← lift (Array.to_slice a)
  let i5 ← core.cmp.Ord.min.trait_default core.cmp.OrdU16 i j
  let i6 ← lift (core.convert.num.FromUsizeU16.from i5)
  let i7 ← i6 - 1#usize
  let v ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      Std.U8)) g.ids i7
  let i8 ← «at» + 64#usize
  let s1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) v
      { start := «at», «end» := i8 }
  wipe.same s s1

/-- [ogive::load::seed_listed]:
    Source: 'ogive/src/load.rs' -/
def _root_.ogive.load.seed_listed
  (g : group.Group) (seed : Slice Std.U8) (c : Std.U16) : Result Bool := do
  let j ← sets.dealer c
  let s := alloc.vec.Vec.deref g.terms.blocks
  let v ← sets.dealt s j
  let s1 := alloc.vec.Vec.deref v
  let i ← sets.index s1 c
  let «at» ← 64#usize * i
  let a ← load.seed_id g.terms seed g.sid c
  let s2 ← lift (Array.to_slice a)
  let i1 ← lift (core.convert.num.FromUsizeU16.from j)
  let i2 ← i1 - 1#usize
  let v1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      Std.U8)) g.ids i2
  let i3 ← «at» + 64#usize
  let s3 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) v1
      { start := «at», «end» := i3 }
  wipe.same s2 s3

/-- [ogive::load::keys]: loop body 0:
    Source: 'ogive/src/load.rs' -/
@[rust_loop_body]
def _root_.ogive.load.keys_loop0.body
  (f : params.Form) (r : params.Row) (i : Std.U16) (i1 : Std.U16)
  (i2 : Std.U16) (v : alloc.vec.Vec Std.U16) (a : Array Std.U8 64#usize)
  (a1 : Array Std.U8 64#usize) (a2 : Array Std.U8 64#usize)
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v2 : alloc.vec.Vec (alloc.vec.Vec (Array Std.U32 256#usize)))
  (m : mldsa.ring.Matrix) (v3 : alloc.vec.Vec Std.U8)
  (a3 : Array Std.U8 64#usize) (pk : mldsa.verify.PublicKey)
  (s : group.Steering) (s1 : nonce.Sampler) (s2 : score.Scale)
  (a4 : Array Std.U64 64#usize) (i3 : Std.U16) (held : Slice Std.U16)
  (secret : Slice Std.U8) (iter : core.ops.range.Range Std.U16)
  (out : alloc.vec.Vec (wipe.Wiped (Array Std.U8 32#usize))) (fine : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.U16) × (alloc.vec.Vec
    (wipe.Wiped (Array Std.U8 32#usize))) × Bool) ((alloc.vec.Vec (wipe.Wiped
    (Array Std.U8 32#usize))) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU16 iter
  match o with
  | none => ok (done (out, fine))
  | some l =>
    let b ←
      describe.Terms.seeded
        { form := f, row := r, t := i, n := i1, team := i2, blocks := v }
    if b
    then
      let w ←
        load.seeded_key
          {
            terms :=
              { form := f, row := r, t := i, n := i1, team := i2, blocks := v },
            did := a,
            gid := a1,
            sid := a2,
            ids := v1,
            images := v2,
            a := m,
            pk := v3,
            tr := a3,
            «public» := pk,
            steering := s,
            sampler := s1,
            scale := s2,
            trials := a4
          } i3 l held secret
      let out1 ← alloc.vec.Vec.push out w
      ok (cont (iter1, out1, fine))
    else
      let key ←
        load.boxed_key
          {
            terms :=
              { form := f, row := r, t := i, n := i1, team := i2, blocks := v },
            did := a,
            gid := a1,
            sid := a2,
            ids := v1,
            images := v2,
            a := m,
            pk := v3,
            tr := a3,
            «public» := pk,
            steering := s,
            sampler := s1,
            scale := s2,
            trials := a4
          } i3 l secret
      let b1 ←
        load.key_listed
          {
            terms :=
              { form := f, row := r, t := i, n := i1, team := i2, blocks := v },
            did := a,
            gid := a1,
            sid := a2,
            ids := v1,
            images := v2,
            a := m,
            pk := v3,
            tr := a3,
            «public» := pk,
            steering := s,
            sampler := s1,
            scale := s2,
            trials := a4
          } key i3 l
      let out1 ← alloc.vec.Vec.push out key
      ok (cont (iter1, out1, fine && b1))

/-- [ogive::load::keys]: loop 0:
    Source: 'ogive/src/load.rs' -/
@[rust_loop]
def _root_.ogive.load.keys_loop0
  (iter : core.ops.range.Range Std.U16) (f : params.Form) (r : params.Row)
  (i : Std.U16) (i1 : Std.U16) (i2 : Std.U16) (v : alloc.vec.Vec Std.U16)
  (a : Array Std.U8 64#usize) (a1 : Array Std.U8 64#usize)
  (a2 : Array Std.U8 64#usize) (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v2 : alloc.vec.Vec (alloc.vec.Vec (Array Std.U32 256#usize)))
  (m : mldsa.ring.Matrix) (v3 : alloc.vec.Vec Std.U8)
  (a3 : Array Std.U8 64#usize) (pk : mldsa.verify.PublicKey)
  (s : group.Steering) (s1 : nonce.Sampler) (s2 : score.Scale)
  (a4 : Array Std.U64 64#usize) (i3 : Std.U16) (held : Slice Std.U16)
  (secret : Slice Std.U8)
  (out : alloc.vec.Vec (wipe.Wiped (Array Std.U8 32#usize))) (fine : Bool) :
  Result ((alloc.vec.Vec (wipe.Wiped (Array Std.U8 32#usize))) × Bool)
  := do
  loop
    (fun (iter1, out1, fine1) => load.keys_loop0.body f r i i1 i2 v a a1 a2 v1
      v2 m v3 a3 pk s s1 s2 a4 i3 held secret iter1 out1 fine1)
    (iter, out, fine)

/-- [ogive::load::keys]: loop body 1:
    Source: 'ogive/src/load.rs' -/
@[rust_loop_body]
def _root_.ogive.load.keys_loop1.body
  (f : params.Form) (r : params.Row) (i : Std.U16) (i1 : Std.U16)
  (i2 : Std.U16) (v : alloc.vec.Vec Std.U16) (a : Array Std.U8 64#usize)
  (a1 : Array Std.U8 64#usize) (a2 : Array Std.U8 64#usize)
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v2 : alloc.vec.Vec (alloc.vec.Vec (Array Std.U32 256#usize)))
  (m : mldsa.ring.Matrix) (v3 : alloc.vec.Vec Std.U8)
  (a3 : Array Std.U8 64#usize) (pk : mldsa.verify.PublicKey)
  (s : group.Steering) (s1 : nonce.Sampler) (s2 : score.Scale)
  (a4 : Array Std.U64 64#usize) (held : Slice Std.U16) (secret : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize) (fine : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done fine)
  | some m1 =>
    let b ←
      describe.Terms.seeded
        { form := f, row := r, t := i, n := i1, team := i2, blocks := v }
    let b1 : Bool ←
      if b
      then
        do
        let i3 ← 32#usize * m1
        let i4 ← 32#usize * m1
        let i5 ← i4 + 32#usize
        let s3 ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) secret
            { start := i3, «end» := i5 }
        let i6 ← Slice.index_usize held m1
        load.seed_listed
          {
            terms :=
              { form := f, row := r, t := i, n := i1, team := i2, blocks := v },
            did := a,
            gid := a1,
            sid := a2,
            ids := v1,
            images := v2,
            a := m,
            pk := v3,
            tr := a3,
            «public» := pk,
            steering := s,
            sampler := s1,
            scale := s2,
            trials := a4
          } s3 i6
      else ok true
    ok (cont (iter1, fine && b1))

/-- [ogive::load::keys]: loop 1:
    Source: 'ogive/src/load.rs' -/
@[rust_loop]
def _root_.ogive.load.keys_loop1
  (iter : core.ops.range.Range Std.Usize) (f : params.Form) (r : params.Row)
  (i : Std.U16) (i1 : Std.U16) (i2 : Std.U16) (v : alloc.vec.Vec Std.U16)
  (a : Array Std.U8 64#usize) (a1 : Array Std.U8 64#usize)
  (a2 : Array Std.U8 64#usize) (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v2 : alloc.vec.Vec (alloc.vec.Vec (Array Std.U32 256#usize)))
  (m : mldsa.ring.Matrix) (v3 : alloc.vec.Vec Std.U8)
  (a3 : Array Std.U8 64#usize) (pk : mldsa.verify.PublicKey)
  (s : group.Steering) (s1 : nonce.Sampler) (s2 : score.Scale)
  (a4 : Array Std.U64 64#usize) (held : Slice Std.U16) (secret : Slice Std.U8)
  (fine : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, fine1) => load.keys_loop1.body f r i i1 i2 v a a1 a2 v1 v2 m
      v3 a3 pk s s1 s2 a4 held secret iter1 fine1)
    (iter, fine)

/-- [ogive::load::keys]:
    Source: 'ogive/src/load.rs' -/
def _root_.ogive.load.keys
  (g : group.Group) (i : Std.U16) (held : Slice Std.U16)
  (secret : Slice Std.U8) :
  Result ((alloc.vec.Vec (wipe.Wiped (Array Std.U8 32#usize))) × Bool)
  := do
  let i1 ← g.terms.n + 1#u16
  let (out, fine) ←
    load.keys_loop0 { start := 1#u16, «end» := i1 } g.terms.form g.terms.row
      g.terms.t g.terms.n g.terms.team g.terms.blocks g.did g.gid g.sid 
      g.ids g.images g.a g.pk g.tr g.public g.steering g.sampler g.scale
      g.trials i held secret (alloc.vec.Vec.new (wipe.Wiped (Array Std.U8
      32#usize))) true
  let i2 := Slice.len held
  let fine1 ←
    load.keys_loop1 { start := 0#usize, «end» := i2 } g.terms.form g.terms.row
      g.terms.t g.terms.n g.terms.team g.terms.blocks g.did g.gid g.sid 
      g.ids g.images g.a g.pk g.tr g.public g.steering g.sampler g.scale
      g.trials held secret fine
  ok (out, fine1)

/-- [ogive::load::load]:
    Source: 'ogive/src/load.rs' -/
def _root_.ogive.load.load
  (g : group.Group) (i : Std.U16) (secret : Slice Std.U8) :
  Result (core.result.Result signer.Signer Abort)
  := do
  let s := alloc.vec.Vec.deref g.terms.blocks
  let held ← sets.without s i
  let i1 ← record.boxed_keys g.terms
  let i2 ← 32#usize * i1
  let s1 ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) secret
      { start := i2 }
  let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 s1
  let seeds ←
    wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) v
  let s2 := alloc.vec.Vec.deref held
  let (keys, listed) ← load.keys g i s2 secret
  if listed
  then
    let s3 := alloc.vec.Vec.deref held
    let s4 := alloc.vec.Vec.deref seeds
    let (pieces, drawn) ← load.pieces g s3 s4
    if drawn
    then
      let a := Array.repeat 14#usize 0#u8
      let b ←
        load.short { g, i, keys, held, seeds := seeds, pieces, _fill := a }
      let b1 ← ct.open core.core.marker.CopyBool b
      if b1
      then
        ok (core.result.Result.Ok
          { g, i, keys, held, seeds := seeds, pieces, _fill := a })
      else ok (core.result.Result.Err Abort.KeyCheck)
    else ok (core.result.Result.Err Abort.Nobody)
  else
    let b ← switch.kept switch.Rule.Identifier
    if b
    then ok (core.result.Result.Err Abort.Nobody)
    else
      let s3 := alloc.vec.Vec.deref held
      let s4 := alloc.vec.Vec.deref seeds
      let (pieces, drawn) ← load.pieces g s3 s4
      if drawn
      then
        let a := Array.repeat 14#usize 0#u8
        let b1 ←
          load.short { g, i, keys, held, seeds := seeds, pieces, _fill := a }
        let b2 ← ct.open core.core.marker.CopyBool b1
        if b2
        then
          ok (core.result.Result.Ok
            { g, i, keys, held, seeds := seeds, pieces, _fill := a })
        else ok (core.result.Result.Err Abort.KeyCheck)
      else ok (core.result.Result.Err Abort.Nobody)

/-- [ogive::load::open_box]:
    Source: 'ogive/src/load.rs' -/
def _root_.ogive.load.open_box
  (seed : Array Std.U8 32#usize) (gid : Array Std.U8 64#usize) (i : Std.U16)
  (boxed : Slice Std.U8) :
  Result (core.result.Result (wipe.Wiped (alloc.vec.Vec Std.U8)) Abort)
  := do
  let i1 := Slice.len boxed
  let len ← i1 - 64#usize
  let s ← lift (Array.to_slice (Array.make 3#usize [ 98#u8, 111#u8, 120#u8 ]))
  let f ← frame.hk s
  let s1 ← lift (Array.to_slice seed)
  let f1 ← frame.Framed.part f s1
  let s2 ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) boxed
      { start := len }
  let f2 ← frame.Framed.part f1 s2
  let secret ← frame.Framed.stream f2 len
  let (s3, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut secret)
  let s4 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U8) boxed { «end» := len }
  let s5 ← wipe.xor s3 s4
  let s6 ← lift (Array.to_slice (Array.make 3#usize [ 109#u8, 97#u8, 99#u8 ]))
  let f3 ← frame.hk s6
  let s7 ← lift (Array.to_slice seed)
  let f4 ← frame.Framed.part f3 s7
  let s8 ← lift (Array.to_slice gid)
  let f5 ← frame.Framed.part f4 s8
  let f6 ← frame.Framed.word f5 i
  let v := deref_mut_back s5
  let s9 := alloc.vec.Vec.deref v
  let f7 ← frame.Framed.part f6 s9
  let w ← frame.Framed.secret 64#usize f7
  let s10 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) w ()
  let s11 ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) boxed
      { start := len }
  let b ← wipe.same s10 s11
  if b
  then ok (core.result.Result.Ok v)
  else ok (core.result.Result.Err Abort.Nobody)

/-- [ogive::load::close_box]:
    Source: 'ogive/src/load.rs' -/
def _root_.ogive.load.close_box
  (seed : Array Std.U8 32#usize) (gid : Array Std.U8 64#usize) (i : Std.U16)
  (secret : Slice Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let s ← lift (Array.to_slice (Array.make 3#usize [ 109#u8, 97#u8, 99#u8 ]))
  let f ← frame.hk s
  let s1 ← lift (Array.to_slice seed)
  let f1 ← frame.Framed.part f s1
  let s2 ← lift (Array.to_slice gid)
  let f2 ← frame.Framed.part f1 s2
  let f3 ← frame.Framed.word f2 i
  let f4 ← frame.Framed.part f3 secret
  let mac ← frame.Framed.public 64#usize f4
  let s3 ← lift (Array.to_slice (Array.make 3#usize [ 98#u8, 111#u8, 120#u8 ]))
  let f5 ← frame.hk s3
  let s4 ← lift (Array.to_slice seed)
  let f6 ← frame.Framed.part f5 s4
  let s5 ← lift (Array.to_slice mac)
  let f7 ← frame.Framed.part f6 s5
  let i1 := Slice.len secret
  let hidden ← frame.Framed.stream f7 i1
  let (s6, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut hidden)
  let s7 ← wipe.xor s6 secret
  let v := deref_mut_back s7
  let s8 := alloc.vec.Vec.deref v
  let s9 ← lift (Array.to_slice mac)
  pack.join s8 s9

/-- [ogive::load::{ogive::signer::Signer}::recover]:
    Source: 'ogive/src/load.rs' -/
def _root_.ogive.load.Signer.recover
  (seed : Array Std.U8 32#usize) (description : Slice Std.U8)
  (data : Slice Std.U8) :
  Result (core.result.Result signer.Signer Abort)
  := do
  let r ← record.check description data
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let r1 ← describe.Description.party_of val.description seed
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let i ← lift (core.convert.num.FromUsizeU16.from val1)
      let i1 ← i - 1#usize
      let v ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec Std.U8)) val.boxes i1
      let s := alloc.vec.Vec.deref v
      let r2 ← load.open_box seed val.g.gid val1 s
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let s1 := alloc.vec.Vec.deref val2
        load.load val.g val1 s1
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          signer.Signer (core.convert.FromSame Abort) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        signer.Signer (core.convert.FromSame Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      signer.Signer (core.convert.FromSame Abort) residual

end ogive
