-- Written by code/translate.sh from the crate range-keys. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.RangeKeys.Types
import Rust.RangeKeys.Models
import Rust.RangeKeys.Ext
import Rust.RangeKeys.Funs.Shape
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace range_keys

variable [X : Ext]

/-- [range_keys::card::VOUCH]
    Source: 'range-keys/src/card.rs' -/
@[global_simps, irreducible]
def _root_.range_keys.card.VOUCH : Array Std.U8 16#usize :=
  Array.make 16#usize [
    114#u8, 97#u8, 110#u8, 103#u8, 101#u8, 45#u8, 107#u8, 101#u8, 121#u8,
    115#u8, 47#u8, 118#u8, 111#u8, 117#u8, 99#u8, 104#u8
    ]

/-- [range_keys::card::statement]:
    Source: 'range-keys/src/card.rs' -/
def _root_.range_keys.card.statement
  (group : shape.Group) (pk : Slice Std.U8) (terms : nilas.certificate.Terms) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let s ← lift (Array.to_slice group.list.hash)
  let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
  let v1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v pk
  let v2 ← nilas.certificate.Terms.encode terms
  let s1 := alloc.vec.Vec.deref v2
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v1 s1

/-- [range_keys::card::vouched]:
    Source: 'range-keys/src/card.rs' -/
def _root_.range_keys.card.vouched
  (group : shape.Group) (party : Std.U8) (v : Slice Std.U8)
  (signature : Slice Std.U8) :
  Result Bool
  := do
  let s ← nilas.list.List.key group.list party
  let s1 ← lift (Array.to_slice card.VOUCH)
  nilas.ext.verify group.list.set s s1 v signature

/-- [range_keys::card::check]: loop body 0:
    Source: 'range-keys/src/card.rs' -/
@[rust_loop_body]
def _root_.range_keys.card.check_loop.body
  (s : mldsa.params.Set) (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.U64)
  (a : Array Std.U8 64#usize) (v : alloc.vec.Vec Std.U8) (r : nilas.params.Row)
  (b : nilas.list.Basis) (i3 : Std.Usize) (i4 : Std.Usize)
  (card1 : Slice Std.U8) («at» : Std.Usize) (d : Std.Usize) (len : Std.Usize)
  (v1 : alloc.vec.Vec Std.U8) (iter : core.ops.range.Range Std.Usize)
  (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done good)
  | some j =>
    let i5 ← «at» + d
    let i6 ← len * j
    let «from» ← i5 + i6
    let i7 ← «at» + j
    let i8 ← Slice.index_usize card1 i7
    let s1 := alloc.vec.Vec.deref v1
    let i9 ← «from» + len
    let s2 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) card1 { start := «from», «end» := i9 }
    let b1 ←
      card.vouched
        {
          list :=
            { set := s, t := i, n := i1, not_after := i2, hash := a, bytes := v
            },
          row := r,
          basis := b,
          n := i3,
          f := i4
        } i8 s1 s2
    if b1
    then ok (cont (iter1, good))
    else ok (cont (iter1, false))

/-- [range_keys::card::check]: loop 0:
    Source: 'range-keys/src/card.rs' -/
@[rust_loop]
def _root_.range_keys.card.check_loop
  (iter : core.ops.range.Range Std.Usize) (s : mldsa.params.Set)
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.U64) (a : Array Std.U8 64#usize)
  (v : alloc.vec.Vec Std.U8) (r : nilas.params.Row) (b : nilas.list.Basis)
  (i3 : Std.Usize) (i4 : Std.Usize) (card1 : Slice Std.U8) («at» : Std.Usize)
  (d : Std.Usize) (len : Std.Usize) (v1 : alloc.vec.Vec Std.U8) (good : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, good1) => card.check_loop.body s i i1 i2 a v r b i3 i4 card1
      «at» d len v1 iter1 good1)
    (iter, good)

/-- [range_keys::card::check]:
    Source: 'range-keys/src/card.rs' -/
def _root_.range_keys.card.check
  (group : shape.Group) (card1 : Slice Std.U8) :
  Result (core.result.Result card.Carded Abort)
  := do
  let i := Slice.len card1
  if i < nilas.suite.PK_LEN
  then ok (core.result.Result.Err Abort.Malformed)
  else
    let r ← nilas.certificate.Terms.decode card1 nilas.suite.PK_LEN
    match r with
    | core.result.Result.Ok found =>
      let (terms, «at») := found
      let d ← group.f + 1#usize
      let len ← mldsa.params.Set.sig_len group.list.set
      let i1 := Slice.len card1
      let i2 ← 1#usize + len
      let i3 ← d * i2
      let i4 ← «at» + i3
      if i1 != i4
      then ok (core.result.Result.Err Abort.Malformed)
      else
        let i5 ← «at» + d
        let s ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) card1
            { start := «at», «end» := i5 }
        let b ← nilas.list.List.rising group.list s
        if b
        then
          let b1 ← nilas.certificate.Terms.fit terms group.list
          if b1
          then
            let s1 ←
              core.slice.index.Slice.index
                (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) card1
                { «end» := 32#usize }
            let a ← shape.Group.rho group
            let s2 ← lift (Array.to_slice a)
            let b2 ← wire.equal s1 s2
            if b2
            then
              let s3 ←
                core.slice.index.Slice.index
                  (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) card1
                  { «end» := nilas.suite.PK_LEN }
              let v ← card.statement group s3 terms
              let good ←
                card.check_loop { start := 0#usize, «end» := d } group.list.set
                  group.list.t group.list.n group.list.not_after
                  group.list.hash group.list.bytes group.row group.basis
                  group.n group.f card1 «at» d len v true
              let s4 ←
                core.slice.index.Slice.index
                  (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) card1
                  { «end» := nilas.suite.PK_LEN }
              let o ← mldsa.verify.PublicKey.expand mldsa.params.Set.MlDsa65 s4
              match o with
              | none => ok (core.result.Result.Err Abort.Vouch)
              | some key =>
                if good
                then
                  let s5 ←
                    core.slice.index.Slice.index
                      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)
                      card1 { «end» := nilas.suite.PK_LEN }
                  let v1 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s5
                  ok (core.result.Result.Ok { pk := v1, terms, key })
                else ok (core.result.Result.Err Abort.Vouch)
            else ok (core.result.Result.Err Abort.List)
          else ok (core.result.Result.Err Abort.Terms)
        else ok (core.result.Result.Err Abort.Malformed)
    | core.result.Result.Err _ => ok (core.result.Result.Err Abort.Malformed)

/-- [range_keys::card::{range_keys::card::Carded}::verify]:
    Source: 'range-keys/src/card.rs' -/
def _root_.range_keys.card.Carded.verify
  (self : card.Carded) (now : Std.U64) (ctx : Slice Std.U8)
  (message : Slice Std.U8) (signature : Slice Std.U8) :
  Result Bool
  := do
  let b ← nilas.certificate.Terms.cover self.terms now
  if b
  then mldsa.verify.PublicKey.verify self.key ctx message signature
  else ok false

end range_keys
