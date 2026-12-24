-- Written by code/translate.sh from the crate varve. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Seed.Types
import Rust.Seed.Ext
import Rust.Seed.Funs.Deal
import Rust.Seed.Funs.Log
import Rust.Seed.Funs.Setup
import Rust.Seed.Funs.Source
import Rust.Seed.Funs.Wire
import Rust.Seed.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace varve

variable [X : Ext]

/-- [varve::count::NOTHING]
    Source: 'varve/src/count.rs' -/
@[global_simps, irreducible] def _root_.varve.count.NOTHING : Std.U8 := 0#u8

/-- [varve::count::GOOD]
    Source: 'varve/src/count.rs' -/
@[global_simps, irreducible] def _root_.varve.count.GOOD : Std.U8 := 1#u8

/-- [varve::count::COMPLAINT]
    Source: 'varve/src/count.rs' -/
@[global_simps, irreducible] def _root_.varve.count.COMPLAINT : Std.U8 := 2#u8

/-- [varve::count::hold]:
    Source: 'varve/src/count.rs' -/
def _root_.varve.count.hold
  (frame : deal.Frame) (dealer : Std.U16) (posts : Slice log.Post)
  (incoming : Slice Std.U8) :
  Result (Option count.Held)
  := do
  let o ← log.by posts dealer
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let post ← Slice.index_usize posts val
    let i := alloc.vec.Vec.len post.parts
    if i != frame.n
    then ok none
    else
      let s ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) incoming
          { start := post.body.from, «end» := post.body.to }
      let o1 ← deal.Frame.sums frame s
      let cf1 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let parts ←
          alloc.vec.CloneVec.clone (core.clone.CloneArray 48#usize
            core.clone.CloneU8) post.parts
        ok (some
          {
            dealer,
            id := post.id,
            parts,
            sums := val1,
            shares := none,
            passed := 0#usize,
            complaints := (alloc.vec.Vec.new Std.U16)
          })
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
          count.Held residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      count.Held residual

/-- [varve::count::part_of]:
    Source: 'varve/src/count.rs' -/
def _root_.varve.count.part_of
  (posts : Slice log.Post) (dealer : Std.U16) : Result (Option log.Span) := do
  let o ← log.by posts dealer
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let p ← Slice.index_usize posts val
    ok p.part
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      log.Span residual

/-- [varve::count::receive]: loop body 0:
    Source: 'varve/src/count.rs' -/
@[rust_loop_body]
def _root_.varve.count.receive_loop.body
  (a : Array Std.U8 48#usize) (i : Std.Usize) (v : alloc.vec.Vec Std.U16)
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (v2 : alloc.vec.Vec deal.Sharing)
  (me : Std.U16) (dk : Slice Std.U8) (posts : Slice log.Post)
  (incoming : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (held : alloc.vec.Vec count.Held) (statement : alloc.vec.Vec Std.U8)
  (own : Option (alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.U16)))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    count.Held) × (alloc.vec.Vec Std.U8) × (Option (alloc.vec.Vec
    (zeroize.Zeroizing (alloc.vec.Vec Std.U16))))) ((alloc.vec.Vec count.Held)
    × (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (held, statement))
  | some m =>
    let id := Array.repeat 48#usize 0#u8
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U16) v m
    let o1 ←
      count.hold { run := a, n := i, members := v, keys := v1, sharings := v2 }
        i1 posts incoming
    let (held1, own1, iter2, verdict, id1) ←
      match o1 with
      | none => ok (held, own, iter1, count.NOTHING, id)
      | some h =>
        do
        let (own2, r, verdict1, o2) ←
          if h.dealer = me
          then
            let (o3, own3) := core.option.Option.take own
            ok (own3, iter1, count.GOOD, o3)
          else
            do
            let o3 ← count.part_of posts h.dealer
            let (r1, i2, o4) ←
              match o3 with
              | none => ok (iter1, count.NOTHING, h.shares)
              | some part =>
                do
                let bytes ←
                  core.slice.index.Slice.index
                    (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
                    incoming { start := part.from, «end» := part.to }
                let s := alloc.vec.Vec.deref h.parts
                let s1 := alloc.vec.Vec.deref h.sums
                let o5 ←
                  deal.Frame.receive
                    {
                      run := a,
                      n := i,
                      members := v,
                      keys := v1,
                      sharings := v2
                    } h.dealer me s s1 dk bytes
                let b := core.option.Option.is_some o5
                let i3 ← if b
                         then ok count.GOOD
                         else ok count.COMPLAINT
                ok (iter1, i3, o5)
            ok (own, r1, i2, o4)
        let id2 ← if verdict1 != count.NOTHING
                  then ok h.id
                  else ok id
        let held2 ← alloc.vec.Vec.push held { h with shares := o2 }
        ok (held2, own2, r, verdict1, id2)
    let statement1 ← alloc.vec.Vec.push statement verdict
    let s ← lift (Array.to_slice id1)
    let statement2 ←
      alloc.vec.Vec.extend_from_slice core.clone.CloneU8 statement1 s
    ok (cont (iter2, held1, statement2, own1))

/-- [varve::count::receive]: loop 0:
    Source: 'varve/src/count.rs' -/
@[rust_loop]
def _root_.varve.count.receive_loop
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U8 48#usize)
  (i : Std.Usize) (v : alloc.vec.Vec Std.U16)
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (v2 : alloc.vec.Vec deal.Sharing)
  (me : Std.U16) (dk : Slice Std.U8) (posts : Slice log.Post)
  (incoming : Slice Std.U8) (held : alloc.vec.Vec count.Held)
  (statement : alloc.vec.Vec Std.U8)
  (own : Option (alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.U16)))) :
  Result ((alloc.vec.Vec count.Held) × (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, held1, statement1, own1) => count.receive_loop.body a i v v1
      v2 me dk posts incoming iter1 held1 statement1 own1)
    (iter, held, statement, own)

/-- [varve::count::receive]:
    Source: 'varve/src/count.rs' -/
def _root_.varve.count.receive
  (frame : deal.Frame) (me : Std.U16) (dk : Slice Std.U8)
  (own : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.U16)))
  (posts : Slice log.Post) (incoming : Slice Std.U8) :
  Result ((alloc.vec.Vec count.Held) × (alloc.vec.Vec Std.U8))
  := do
  let i := alloc.vec.Vec.len frame.members
  count.receive_loop { start := 0#usize, «end» := i } frame.run frame.n
    frame.members frame.keys frame.sharings me dk posts incoming
    (alloc.vec.Vec.new count.Held) (alloc.vec.Vec.new Std.U8) (some own)

/-- [varve::count::STATEMENT]
    Source: 'varve/src/count.rs' -/
@[global_simps, irreducible] def _root_.varve.count.STATEMENT : Std.Usize := 6#usize

/-- [varve::count::says]: loop body 0:
    Source: 'varve/src/count.rs' -/
@[rust_loop_body]
def _root_.varve.count.says_loop.body
  (reply : Slice Std.U8) (verdict : Std.U8) («end» : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (count1 : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done count1)
  | some m =>
    let i ← 1#usize + wire.DIGEST
    let i1 ← i * m
    let «at» ← count.STATEMENT + i1
    if «at» < «end»
    then
      let i2 ← Slice.index_usize reply «at»
      if i2 = verdict
      then let count2 ← count1 + 1#usize
           ok (cont (iter1, count2))
      else ok (cont (iter1, count1))
    else ok (cont (iter1, count1))

/-- [varve::count::says]: loop 0:
    Source: 'varve/src/count.rs' -/
@[rust_loop]
def _root_.varve.count.says_loop
  (iter : core.ops.range.Range Std.Usize) (reply : Slice Std.U8)
  (verdict : Std.U8) («end» : Std.Usize) (count1 : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, count2) => count.says_loop.body reply verdict «end» iter1
      count2)
    (iter, count1)

/-- [varve::count::says]:
    Source: 'varve/src/count.rs' -/
def _root_.varve.count.says
  (reply : Slice Std.U8) (n : Std.Usize) (verdict : Std.U8) :
  Result Std.Usize
  := do
  let i ← wire.length_at reply 0#usize
  let «end» ← 4#usize + i
  count.says_loop { start := 0#usize, «end» := n } reply verdict «end» 0#usize

/-- [varve::count::lists]: loop body 0:
    Source: 'varve/src/count.rs' -/
@[rust_loop_body]
def _root_.varve.count.lists_loop.body
  (joins : Slice Std.U8) (body : Std.Usize) (members : Slice Std.U16)
  (iter : core.ops.range.Range Std.Usize) (all : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some m =>
    let i ← 1#usize + body
    let i1 ← i * m
    let i2 ← Slice.index_usize joins i1
    let i3 ← lift (UScalar.cast .U16 i2)
    let i4 ← Slice.index_usize members m
    if i3 != i4
    then ok (cont (iter1, false))
    else ok (cont (iter1, all))

/-- [varve::count::lists]: loop 0:
    Source: 'varve/src/count.rs' -/
@[rust_loop]
def _root_.varve.count.lists_loop
  (iter : core.ops.range.Range Std.Usize) (joins : Slice Std.U8)
  (body : Std.Usize) (members : Slice Std.U16) (all : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, all1) => count.lists_loop.body joins body members iter1 all1)
    (iter, all)

/-- [varve::count::lists]:
    Source: 'varve/src/count.rs' -/
def _root_.varve.count.lists
  (joins : Slice Std.U8) (body : Std.Usize) (members : Slice Std.U16) :
  Result Bool
  := do
  let i := Slice.len joins
  let i1 ← 1#usize + body
  let i2 := Slice.len members
  let i3 ← i1 * i2
  if i != i3
  then ok false
  else
    let i4 := Slice.len members
    count.lists_loop { start := 0#usize, «end» := i4 } joins body members true

/-- [varve::count::again]:
    Source: 'varve/src/count.rs' -/
def _root_.varve.count.again
  (frame : deal.Frame) (me : Std.U16) (dk : Slice Std.U8) (dealer : Std.U16)
  (id : Array Std.U8 48#usize) (posts : Slice log.Post)
  (incoming : Slice Std.U8) :
  Result (Option Std.U8)
  := do
  let o ← count.hold frame dealer posts incoming
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let o1 ← count.part_of posts dealer
    let cf1 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let s := alloc.vec.Vec.deref val.parts
      let s1 := alloc.vec.Vec.deref val.sums
      let s2 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) incoming
          { start := val1.from, «end» := val1.to }
      let shares ← deal.Frame.receive frame dealer me s s1 dk s2
      let b ←
        core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 val.id id
      if b
      then ok none
      else
        let b1 := core.option.Option.is_some shares
        if b1
        then ok (some count.GOOD)
        else ok (some count.COMPLAINT)
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
        Std.U8 residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      Std.U8 residual

/-- [varve::count::fail_again]: loop body 0:
    Source: 'varve/src/count.rs' -/
@[rust_loop_body]
def _root_.varve.count.fail_again_loop.body
  (a : Array Std.U8 48#usize) (i : Std.Usize) (v : alloc.vec.Vec Std.U16)
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (v2 : alloc.vec.Vec deal.Sharing)
  (me : Std.U16) (dk : Slice Std.U8) (reply : Slice Std.U8)
  (posts : Slice log.Post) (incoming : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize) (all : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some m =>
    let i1 ← 1#usize + wire.DIGEST
    let i2 ← i1 * m
    let «at» ← count.STATEMENT + i2
    let i3 ← Slice.index_usize reply «at»
    if i3 = count.COMPLAINT
    then
      let i4 ← «at» + 1#usize
      let id ← wire.digest_at reply i4
      let i5 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U16) v m
      let o1 ←
        count.again
          { run := a, n := i, members := v, keys := v1, sharings := v2 } me dk
          i5 id posts incoming
      match o1 with
      | none => ok (cont (iter1, false))
      | some i6 =>
        match i6 with
        | 2#uscalar => ok (cont (iter1, all))
        | _ => ok (cont (iter1, false))
    else ok (cont (iter1, all))

/-- [varve::count::fail_again]: loop 0:
    Source: 'varve/src/count.rs' -/
@[rust_loop]
def _root_.varve.count.fail_again_loop
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U8 48#usize)
  (i : Std.Usize) (v : alloc.vec.Vec Std.U16)
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (v2 : alloc.vec.Vec deal.Sharing)
  (me : Std.U16) (dk : Slice Std.U8) (reply : Slice Std.U8)
  (posts : Slice log.Post) (incoming : Slice Std.U8) (all : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, all1) => count.fail_again_loop.body a i v v1 v2 me dk reply
      posts incoming iter1 all1)
    (iter, all)

/-- [varve::count::fail_again]:
    Source: 'varve/src/count.rs' -/
def _root_.varve.count.fail_again
  (frame : deal.Frame) (me : Std.U16) (dk : Slice Std.U8)
  (reply : Slice Std.U8) (posts : Slice log.Post) (incoming : Slice Std.U8) :
  Result Bool
  := do
  let i := alloc.vec.Vec.len frame.members
  count.fail_again_loop { start := 0#usize, «end» := i } frame.run frame.n
    frame.members frame.keys frame.sharings me dk reply posts incoming true

/-- [varve::count::verdict]:
    Source: 'varve/src/count.rs' -/
def _root_.varve.count.verdict
  (frame : deal.Frame) (statement : Slice Std.U8) («at» : Std.Usize)
  (id : Array Std.U8 48#usize) :
  Result Std.U8
  := do
  let i := Slice.len statement
  let i1 ← 1#usize + wire.DIGEST
  let i2 := alloc.vec.Vec.len frame.members
  let i3 ← i1 * i2
  if i = i3
  then
    let i4 ← 1#usize + wire.DIGEST
    let i5 ← i4 * «at»
    let i6 ← i5 + 1#usize
    let a ← wire.digest_at statement i6
    let b ← core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a id
    if b
    then
      let i7 ← 1#usize + wire.DIGEST
      let i8 ← i7 * «at»
      Slice.index_usize statement i8
    else ok count.NOTHING
  else ok count.NOTHING

/-- [varve::count::tally_one]: loop body 0:
    Source: 'varve/src/count.rs' -/
@[rust_loop_body]
def _root_.varve.count.tally_one_loop.body
  (a : Array Std.U8 48#usize) (i : Std.Usize) (v : alloc.vec.Vec Std.U16)
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (v2 : alloc.vec.Vec deal.Sharing)
  (i1 : Std.U16) (a1 : Array Std.U8 48#usize) (posts : Slice log.Post)
  (incoming : Slice Std.U8) («at» : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (i2 : Std.Usize)
  (v3 : alloc.vec.Vec Std.U16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize ×
    (alloc.vec.Vec Std.U16)) (Std.Usize × (alloc.vec.Vec Std.U16)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (i2, v3))
  | some i3 =>
    let p ← Slice.index_usize posts i3
    let p1 ← Slice.index_usize posts i3
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) incoming { start := p.body.from, «end» := p1.body.to }
    let said ←
      count.verdict
        { run := a, n := i, members := v, keys := v1, sharings := v2 } s «at»
        a1
    let s1 := alloc.vec.Vec.deref v
    let p2 ← Slice.index_usize posts i3
    let o1 ← setup.place s1 p2.sender
    let member := core.option.Option.is_some o1
    let (i4, iter2) ←
      if member
      then
        do
        let i5 ← if said = count.GOOD
                 then i2 + 1#usize
                 else ok i2
        ok (i5, iter1)
      else ok (i2, iter1)
    if member
    then
      if said = count.COMPLAINT
      then
        let p3 ← Slice.index_usize posts i3
        if p3.sender != i1
        then
          let p4 ← Slice.index_usize posts i3
          let v4 ← alloc.vec.Vec.push v3 p4.sender
          ok (cont (iter2, i4, v4))
        else ok (cont (iter2, i4, v3))
      else ok (cont (iter2, i4, v3))
    else ok (cont (iter2, i4, v3))

/-- [varve::count::tally_one]: loop 0:
    Source: 'varve/src/count.rs' -/
@[rust_loop]
def _root_.varve.count.tally_one_loop
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U8 48#usize)
  (i : Std.Usize) (v : alloc.vec.Vec Std.U16)
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (v2 : alloc.vec.Vec deal.Sharing)
  (i1 : Std.U16) (a1 : Array Std.U8 48#usize) (i2 : Std.Usize)
  (v3 : alloc.vec.Vec Std.U16) (posts : Slice log.Post)
  (incoming : Slice Std.U8) («at» : Std.Usize) :
  Result (Std.Usize × (alloc.vec.Vec Std.U16))
  := do
  loop
    (fun (iter1, i3, v4) => count.tally_one_loop.body a i v v1 v2 i1 a1 posts
      incoming «at» iter1 i3 v4)
    (iter, i2, v3)

/-- [varve::count::tally_one]:
    Source: 'varve/src/count.rs' -/
def _root_.varve.count.tally_one
  (frame : deal.Frame) (h : count.Held) (posts : Slice log.Post)
  (incoming : Slice Std.U8) :
  Result count.Held
  := do
  let s := alloc.vec.Vec.deref frame.members
  let o ← setup.place s h.dealer
  match o with
  | none => ok h
  | some «at» =>
    let i := Slice.len posts
    let (i1, v) ←
      count.tally_one_loop { start := 0#usize, «end» := i } frame.run 
        frame.n frame.members frame.keys frame.sharings h.dealer h.id 
        h.passed h.complaints posts incoming «at»
    ok { h with passed := i1, complaints := v }

/-- [varve::count::tally]: loop body 0:
    Source: 'varve/src/count.rs' -/
@[rust_loop_body]
def _root_.varve.count.tally_loop.body
  (frame : deal.Frame) (posts : Slice log.Post) (incoming : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize) (held : Slice count.Held)
  (any : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice count.Held) ×
    Bool) (Bool × (Slice count.Held)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (any, held))
  | some k =>
    let (h, index_mut_back) ← Slice.index_mut_usize held k
    let h1 ← count.tally_one frame h posts incoming
    if any
    then let s := index_mut_back h1
         ok (cont (iter1, s, true))
    else
      let held1 := index_mut_back h1
      let h2 ← Slice.index_usize held1 k
      let b ← alloc.vec.Vec.is_empty Global h2.complaints
      ok (cont (iter1, held1, ¬ b))

/-- [varve::count::tally]: loop 0:
    Source: 'varve/src/count.rs' -/
@[rust_loop]
def _root_.varve.count.tally_loop
  (iter : core.ops.range.Range Std.Usize) (frame : deal.Frame)
  (held : Slice count.Held) (posts : Slice log.Post) (incoming : Slice Std.U8)
  (any : Bool) :
  Result (Bool × (Slice count.Held))
  := do
  loop
    (fun (iter1, held1, any1) => count.tally_loop.body frame posts incoming
      iter1 held1 any1)
    (iter, held, any)

/-- [varve::count::tally]:
    Source: 'varve/src/count.rs' -/
def _root_.varve.count.tally
  (frame : deal.Frame) (held : Slice count.Held) (posts : Slice log.Post)
  (incoming : Slice Std.U8) :
  Result (Bool × (Slice count.Held))
  := do
  let i := Slice.len held
  count.tally_loop { start := 0#usize, «end» := i } frame held posts incoming
    false

/-- [varve::count::answer_all]: loop body 0:
    Source: 'varve/src/count.rs' -/
@[rust_loop_body]
def _root_.varve.count.answer_all_loop.body
  (complaints : Slice Std.U16) (dealt : deal.Dealt) (seed : source.Source)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let j ← Slice.index_usize complaints c
    let i ← lift (UScalar.cast .Usize j)
    let i1 ← i - 1#usize
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U8)) dealt.parts i1
    let rest ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        Std.U8) v { start := wire.CAPSULE }
    let i2 ← lift (UScalar.cast .U8 j)
    let out1 ← alloc.vec.Vec.push out i2
    let z ← deal.coins seed j
    let a ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) z
    let s ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a ()
    let out2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s
    let i3 := Slice.len rest
    let i4 ← lift (UScalar.cast .U32 i3)
    let a1 ← lift (core.num.U32.to_le_bytes i4)
    let s1 ← lift (Array.to_slice a1)
    let out3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out2 s1
    let out4 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out3 rest
    ok (cont (iter1, out4))

/-- [varve::count::answer_all]: loop 0:
    Source: 'varve/src/count.rs' -/
@[rust_loop]
def _root_.varve.count.answer_all_loop
  (iter : core.ops.range.Range Std.Usize) (complaints : Slice Std.U16)
  (dealt : deal.Dealt) (seed : source.Source) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => count.answer_all_loop.body complaints dealt seed
      iter1 out1)
    (iter, out)

/-- [varve::count::answer_all]:
    Source: 'varve/src/count.rs' -/
def _root_.varve.count.answer_all
  (complaints : Slice Std.U16) (dealt : deal.Dealt) (seed : source.Source)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len complaints
  count.answer_all_loop { start := 0#usize, «end» := i } complaints dealt seed
    out

/-- [varve::count::answer]: loop body 0:
    Source: 'varve/src/count.rs' -/
@[rust_loop_body]
def _root_.varve.count.answer_loop.body
  (f : Std.Usize) (me : Std.U16) (held : Slice count.Held) (dealt : deal.Dealt)
  (seed : source.Source) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let h ← Slice.index_usize held k
    if h.dealer = me
    then
      let h1 ← Slice.index_usize held k
      let i := alloc.vec.Vec.len h1.complaints
      if i <= f
      then
        let h2 ← Slice.index_usize held k
        let s := alloc.vec.Vec.deref h2.complaints
        let out1 ← count.answer_all s dealt seed out
        ok (cont (iter1, out1))
      else ok (cont (iter1, out))
    else ok (cont (iter1, out))

/-- [varve::count::answer]: loop 0:
    Source: 'varve/src/count.rs' -/
@[rust_loop]
def _root_.varve.count.answer_loop
  (iter : core.ops.range.Range Std.Usize) (f : Std.Usize) (me : Std.U16)
  (held : Slice count.Held) (dealt : deal.Dealt) (seed : source.Source)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => count.answer_loop.body f me held dealt seed iter1
      out1)
    (iter, out)

/-- [varve::count::answer]:
    Source: 'varve/src/count.rs' -/
def _root_.varve.count.answer
  (f : Std.Usize) (me : Std.U16) (held : Slice count.Held) (dealt : deal.Dealt)
  (seed : source.Source) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len held
  count.answer_loop { start := 0#usize, «end» := i } f me held dealt seed
    (alloc.vec.Vec.new Std.U8)

/-- [varve::count::find]: loop body 0:
    Source: 'varve/src/count.rs' -/
@[rust_loop_body]
def _root_.varve.count.find_loop.body
  (body : Slice Std.U8) (j : Std.U16) («at» : Std.Usize) :
  Result (ControlFlow Std.Usize (Option log.Span))
  := do
  let i := Slice.len body
  let i1 ← i - «at»
  if i1 >= 37#usize
  then
    let i2 ← «at» + 33#usize
    let len ← wire.length_at body i2
    let i3 := Slice.len body
    let i4 ← i3 - «at»
    let i5 ← i4 - 37#usize
    if len > i5
    then ok (done none)
    else
      let i6 ← Slice.index_usize body «at»
      let i7 ← lift (UScalar.cast .U16 i6)
      if i7 = j
      then
        let i8 ← «at» + 1#usize
        let i9 ← «at» + 37#usize
        let i10 ← i9 + len
        ok (done (some { «from» := i8, «to» := i10 }))
      else let i8 ← 37#usize + len
           let at1 ← «at» + i8
           ok (cont at1)
  else ok (done none)

/-- [varve::count::find]: loop 0:
    Source: 'varve/src/count.rs' -/
@[rust_loop]
def _root_.varve.count.find_loop
  (body : Slice Std.U8) (j : Std.U16) («at» : Std.Usize) :
  Result (Option log.Span)
  := do
  loop
    (fun at1 => count.find_loop.body body j at1)
    «at»

/-- [varve::count::find]:
    Source: 'varve/src/count.rs' -/
@[reducible]
def _root_.varve.count.find
  (body : Slice Std.U8) (j : Std.U16) : Result (Option log.Span) := do
  count.find_loop body j 0#usize

/-- [varve::count::reopened]:
    Source: 'varve/src/count.rs' -/
def _root_.varve.count.reopened
  (frame : deal.Frame) (h : count.Held) (j : Std.U16) (body : Slice Std.U8) :
  Result (Option (alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.U16))))
  := do
  let o ← count.find body j
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s := alloc.vec.Vec.deref h.parts
    let s1 := alloc.vec.Vec.deref h.sums
    let a ← wire.key_at body val.from
    let i ← val.from + 36#usize
    let s2 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) body { start := i, «end» := val.to }
    deal.Frame.reopen frame h.dealer j s s1 a s2
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      (alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.U16))) residual

/-- [varve::count::settle_one]: loop body 0:
    Source: 'varve/src/count.rs' -/
@[rust_loop_body]
def _root_.varve.count.settle_one_loop.body
  (frame : deal.Frame) (i : Std.U16) (a : Array Std.U8 48#usize)
  (v : alloc.vec.Vec (Array Std.U8 48#usize))
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U16))
  (o : Option (alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.U16))))
  (i1 : Std.Usize) (v2 : alloc.vec.Vec Std.U16) (body : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize) (open1 : alloc.vec.Vec Std.U16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U16)) (alloc.vec.Vec Std.U16))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done open1)
  | some c =>
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U16) v2 c
    let o2 ←
      count.reopened frame
        {
          dealer := i,
          id := a,
          parts := v,
          sums := v1,
          shares := o,
          passed := i1,
          complaints := v2
        } i2 body
    let b := core.option.Option.is_none o2
    if b
    then
      let i3 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U16) v2
          c
      let open2 ← alloc.vec.Vec.push open1 i3
      ok (cont (iter1, open2))
    else ok (cont (iter1, open1))

/-- [varve::count::settle_one]: loop 0:
    Source: 'varve/src/count.rs' -/
@[rust_loop]
def _root_.varve.count.settle_one_loop
  (iter : core.ops.range.Range Std.Usize) (frame : deal.Frame) (i : Std.U16)
  (a : Array Std.U8 48#usize) (v : alloc.vec.Vec (Array Std.U8 48#usize))
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U16))
  (o : Option (alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.U16))))
  (i1 : Std.Usize) (v2 : alloc.vec.Vec Std.U16) (body : Slice Std.U8)
  (open1 : alloc.vec.Vec Std.U16) :
  Result (alloc.vec.Vec Std.U16)
  := do
  loop
    (fun (iter1, open2) => count.settle_one_loop.body frame i a v v1 o i1 v2
      body iter1 open2)
    (iter, open1)

/-- [varve::count::settle_one]:
    Source: 'varve/src/count.rs' -/
def _root_.varve.count.settle_one
  (frame : deal.Frame) (h : count.Held) (body : Slice Std.U8) :
  Result count.Held
  := do
  let i := alloc.vec.Vec.len h.complaints
  let open1 ←
    count.settle_one_loop { start := 0#usize, «end» := i } frame h.dealer 
      h.id h.parts h.sums h.shares h.passed h.complaints body
      (alloc.vec.Vec.new Std.U16)
  ok { h with complaints := open1 }

/-- [varve::count::settle]: loop body 0:
    Source: 'varve/src/count.rs' -/
@[rust_loop_body]
def _root_.varve.count.settle_loop.body
  (frame : deal.Frame) (posts : Slice log.Post) (incoming : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize) (held : Slice count.Held) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice count.Held))
    (Slice count.Held))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done held)
  | some k =>
    let h ← Slice.index_usize held k
    let o1 ← log.by posts h.dealer
    match o1 with
    | none => ok (cont (iter1, held))
    | some i =>
      let (h1, index_mut_back) ← Slice.index_mut_usize held k
      let p ← Slice.index_usize posts i
      let p1 ← Slice.index_usize posts i
      let s ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) incoming
          { start := p.body.from, «end» := p1.body.to }
      let h2 ← count.settle_one frame h1 s
      let s1 := index_mut_back h2
      ok (cont (iter1, s1))

/-- [varve::count::settle]: loop 0:
    Source: 'varve/src/count.rs' -/
@[rust_loop]
def _root_.varve.count.settle_loop
  (iter : core.ops.range.Range Std.Usize) (frame : deal.Frame)
  (held : Slice count.Held) (posts : Slice log.Post) (incoming : Slice Std.U8)
  :
  Result (Slice count.Held)
  := do
  loop
    (fun (iter1, held1) => count.settle_loop.body frame posts incoming iter1
      held1)
    (iter, held)

/-- [varve::count::settle]:
    Source: 'varve/src/count.rs' -/
def _root_.varve.count.settle
  (frame : deal.Frame) (held : Slice count.Held) (posts : Slice log.Post)
  (incoming : Slice Std.U8) :
  Result (Slice count.Held)
  := do
  let i := Slice.len held
  count.settle_loop { start := 0#usize, «end» := i } frame held posts incoming

/-- [varve::count::counted]: loop body 0:
    Source: 'varve/src/count.rs' -/
@[rust_loop_body]
def _root_.varve.count.counted_loop.body
  (need : Std.Usize) (rest : alloc.vec.Vec count.Held)
  (out : alloc.vec.Vec count.Held) :
  Result (ControlFlow ((alloc.vec.Vec count.Held) × (alloc.vec.Vec count.Held))
    (alloc.vec.Vec count.Held))
  := do
  let (o, rest1) ← alloc.vec.Vec.pop Global rest
  match o with
  | none => ok (done out)
  | some h =>
    if h.passed >= need
    then
      let b ← alloc.vec.Vec.is_empty Global h.complaints
      if b
      then let out1 ← alloc.vec.Vec.push out h
           ok (cont (rest1, out1))
      else ok (cont (rest1, out))
    else ok (cont (rest1, out))

/-- [varve::count::counted]: loop 0:
    Source: 'varve/src/count.rs' -/
@[rust_loop]
def _root_.varve.count.counted_loop
  (rest : alloc.vec.Vec count.Held) (need : Std.Usize)
  (out : alloc.vec.Vec count.Held) :
  Result (alloc.vec.Vec count.Held)
  := do
  loop
    (fun (rest1, out1) => count.counted_loop.body need rest1 out1)
    (rest, out)

/-- [varve::count::counted]:
    Source: 'varve/src/count.rs' -/
def _root_.varve.count.counted
  (held : alloc.vec.Vec count.Held) (need : Std.Usize) :
  Result (alloc.vec.Vec count.Held)
  := do
  let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut held)
  let s1 ← lift (core.slice.Slice.reverse s)
  let held1 := deref_mut_back s1
  count.counted_loop held1 need (alloc.vec.Vec.new count.Held)

/-- [varve::count::digest]: loop body 0:
    Source: 'varve/src/count.rs' -/
@[rust_loop_body]
def _root_.varve.count.digest_loop.body
  (counted : Slice count.Held) (iter : core.ops.range.Range Std.Usize)
  (list : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done list)
  | some k =>
    let h ← Slice.index_usize counted k
    let i ← lift (UScalar.cast .U8 h.dealer)
    let list1 ← alloc.vec.Vec.push list i
    let h1 ← Slice.index_usize counted k
    let s ← lift (Array.to_slice h1.id)
    let list2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 list1 s
    ok (cont (iter1, list2))

/-- [varve::count::digest]: loop 0:
    Source: 'varve/src/count.rs' -/
@[rust_loop]
def _root_.varve.count.digest_loop
  (iter : core.ops.range.Range Std.Usize) (counted : Slice count.Held)
  (list : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, list1) => count.digest_loop.body counted iter1 list1)
    (iter, list)

/-- [varve::count::digest]:
    Source: 'varve/src/count.rs' -/
def _root_.varve.count.digest
  (run : Array Std.U8 48#usize) (counted : Slice count.Held) :
  Result (Array Std.U8 48#usize)
  := do
  let i := Slice.len counted
  let list ←
    count.digest_loop { start := 0#usize, «end» := i } counted
      (alloc.vec.Vec.new Std.U8)
  let s := alloc.vec.Vec.deref list
  hash.counted run s

/-- [varve::count::joins]: loop body 0:
    Source: 'varve/src/count.rs' -/
@[rust_loop_body]
def _root_.varve.count.joins_loop.body
  (extra : Std.Usize) (posts : Slice log.Post) (incoming : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize) (joins : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done joins)
  | some i =>
    let p ← Slice.index_usize posts i
    let p1 ← Slice.index_usize posts i
    let body ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) incoming { start := p.body.from, «end» := p1.body.to }
    let i1 := Slice.len body
    let i2 ← wire.CAPSULE + extra
    if i1 = i2
    then
      let s ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) body
          { «end» := wire.CAPSULE }
      let b ← ext.kem_key_valid s
      if b
      then
        let p2 ← Slice.index_usize posts i
        let i3 ← lift (UScalar.cast .U8 p2.sender)
        let joins1 ← alloc.vec.Vec.push joins i3
        let joins2 ←
          alloc.vec.Vec.extend_from_slice core.clone.CloneU8 joins1 body
        ok (cont (iter1, joins2))
      else ok (cont (iter1, joins))
    else ok (cont (iter1, joins))

/-- [varve::count::joins]: loop 0:
    Source: 'varve/src/count.rs' -/
@[rust_loop]
def _root_.varve.count.joins_loop
  (iter : core.ops.range.Range Std.Usize) (extra : Std.Usize)
  (posts : Slice log.Post) (incoming : Slice Std.U8)
  (joins : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, joins1) => count.joins_loop.body extra posts incoming iter1
      joins1)
    (iter, joins)

/-- [varve::count::joins]:
    Source: 'varve/src/count.rs' -/
def _root_.varve.count.joins
  (extra : Std.Usize) (posts : Slice log.Post) (incoming : Slice Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len posts
  count.joins_loop { start := 0#usize, «end» := i } extra posts incoming
    (alloc.vec.Vec.new Std.U8)

/-- [varve::count::names]:
    Source: 'varve/src/count.rs' -/
def _root_.varve.count.names
  (context : Array Std.U8 48#usize) (run : Array Std.U8 48#usize)
  (joins : Slice Std.U8) :
  Result Bool
  := do
  let a ← hash.run context joins
  let s ← lift (Array.to_slice a)
  let s1 ← lift (Array.to_slice run)
  wire.same s s1

/-- [varve::count::frame]: loop body 0:
    Source: 'varve/src/count.rs' -/
@[rust_loop_body]
def _root_.varve.count.frame_loop.body
  (extra : Std.Usize) (posts : Slice log.Post) (incoming : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize) (members : alloc.vec.Vec Std.U16)
  (keys : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (joins : alloc.vec.Vec Std.U8)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U16) × (alloc.vec.Vec (alloc.vec.Vec Std.U8)) × (alloc.vec.Vec Std.U8))
    ((alloc.vec.Vec Std.U16) × (alloc.vec.Vec (alloc.vec.Vec Std.U8)) ×
    (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (members, keys, joins))
  | some i =>
    let p ← Slice.index_usize posts i
    let p1 ← Slice.index_usize posts i
    let body ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) incoming { start := p.body.from, «end» := p1.body.to }
    let i1 := Slice.len body
    let i2 ← wire.CAPSULE + extra
    if i1 = i2
    then
      let s ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) body
          { «end» := wire.CAPSULE }
      let b ← ext.kem_key_valid s
      if b
      then
        let p2 ← Slice.index_usize posts i
        let members1 ← alloc.vec.Vec.push members p2.sender
        let s1 ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) body
            { «end» := wire.CAPSULE }
        let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 s1
        let keys1 ← alloc.vec.Vec.push keys v
        let p3 ← Slice.index_usize posts i
        let i3 ← lift (UScalar.cast .U8 p3.sender)
        let joins1 ← alloc.vec.Vec.push joins i3
        let joins2 ←
          alloc.vec.Vec.extend_from_slice core.clone.CloneU8 joins1 body
        ok (cont (iter1, members1, keys1, joins2))
      else ok (cont (iter1, members, keys, joins))
    else ok (cont (iter1, members, keys, joins))

/-- [varve::count::frame]: loop 0:
    Source: 'varve/src/count.rs' -/
@[rust_loop]
def _root_.varve.count.frame_loop
  (iter : core.ops.range.Range Std.Usize) (extra : Std.Usize)
  (posts : Slice log.Post) (incoming : Slice Std.U8)
  (members : alloc.vec.Vec Std.U16)
  (keys : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (joins : alloc.vec.Vec Std.U8)
  :
  Result ((alloc.vec.Vec Std.U16) × (alloc.vec.Vec (alloc.vec.Vec Std.U8)) ×
    (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, members1, keys1, joins1) => count.frame_loop.body extra posts
      incoming iter1 members1 keys1 joins1)
    (iter, members, keys, joins)

/-- [varve::count::frame]:
    Source: 'varve/src/count.rs' -/
def _root_.varve.count.frame
  (n : Std.Usize) (context : Array Std.U8 48#usize) (extra : Std.Usize)
  (posts : Slice log.Post) (incoming : Slice Std.U8) :
  Result deal.Frame
  := do
  let i := Slice.len posts
  let (members, keys, joins) ←
    count.frame_loop { start := 0#usize, «end» := i } extra posts incoming
      (alloc.vec.Vec.new Std.U16) (alloc.vec.Vec.new (alloc.vec.Vec Std.U8))
      (alloc.vec.Vec.new Std.U8)
  let s := alloc.vec.Vec.deref joins
  let a ← hash.run context s
  ok
    { run := a, n, members, keys, sharings := (alloc.vec.Vec.new deal.Sharing)
    }

/-- [varve::count::kem_seed]:
    Source: 'varve/src/count.rs' -/
def _root_.varve.count.kem_seed
  (seed : source.Source) :
  Result (zeroize.Zeroizing (Array Std.U8 64#usize))
  := do
  source.Source.wide seed 0#u8 0#u16

/-- [varve::count::signer]:
    Source: 'varve/src/count.rs' -/
def _root_.varve.count.signer
  (seed : source.Source) :
  Result (Option (ext.SigningKey × (alloc.vec.Vec Std.U8)))
  := do
  let z ← source.Source.key seed 6#u8 0#u16
  let a ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) z
  ext.phase_pair a

end varve
