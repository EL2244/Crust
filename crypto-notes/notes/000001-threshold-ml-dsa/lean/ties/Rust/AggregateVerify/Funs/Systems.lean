-- Written by code/translate.sh from the crate aggregate-verify. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Mldsa.Funs
import Rust.Registry.Funs
import Rust.AggregateVerify.Funs.Field
import Rust.AggregateVerify.Funs.FormsLevel3
import Rust.AggregateVerify.Funs.FormsTwoLayer
import Rust.AggregateVerify.Funs.Header
import Rust.AggregateVerify.Funs.Lib
import Rust.AggregateVerify.Funs.Pins
import Rust.AggregateVerify.Funs.PinsFields
import Rust.AggregateVerify.Funs.PinsRing
import Rust.AggregateVerify.Funs.PinsTwoLayer
import Rust.AggregateVerify.Funs.SystemsKey
import Rust.AggregateVerify.Funs.SystemsPinned
import Rust.AggregateVerify.Funs.SystemsSystem
import Rust.AggregateVerify.Funs.TableAccumulator
import Rust.AggregateVerify.Funs.TableTerms
import Rust.AggregateVerify.Funs.Tests
import Rust.AggregateVerify.Models.Ext
import Rust.AggregateVerify.Models.Plain
import Rust.AggregateVerify.Types.Header
import Rust.AggregateVerify.Types.Pins
import Rust.AggregateVerify.Types.PinsPin
import Rust.AggregateVerify.Types.Systems
import Rust.AggregateVerify.Types.SystemsSystem
import Rust.AggregateVerify.Types.TableTerms
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace aggregate_verify

variable [X : Ext]

/-- [aggregate_verify::systems::classes_of]: loop body 0:
    Source: 'aggregate/verify/src/systems.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.systems.classes_of_loop.body
  (pins1 : Slice pins.SystemPin) (c : header.Header)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let sp ← Slice.index_usize pins1 i
    let b ← systems.serves c sp.pin
    if b
    then
      let sp1 ← Slice.index_usize pins1 i
      let out1 ← alloc.vec.Vec.push out sp1.class
      ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [aggregate_verify::systems::classes_of]: loop 0:
    Source: 'aggregate/verify/src/systems.rs' -/
@[rust_loop]
def _root_.aggregate_verify.systems.classes_of_loop
  (iter : core.ops.range.Range Std.Usize) (pins1 : Slice pins.SystemPin)
  (c : header.Header) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => systems.classes_of_loop.body pins1 c iter1 out1)
    (iter, out)

/-- [aggregate_verify::systems::classes_of]:
    Source: 'aggregate/verify/src/systems.rs' -/
def _root_.aggregate_verify.systems.classes_of
  (pins1 : Slice pins.SystemPin) (c : header.Header) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len pins1
  systems.classes_of_loop { start := 0#usize, «end» := i } pins1 c
    (alloc.vec.Vec.new Std.U8)

/-- [aggregate_verify::systems::sibling]: loop body 0:
    Source: 'aggregate/verify/src/systems.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.systems.sibling_loop.body
  (pins1 : Slice pins.SystemPin)
  (there : Slice (Option ((systems.system.System 4#usize) × (alloc.vec.Vec
  (Option Std.Usize))))) (i : Std.Usize) (j : Std.Usize) :
  Result (ControlFlow Std.Usize Std.Usize)
  := do
  if j < i
  then
    let o ← Slice.index_usize there j
    let b := core.option.Option.is_some o
    if b
    then
      let sp ← Slice.index_usize pins1 j
      let i1 ← pins.fields.Pin.ln sp.pin
      let sp1 ← Slice.index_usize pins1 i
      let i2 ← pins.fields.Pin.ln sp1.pin
      if i1 = i2
      then
        let sp2 ← Slice.index_usize pins1 j
        let s ← pins.fields.Pin.terms sp2.pin
        let sp3 ← Slice.index_usize pins1 i
        let s1 ← pins.fields.Pin.terms sp3.pin
        let b1 ← core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 s s1
        if b1
        then ok (done j)
        else let j1 ← j + 1#usize
             ok (cont j1)
      else let j1 ← j + 1#usize
           ok (cont j1)
    else let j1 ← j + 1#usize
         ok (cont j1)
  else ok (done j)

/-- [aggregate_verify::systems::sibling]: loop 0:
    Source: 'aggregate/verify/src/systems.rs' -/
@[rust_loop]
def _root_.aggregate_verify.systems.sibling_loop
  (pins1 : Slice pins.SystemPin)
  (there : Slice (Option ((systems.system.System 4#usize) × (alloc.vec.Vec
  (Option Std.Usize))))) (i : Std.Usize) (j : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun j1 => systems.sibling_loop.body pins1 there i j1)
    j

/-- [aggregate_verify::systems::sibling]:
    Source: 'aggregate/verify/src/systems.rs' -/
@[reducible]
def _root_.aggregate_verify.systems.sibling
  (pins1 : Slice pins.SystemPin)
  (there : Slice (Option ((systems.system.System 4#usize) × (alloc.vec.Vec
  (Option Std.Usize))))) (i : Std.Usize) :
  Result Std.Usize
  := do
  systems.sibling_loop pins1 there i 0#usize

/-- [aggregate_verify::systems::list_of]:
    Source: 'aggregate/verify/src/systems.rs' -/
def _root_.aggregate_verify.systems.list_of
  («with» : Option (systems.system.System 4#usize)) :
  Result (Option (table.terms.Terms 4#usize))
  := do
  match «with» with
  | none => ok none
  | some s =>
    let t ← table.terms.Terms.Insts.CoreCloneClone.clone s.terms
    ok (some t)

/-- [aggregate_verify::systems::label_with_class]:
    Source: 'aggregate/verify/src/systems.rs' -/
def _root_.aggregate_verify.systems.label_with_class (p : pins.SystemPin) : Result Std.U64 := do
  let i ← systems.pinned.label_of p.pin
  let i1 ← lift (core.convert.num.FromU64U8.from p.class)
  let i2 ← i1 <<< 48#i32
  ok (i ||| i2)

/-- [aggregate_verify::systems::decoded]:
    Source: 'aggregate/verify/src/systems.rs' -/
def _root_.aggregate_verify.systems.decoded
  (p : pins.SystemPin) («with» : Option (systems.system.System 4#usize)) :
  Result (Option ((systems.system.System 4#usize) × (alloc.vec.Vec (Option
    Std.Usize))))
  := do
  let s ← pins.fields.Pin.prefix p.pin
  let r ← base.words s
  let o ← core.result.Result.ok r
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s1 := alloc.vec.Vec.deref val
    let i ← systems.label_with_class p
    let o1 ← systems.list_of «with»
    let o2 ← systems.pinned.listed p.pin s1 i o1
    let cf1 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o2
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let (kp, kinds, terms) := val1
      let s2 := alloc.vec.Vec.deref val
      let s3 := alloc.vec.Vec.deref kp.kinds
      let v ← systems.key.kind_words s2 s3
      let s4 := alloc.vec.Vec.deref v
      let i1 ← pins.fields.Pin.ln p.pin
      let r1 ← systems.system.System4.with_accumulator s4 terms «with» i1
      let o3 ← core.result.Result.ok r1
      let cf2 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o3
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let o4 ← systems.pinned.list_test val2.terms p.pin
        let cf3 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o4
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let o5 ← forms.two_layer.test p val2
          let cf4 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o5
          match cf4 with
          | core.ops.control_flow.ControlFlow.Continue _ =>
            ok (some (val2, kinds))
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
              ((systems.system.System 4#usize) × (alloc.vec.Vec (Option
              Std.Usize))) residual
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
            ((systems.system.System 4#usize) × (alloc.vec.Vec (Option
            Std.Usize))) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
          ((systems.system.System 4#usize) × (alloc.vec.Vec (Option
          Std.Usize))) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
        ((systems.system.System 4#usize) × (alloc.vec.Vec (Option Std.Usize)))
        residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      ((systems.system.System 4#usize) × (alloc.vec.Vec (Option Std.Usize)))
      residual

/-- [aggregate_verify::systems::decode_sharing]:
    Source: 'aggregate/verify/src/systems.rs' -/
def _root_.aggregate_verify.systems.decode_sharing
  (p : pins.SystemPin) («with» : systems.system.System 4#usize) :
  Result (Option ((systems.system.System 4#usize) × (alloc.vec.Vec (Option
    Std.Usize))))
  := do
  systems.decoded p (some «with»)

/-- [aggregate_verify::systems::decode]:
    Source: 'aggregate/verify/src/systems.rs' -/
def _root_.aggregate_verify.systems.decode
  (p : pins.SystemPin) :
  Result (Option ((systems.system.System 4#usize) × (alloc.vec.Vec (Option
    Std.Usize))))
  := do
  systems.decoded p none

/-- [aggregate_verify::systems::decode_beside]:
    Source: 'aggregate/verify/src/systems.rs' -/
def _root_.aggregate_verify.systems.decode_beside
  (pins1 : Slice pins.SystemPin)
  (there : Slice (Option ((systems.system.System 4#usize) × (alloc.vec.Vec
  (Option Std.Usize))))) (i : Std.Usize) :
  Result (Option ((systems.system.System 4#usize) × (alloc.vec.Vec (Option
    Std.Usize))))
  := do
  let j ← systems.sibling pins1 there i
  if j = i
  then let sp ← Slice.index_usize pins1 i
       systems.decode sp
  else
    let o ← Slice.index_usize there j
    match o with
    | none => ok none
    | some s =>
      let sp ← Slice.index_usize pins1 i
      let (s1, _) := s
      systems.decode_sharing sp s1

/-- [aggregate_verify::systems::decode_wanted]:
    Source: 'aggregate/verify/src/systems.rs' -/
def _root_.aggregate_verify.systems.decode_wanted
  (pins1 : Slice pins.SystemPin)
  (there : Slice (Option ((systems.system.System 4#usize) × (alloc.vec.Vec
  (Option Std.Usize))))) (i : Std.Usize) (wanted : Slice Std.U8) :
  Result (Option ((systems.system.System 4#usize) × (alloc.vec.Vec (Option
    Std.Usize))))
  := do
  let sp ← Slice.index_usize pins1 i
  let b ← core.slice.Slice.contains core.cmp.PartialEqU8 wanted sp.class
  if b
  then systems.decode_beside pins1 there i
  else ok none

/-- [aggregate_verify::systems::pins_of]:
    Source: 'aggregate/verify/src/systems.rs' -/
def _root_.aggregate_verify.systems.pins_of
  (version : header.Version) : Result (alloc.vec.Vec pins.SystemPin) := do
  match version with
  | header.Version.Tree => ok (alloc.vec.Vec.new pins.SystemPin)
  | header.Version.Level3 => ok (alloc.vec.Vec.new pins.SystemPin)
  | header.Version.Ring =>
    let s ← lift (Array.to_slice pins.ring.RING)
    alloc.slice.Slice.to_vec pins.SystemPin.Insts.CoreCloneClone s
  | header.Version.Module =>
    let s ← lift (Array.to_slice pins.two_layer.TWO_LAYER)
    alloc.slice.Slice.to_vec pins.SystemPin.Insts.CoreCloneClone s

/-- [aggregate_verify::systems::load]: loop body 0:
    Source: 'aggregate/verify/src/systems.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.systems.load_loop.body
  (wanted : Slice Std.U8) (pins1 : alloc.vec.Vec pins.SystemPin)
  (iter : core.ops.range.Range Std.Usize)
  (there : alloc.vec.Vec (Option ((systems.system.System 4#usize) ×
  (alloc.vec.Vec (Option Std.Usize))))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Option ((systems.system.System 4#usize) × (alloc.vec.Vec (Option
    Std.Usize)))))) (alloc.vec.Vec (Option ((systems.system.System 4#usize) ×
    (alloc.vec.Vec (Option Std.Usize))))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done there)
  | some i =>
    let s := alloc.vec.Vec.deref pins1
    let s1 := alloc.vec.Vec.deref there
    let t ← systems.decode_wanted s s1 i wanted
    let there1 ← alloc.vec.Vec.push there t
    ok (cont (iter1, there1))

/-- [aggregate_verify::systems::load]: loop 0:
    Source: 'aggregate/verify/src/systems.rs' -/
@[rust_loop]
def _root_.aggregate_verify.systems.load_loop
  (iter : core.ops.range.Range Std.Usize) (wanted : Slice Std.U8)
  (pins1 : alloc.vec.Vec pins.SystemPin)
  (there : alloc.vec.Vec (Option ((systems.system.System 4#usize) ×
  (alloc.vec.Vec (Option Std.Usize))))) :
  Result (alloc.vec.Vec (Option ((systems.system.System 4#usize) ×
    (alloc.vec.Vec (Option Std.Usize)))))
  := do
  loop
    (fun (iter1, there1) => systems.load_loop.body wanted pins1 iter1 there1)
    (iter, there)

/-- [aggregate_verify::systems::load]:
    Source: 'aggregate/verify/src/systems.rs' -/
def _root_.aggregate_verify.systems.load
  (version : header.Version) (wanted : Slice Std.U8) :
  Result systems.Systems
  := do
  let pins1 ← systems.pins_of version
  let i := alloc.vec.Vec.len pins1
  let there :=
    alloc.vec.Vec.with_capacity (Option ((systems.system.System 4#usize) ×
      (alloc.vec.Vec (Option Std.Usize)))) i
  let i1 := alloc.vec.Vec.len pins1
  let there1 ←
    systems.load_loop { start := 0#usize, «end» := i1 } wanted pins1 there
  ok
    {
      version,
      pins := pins1,
      below := (alloc.vec.Vec.new pins.pin.Pin),
      there := there1
    }

/-- [aggregate_verify::systems::load_for]:
    Source: 'aggregate/verify/src/systems.rs' -/
def _root_.aggregate_verify.systems.load_for
  (version : header.Version) (c : header.Header) : Result systems.Systems := do
  let v ← systems.pins_of version
  let s := alloc.vec.Vec.deref v
  let v1 ← systems.classes_of s c
  let s1 := alloc.vec.Vec.deref v1
  systems.load version s1

/-- [aggregate_verify::systems::{impl aggregate_verify::systems::Source for aggregate_verify::systems::Systems}::pins_below]:
    Source: 'aggregate/verify/src/systems.rs' -/
def _root_.aggregate_verify.systems.Systems.Insts.Aggregate_verifySystemsSource.pins_below
  (self : systems.Systems) : Result (Slice pins.pin.Pin) := do
  ok (alloc.vec.Vec.deref self.below)

/-- [aggregate_verify::systems::{impl aggregate_verify::systems::Source for aggregate_verify::systems::Systems}::ready]:
    Source: 'aggregate/verify/src/systems.rs' -/
def _root_.aggregate_verify.systems.Systems.Insts.Aggregate_verifySystemsSource.ready
  (self : systems.Systems) (i : Std.Usize) :
  Result (Option ((systems.system.System 4#usize) × (alloc.vec.Vec (Option
    Std.Usize))))
  := do
  let i1 := alloc.vec.Vec.len self.there
  if i >= i1
  then ok none
  else
    let o ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option
        ((systems.system.System 4#usize) × (alloc.vec.Vec (Option
        Std.Usize))))) self.there i
    match o with
    | none => ok none
    | some _ => ok o

/-- [aggregate_verify::systems::{impl aggregate_verify::systems::Source for aggregate_verify::systems::Systems}::pins]:
    Source: 'aggregate/verify/src/systems.rs' -/
def _root_.aggregate_verify.systems.Systems.Insts.Aggregate_verifySystemsSource.pins
  (self : systems.Systems) : Result (Slice pins.SystemPin) := do
  ok (alloc.vec.Vec.deref self.pins)

/-- Trait implementation: [aggregate_verify::systems::{impl aggregate_verify::systems::Source for aggregate_verify::systems::Systems}]
    Source: 'aggregate/verify/src/systems.rs' -/
@[reducible]
def _root_.aggregate_verify.systems.Systems.Insts.Aggregate_verifySystemsSource : systems.Source
  systems.Systems := {
  pins := systems.Systems.Insts.Aggregate_verifySystemsSource.pins
  ready := systems.Systems.Insts.Aggregate_verifySystemsSource.ready
  pins_below := systems.Systems.Insts.Aggregate_verifySystemsSource.pins_below
}

/-- [aggregate_verify::systems::bytes_under]:
    Source: 'aggregate/verify/src/systems.rs' -/
def _root_.aggregate_verify.systems.bytes_under
  (p : pins.SystemPin) (c : header.Header) (head : Std.Usize)
  (carried : Option Std.Usize) :
  Result (Option Std.Usize)
  := do
  let i ← pins.fields.Pin.max_words p.pin
  let i1 ← lift (UScalar.cast .Usize i)
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch carried
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let o ← lift (Usize.checked_add i1 val)
    let cf1 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let o1 ← lift (Usize.checked_mul val1 8#usize)
      let cf2 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let v ← header.Header.impl.version c
        let b ← header.Version.wide v
        let head1 ← if b
                    then forms.two_layer.head c p.class
                    else ok head
        ok (Usize.checked_add val2 head1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
          Std.Usize residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
        Std.Usize residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      Std.Usize residual

/-- [aggregate_verify::systems::longest]: loop body 0:
    Source: 'aggregate/verify/src/systems.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.systems.longest_loop.body
  (pins1 : Slice pins.SystemPin) (c : header.Header) (head : Std.Usize)
  (carried : Option Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (most : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done most)
  | some i =>
    let sp ← Slice.index_usize pins1 i
    let b ← systems.serves c sp.pin
    if b
    then
      let sp1 ← Slice.index_usize pins1 i
      let o1 ← systems.bytes_under sp1 c head carried
      match o1 with
      | none => ok (done 0#usize)
      | some b1 =>
        let most1 ← core.cmp.Ord.max.trait_default core.cmp.OrdUsize b1 most
        ok (cont (iter1, most1))
    else ok (cont (iter1, most))

/-- [aggregate_verify::systems::longest]: loop 0:
    Source: 'aggregate/verify/src/systems.rs' -/
@[rust_loop]
def _root_.aggregate_verify.systems.longest_loop
  (iter : core.ops.range.Range Std.Usize) (pins1 : Slice pins.SystemPin)
  (c : header.Header) (head : Std.Usize) (carried : Option Std.Usize)
  (most : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, most1) => systems.longest_loop.body pins1 c head carried iter1
      most1)
    (iter, most)

/-- [aggregate_verify::systems::longest]:
    Source: 'aggregate/verify/src/systems.rs' -/
def _root_.aggregate_verify.systems.longest
  (pins1 : Slice pins.SystemPin) (c : header.Header) (head : Std.Usize)
  (carried : Option Std.Usize) :
  Result Std.Usize
  := do
  let i := Slice.len pins1
  systems.longest_loop { start := 0#usize, «end» := i } pins1 c head carried
    0#usize

/-- [aggregate_verify::systems::carried_below]: loop body 0:
    Source: 'aggregate/verify/src/systems.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.systems.carried_below_loop.body
  (pins1 : Slice pins.pin.Pin) (c : header.Header)
  (iter : core.ops.range.Range Std.Usize) :
  Result (ControlFlow (core.ops.range.Range Std.Usize) (Option Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done none)
  | some i =>
    let p ← Slice.index_usize pins1 i
    let b ← systems.serves c p
    if b
    then
      let p1 ← Slice.index_usize pins1 i
      let i1 ← pins.fields.Pin.nv p1
      let i2 ← lift (UScalar.cast .Usize i1)
      let o1 ← lift (Usize.checked_add i2 1#usize)
      let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let o2 ← lift (Usize.checked_mul val systems.ED)
        ok (done o2)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let o2 ←
          core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
            Std.Usize residual
        ok (done o2)
    else ok (cont iter1)

/-- [aggregate_verify::systems::carried_below]: loop 0:
    Source: 'aggregate/verify/src/systems.rs' -/
@[rust_loop]
def _root_.aggregate_verify.systems.carried_below_loop
  (iter : core.ops.range.Range Std.Usize) (pins1 : Slice pins.pin.Pin)
  (c : header.Header) :
  Result (Option Std.Usize)
  := do
  loop
    (fun iter1 => systems.carried_below_loop.body pins1 c iter1)
    iter

/-- [aggregate_verify::systems::carried_below]:
    Source: 'aggregate/verify/src/systems.rs' -/
def _root_.aggregate_verify.systems.carried_below
  (pins1 : Slice pins.pin.Pin) (c : header.Header) :
  Result (Option Std.Usize)
  := do
  let i := Slice.len pins1
  systems.carried_below_loop { start := 0#usize, «end» := i } pins1 c

/-- [aggregate_verify::systems::max_len_in]:
    Source: 'aggregate/verify/src/systems.rs' -/
def _root_.aggregate_verify.systems.max_len_in
  {T0 : Type} (SourceInst : systems.Source T0) (s : T0) (c : header.Header) :
  Result Std.Usize
  := do
  let i ← header.Header.impl.n c
  let i1 ← lift (UScalar.cast .Usize i)
  let bitmap ← core.num.Usize.div_ceil i1 8#usize
  let v ← header.Header.impl.version c
  let (head, carried) ←
    match v with
    | header.Version.Tree =>
      do
      let i2 ← 2#usize + bitmap
      let s1 ← SourceInst.pins_below s
      let o ← systems.carried_below s1 c
      ok (i2, o)
    | header.Version.Level3 =>
      do
      let i2 ← 1#usize + bitmap
      let i3 ← forms.level3.CARRIED_WORDS
      ok (i2, some i3)
    | header.Version.Ring =>
      do
      let i2 ← header.Header.impl.ln c
      let i3 ← table.accumulator.columns i2
      let i4 ← table.accumulator.words i3
      ok (0#usize, some i4)
    | header.Version.Module =>
      do
      let i2 ← header.Header.impl.ln c
      let i3 ← table.accumulator.columns i2
      let i4 ← table.accumulator.words i3
      ok (0#usize, some i4)
  let s1 ← SourceInst.pins s
  systems.longest s1 c head carried

/-- [aggregate_verify::systems::max_len]:
    Source: 'aggregate/verify/src/systems.rs' -/
def _root_.aggregate_verify.systems.max_len (c : header.Header) : Result Std.Usize := do
  let v ← header.Header.impl.version c
  let b ← header.Version.wide v
  if b
  then
    let v1 ← header.Header.impl.version c
    let s ← lift (Array.to_slice (Std.Array.empty Std.U8))
    let s1 ← systems.load v1 s
    systems.max_len_in systems.Systems.Insts.Aggregate_verifySystemsSource s1 c
  else systems.max_len_other c

/-- [aggregate_verify::systems::all_ready]: loop body 0:
    Source: 'aggregate/verify/src/systems.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.systems.all_ready_loop.body
  {T0 : Type} (SourceInst : systems.Source T0) (s : T0) (c : header.Header)
  (pins1 : Slice pins.SystemPin) (iter : core.ops.range.Range Std.Usize) :
  Result (ControlFlow (core.ops.range.Range Std.Usize) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done true)
  | some i =>
    let sp ← Slice.index_usize pins1 i
    let b ← systems.serves c sp.pin
    if b
    then
      let o1 ← SourceInst.ready s i
      let b1 := core.option.Option.is_none o1
      if b1
      then ok (done false)
      else ok (cont iter1)
    else ok (cont iter1)

/-- [aggregate_verify::systems::all_ready]: loop 0:
    Source: 'aggregate/verify/src/systems.rs' -/
@[rust_loop]
def _root_.aggregate_verify.systems.all_ready_loop
  {T0 : Type} (SourceInst : systems.Source T0)
  (iter : core.ops.range.Range Std.Usize) (s : T0) (c : header.Header)
  (pins1 : Slice pins.SystemPin) :
  Result Bool
  := do
  loop
    (fun iter1 => systems.all_ready_loop.body SourceInst s c pins1 iter1)
    iter

/-- [aggregate_verify::systems::all_ready]:
    Source: 'aggregate/verify/src/systems.rs' -/
def _root_.aggregate_verify.systems.all_ready
  {T0 : Type} (SourceInst : systems.Source T0) (s : T0) (c : header.Header) :
  Result Bool
  := do
  let pins1 ← SourceInst.pins s
  let i := Slice.len pins1
  systems.all_ready_loop SourceInst { start := 0#usize, «end» := i } s c pins1

/-- [aggregate_verify::systems::{aggregate_verify::systems::Systems}::serves]:
    Source: 'aggregate/verify/src/systems.rs' -/
def _root_.aggregate_verify.systems.Systems.serves
  (self : systems.Systems) (c : header.Header) : Result Bool := do
  let v ← header.Header.impl.version c
  let b ← header.Version.Insts.CoreCmpPartialEqVersion.eq self.version v
  if b
  then
    systems.all_ready systems.Systems.Insts.Aggregate_verifySystemsSource self
      c
  else ok false

end aggregate_verify
