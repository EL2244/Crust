-- Written by code/translate.sh from the crate large-engine. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.LargeEngine.Funs
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace large_engine

variable [X : large_engine.Ext]

/-- [large_engine::check::layout::Layout]
    Source: 'large-engine/src/check/layout.rs' -/
structure check.layout.Layout where
  width : Std.Usize
  stars : Std.Usize
  stay : Std.Usize
  each : Std.Usize
  blocks : alloc.vec.Vec Std.Usize

/-- [large_engine::program::Words]
    Source: 'large-engine/src/program.rs' -/
structure program.Words where
  pool : Std.Usize
  «at» : Std.Usize

/-- [large_engine::program::Wire]
    Source: 'large-engine/src/program.rs' -/
@[reducible]
def _root_.large_engine.program.Wire := Std.Usize

/-- [large_engine::program::Rows]
    Source: 'large-engine/src/program.rs' -/
structure program.Rows where
  blocks : alloc.vec.Vec Std.Usize
  x0 : program.Wire
  y0 : program.Wire
  masks : alloc.vec.Vec program.Wire
  beta : program.Wire
  last : program.Wire
  cover : program.Words

/-- [large_engine::program::Test]
    Source: 'large-engine/src/program.rs' -/
structure program.Test where
  ring : base.Ring
  form : program.Wire
  rows : Option program.Rows

/-- [large_engine::program::Shape]
    Source: 'large-engine/src/program.rs' -/
@[discriminant isize]
inductive program.Shape where
| Lanes : program.Shape
| Whole : program.Shape
| Equal : program.Shape
| Plain : program.Shape
| Level : program.Shape
| Low : Std.Usize → program.Shape
| OneLanes : program.Shape
| OneWhole : program.Shape
| OnePlain : program.Shape
| OneTrace : program.Shape

/-- [large_engine::program::To]
    Source: 'large-engine/src/program.rs' -/
@[discriminant isize]
inductive program.To where
| Rows : program.To
| Plain : program.To
| Slots : program.To
| Equal : program.To
| Same : program.Shape → program.To
| Load : program.To
| Packed : program.To
| Coordinates : Std.Usize → program.To
| Level : program.To

/-- [large_engine::program::Kind]
    Source: 'large-engine/src/program.rs' -/
@[discriminant isize]
inductive program.Kind where
| Gate : program.Words → program.Kind
| Lift :
  Std.Usize →
  program.Wire →
  Bool →
  program.Words →
  Option program.Words →
  program.Wire →
  program.Kind
| Values : program.To → program.Words → program.Kind

/-- [large_engine::program::Star]
    Source: 'large-engine/src/program.rs' -/
structure program.Star where
  x : program.Wire
  s : program.Wire
  period : Std.Usize
  runs : Std.Usize

/-- [large_engine::program::Form]
    Source: 'large-engine/src/program.rs' -/
structure program.Form where
  products : alloc.vec.Vec (program.Wire × program.Wire)
  linear : Option program.Wire
  star : Option program.Star

/-- [large_engine::program::Step]
    Source: 'large-engine/src/program.rs' -/
structure program.Step where
  round : Std.Usize
  kind : program.Kind
  ring : base.Ring
  count : Std.Usize
  form : program.Form
  out : program.Wire

/-- [large_engine::program::Op]
    Source: 'large-engine/src/program.rs' -/
@[discriminant isize]
inductive program.Op where
| Drawn : program.Words → program.Op
| Given : program.Op
| Chosen : Std.Usize → program.Op
| Kept : Std.Usize → program.Op
| Root : Std.Usize → program.Op
| Iota : Std.Usize → program.Op
| Sum : alloc.vec.Vec (program.Wire × Std.U64) → Std.U64 → program.Op
| Parity : program.Wire → program.Op
| Cast : program.Wire → program.Op
| Part : program.Wire → Std.Usize → program.Op
| Join : alloc.vec.Vec program.Wire → program.Op
| Pick : program.Wire → alloc.vec.Vec (Std.Usize × Bool) → program.Op

/-- [large_engine::program::Node]
    Source: 'large-engine/src/program.rs' -/
structure program.Node where
  ring : base.Ring
  count : Std.Usize
  shape : program.Shape
  op : program.Op
  ready : Std.Usize

/-- [large_engine::program::Code]
    Source: 'large-engine/src/program.rs' -/
@[discriminant isize]
inductive program.Code where
| Source : base.Ring → program.Shape → program.Code
| Gate : base.Ring → program.Code
| Zero : base.Ring → Bool → program.Code
| Lift : base.Ring → program.Code

/-- [large_engine::program::Plan]
    Source: 'large-engine/src/program.rs' -/
structure program.Plan where
  terms : points.Terms
  nodes : alloc.vec.Vec program.Node
  steps : alloc.vec.Vec program.Step
  pools : alloc.vec.Vec (program.Code × Std.Usize)
  last : Std.Usize
  tests : alloc.vec.Vec program.Test
  groups : Bool
  values : Bool

/-- [large_engine::keys::Keys]
    Source: 'large-engine/src/keys.rs' -/
structure keys.Keys where
  terms : points.Terms
  me : Std.Usize
  «name» : Array Std.U8 64#usize
  holders : Array Std.U8 64#usize
  pairs : alloc.vec.Vec (Array Std.U8 32#usize)
  groups : alloc.vec.Vec (Array Std.U8 32#usize)

/-- [large_engine::groups::Setup]
    Source: 'large-engine/src/groups.rs' -/
structure groups.Setup where
  keys : large_engine.keys.Keys
  round : Std.Usize
  salt : Array Std.U8 64#usize
  held : zeroize.Zeroizing (alloc.vec.Vec Std.U8)
  without : Std.U64

/-- [large_engine::keys::Salt]
    Source: 'large-engine/src/keys.rs' -/
structure keys.Salt where
  kid : Array Std.U8 64#usize
  setup : Array Std.U8 64#usize
  bytes : Array Std.U8 64#usize

/-- [large_engine::keys::Request]
    Source: 'large-engine/src/keys.rs' -/
structure keys.Request where
  kid : Array Std.U8 64#usize
  setup : Array Std.U8 64#usize
  body : alloc.vec.Vec Std.U8
  salts : alloc.vec.Vec (Array Std.U8 64#usize)

/-- [large_engine::list::Part]
    Source: 'large-engine/src/list.rs' -/
structure list.Part where
  ring : base.Ring
  count : Std.Usize
  degree : Std.Usize

/-- [large_engine::program::Lifted]
    Source: 'large-engine/src/program.rs' -/
structure program.Lifted where
  bit : program.Wire
  factors : (program.Wire × program.Wire)
  loose : Std.Usize

/-- [large_engine::program::Program]
    Source: 'large-engine/src/program.rs' -/
structure program.Program where
  plan : program.Plan
  refused : Bool

/-- [large_engine::setup::Setup]
    Source: 'large-engine/src/setup.rs' -/
structure setup.Setup where
  keys : large_engine.keys.Keys
  round : Std.Usize
  kems : alloc.vec.Vec Std.U8
  own : zeroize.Zeroizing (Array Std.U8 64#usize)
  fresh : zeroize.Zeroizing (Array Std.U8 64#usize)
  salt : Array Std.U8 64#usize
  held : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize))

end large_engine
