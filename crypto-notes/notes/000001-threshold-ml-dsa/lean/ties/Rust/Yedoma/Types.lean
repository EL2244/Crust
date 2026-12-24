-- Written by code/translate.sh from the crate yedoma. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.Mldsa.Funs
import Rust.Clmul.Funs
import Rust.SeedEngine.Funs
import Rust.SeedEngineShort.Funs
import Rust.SeedEngineRings.Funs
import Rust.SeedEnginePlan.Funs
import Rust.SeedEngineRelay.Funs
import Rust.SeedEngineDraw.Funs
import Rust.SeedEngineFirm.Funs
import Rust.SeedEngineSpot.Funs
import Rust.SeedEngineCheck.Funs
import Rust.SeedEngineLink.Funs
import Rust.SeedEngineSlots.Funs
import Rust.SeedEngineRun.Funs
import Rust.SeedEngineProgram.Funs
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace yedoma

/-- [yedoma::count::Table]
    Source: 'yedoma/src/count.rs' -/
structure count.Table where
  full : Std.U64
  rows : alloc.vec.Vec (Std.Usize × Std.U32)

/-- [yedoma::count::Count]
    Source: 'yedoma/src/count.rs' -/
@[discriminant isize]
inductive count.Count where
| Closed : count.Count
| Decided : count.Count
| Band : Std.Usize → alloc.vec.Vec Std.Usize → count.Count

/-- [yedoma::gates::Side]
    Source: 'yedoma/src/gates.rs' -/
structure gates.Side (W : Type) where
  wire : W
  start : Std.Isize
  row : Std.Isize
  step : Std.Isize

/-- [yedoma::gates::Sizes]
    Source: 'yedoma/src/gates.rs' -/
structure gates.Sizes where
  outer : Std.Usize
  rows : Std.Usize
  cols : Std.Usize
  inner : Std.Usize

/-- Trait declaration: [yedoma::gates::Gates]
    Source: 'yedoma/src/gates.rs' -/
structure gates.Gates (Self : Type) (Self_Wire : Type) (Self_Shown : Type)
  where
  coremarkerCopyInst : core.marker.Copy Self_Wire
  count : Self → Self_Wire → Result Std.Usize
  ready : Self → Self_Wire → Result Std.Usize
  xor : Self → Self_Wire → Self_Wire → Result (Self_Wire × Self)
  not : Self → Self_Wire → Result (Self_Wire × Self)
  and : Self → Self_Wire → Self_Shown → Result (Self_Wire × Self)
  zeros : Self → Std.Usize → Result (Self_Wire × Self)
  concat : Self → Slice (Self_Wire × Std.Usize × Std.Usize) → Result (Self_Wire
    × Self)
  keep : Self → alloc.vec.Vec (Self_Wire × Self_Wire) → Option Self_Wire →
    Result (Self_Wire × Self)
  keep_top : Self → alloc.vec.Vec (Self_Wire × Self_Wire) → Option Self_Wire →
    Result (Self_Wire × Self)
  dot : Self → gates.Side Self_Wire → gates.Side Self_Wire → gates.Sizes →
    Result (Self_Wire × Self)
  «open» : Self → Self_Wire → Std.Usize → Result (Self_Shown × Self)

/-- [yedoma::gates::Bit]
    Source: 'yedoma/src/gates.rs' -/
@[discriminant isize]
inductive gates.Bit (W : Type) where
| Zero : gates.Bit W
| One : gates.Bit W
| Is : W → gates.Bit W

/-- [yedoma::gates::Top]
    Source: 'yedoma/src/gates.rs' -/
@[discriminant isize]
inductive gates.Top where
| Joined : gates.Top
| Whole : gates.Top
| Spilled : gates.Top

/-- [yedoma::gates::Halves]
    Source: 'yedoma/src/gates.rs' -/
structure gates.Halves (W : Type) where
  low : alloc.vec.Vec (gates.Bit W)
  high : alloc.vec.Vec (gates.Bit W)
  root : gates.Bit W

/-- [yedoma::sealed::Seals]
    Source: 'yedoma/src/sealed.rs' -/
@[discriminant isize [0,1,3]]
inductive sealed.Seals where
| None : sealed.Seals
| All : sealed.Seals
| Lean : sealed.Seals

/-- [yedoma::profile::Profile]
    Source: 'yedoma/src/profile.rs' -/
structure profile.Profile where
  n : Std.Usize
  f : Std.Usize
  m : Std.Usize
  t : Std.Usize
  approvers : Std.Usize
  slots : Std.Usize
  fixed : Bool
  flat : Bool
  approval : Bool
  seals : sealed.Seals

/-- [yedoma::key::Group]
    Source: 'yedoma/src/key.rs' -/
structure key.Group where
  profile : yedoma.profile.Profile
  holders : Array Std.U8 64#usize
  kid : Array Std.U8 64#usize
  pk : alloc.vec.Vec Std.U8
  tr : Array Std.U8 64#usize
  a : mldsa.ring.Matrix
  t : Array (Array Std.U32 256#usize) 6#usize

/-- [yedoma::profile::Circulant]
    Source: 'yedoma/src/profile.rs' -/
structure profile.Circulant where
  size : Std.Usize
  shift : Std.Usize
  third : Option Std.Usize
  count : Std.Usize
  factors : Array (Std.Usize × Bool) 3#usize

/-- [yedoma::profile::Code]
    Source: 'yedoma/src/profile.rs' -/
@[discriminant isize]
inductive profile.Code where
| Leaders : Std.Usize → profile.Code
| Circulant : profile.Circulant → profile.Code

/-- [yedoma::key::Share]
    Source: 'yedoma/src/key.rs' -/
structure key.Share where
  group : key.Group
  me : Std.Usize
  long : alloc.vec.Vec Std.U32
  short : alloc.vec.Vec (alloc.vec.Vec Std.U32)
  origin : seed_engine.keys.Origin
  setup : Array Std.U8 64#usize

/-- [yedoma::items::Name]
    Source: 'yedoma/src/items.rs' -/
structure items.Name where
  batch : Array Std.U8 64#usize
  index : Std.Usize

/-- [yedoma::items::Origin]
    Source: 'yedoma/src/items.rs' -/
structure items.Origin where
  rid : Array Std.U8 64#usize
  index : Std.Usize
  preparers : Std.U32
  online : Std.U32

/-- [yedoma::items::Near]
    Source: 'yedoma/src/items.rs' -/
structure items.Near where
  slot : Std.Usize
  a : alloc.vec.Vec Std.U32
  b : alloc.vec.Vec Std.U32
  zeta : alloc.vec.Vec Std.U32
  lambda : alloc.vec.Vec Std.U64
  high : alloc.vec.Vec Std.U64
  low : alloc.vec.Vec Std.U64

/-- [yedoma::items::New]
    Source: 'yedoma/src/items.rs' -/
structure items.New where
  turn : Std.Usize
  slot : Std.Usize

/-- [yedoma::profile::Kind]
    Source: 'yedoma/src/profile.rs' -/
@[discriminant isize]
inductive profile.Kind where
| Low : profile.Kind
| Kept : profile.Kind
| Fresh : profile.Kind

/-- [yedoma::items::Part]
    Source: 'yedoma/src/items.rs' -/
structure items.Part where
  origin : items.Origin
  kind : profile.Kind
  new : items.New
  y : alloc.vec.Vec Std.U32
  summands : alloc.vec.Vec (alloc.vec.Vec Std.U32)
  own : alloc.vec.Vec Std.U32
  near : items.Near

/-- [yedoma::items::Low]
    Source: 'yedoma/src/items.rs' -/
structure items.Low where
  origin : items.Origin
  w1 : alloc.vec.Vec (alloc.vec.Vec Std.U64)
  near : items.Near

/-- [yedoma::items::Gate]
    Source: 'yedoma/src/items.rs' -/
structure items.Gate where
  origin : items.Origin
  m : alloc.vec.Vec Std.U32

/-- [yedoma::items::Named]
    Source: 'yedoma/src/items.rs' -/
@[discriminant isize]
inductive items.Named where
| New : Std.Usize → items.Named
| Carried : items.Name → items.Named

/-- [yedoma::items::Order]
    Source: 'yedoma/src/items.rs' -/
structure items.Order where
  online : Std.U32
  kept : alloc.vec.Vec items.New
  fresh : alloc.vec.Vec items.New
  attempts : alloc.vec.Vec (Array items.Named 2#usize)
  gates : Std.Usize

/-- [yedoma::items::Made]
    Source: 'yedoma/src/items.rs' -/
structure items.Made where
  digest : Array Std.U8 64#usize
  kept : alloc.vec.Vec (Option items.Part)
  fresh : alloc.vec.Vec (Option items.Part)
  attempts : alloc.vec.Vec (Option items.Low)
  gates : alloc.vec.Vec items.Gate

/-- [yedoma::items::Seen]
    Source: 'yedoma/src/items.rs' -/
structure items.Seen where
  rid : Array Std.U8 64#usize
  digest : Array Std.U8 64#usize
  kept : alloc.vec.Vec Bool
  fresh : alloc.vec.Vec Bool
  attempts : alloc.vec.Vec Bool

/-- [yedoma::lines::Word]
    Source: 'yedoma/src/lines.rs' -/
structure lines.Word (W : Type) where
  digits : alloc.vec.Vec (gates.Bit W)
  top : Std.U64

/-- [yedoma::lines::Nonce]
    Source: 'yedoma/src/lines.rs' -/
structure lines.Nonce (C : Type) (Clause0_Wire : Type) (Clause0_Shown : Type)
  where
  digits : alloc.vec.Vec Clause0_Wire
  top : Array Clause0_Shown 3#usize

/-- [yedoma::lines::Rounded]
    Source: 'yedoma/src/lines.rs' -/
structure lines.Rounded (C : Type) (Clause0_Wire : Type) (Clause0_Shown : Type)
  where
  w1 : alloc.vec.Vec Clause0_Wire
  flag : Clause0_Wire
  payload : alloc.vec.Vec Clause0_Wire

/-- [yedoma::lines::Digit]
    Source: 'yedoma/src/lines.rs' -/
structure lines.Digit (C : Type) (Clause0_Wire : Type) (Clause0_Shown : Type)
  where
  digits : alloc.vec.Vec Clause0_Wire
  top : Array Clause0_Shown 4#usize

/-- [yedoma::pool::State]
    Source: 'yedoma/src/pool.rs' -/
@[discriminant isize]
inductive pool.State where
| Free : pool.State
| Locked : pool.State
| Bound : items.Name → pool.State
| Spent : pool.State

/-- [yedoma::pool::Held]
    Source: 'yedoma/src/pool.rs' -/
structure pool.Held (T : Type) where
  «name» : items.Name
  item : T
  state : pool.State

/-- [yedoma::pool::Attempt]
    Source: 'yedoma/src/pool.rs' -/
structure pool.Attempt where
  «name» : items.Name
  low : items.Low
  kept : items.Name
  fresh : items.Part
  started : Bool

/-- [yedoma::pool::Pool]
    Source: 'yedoma/src/pool.rs' -/
structure pool.Pool where
  parts : alloc.vec.Vec (pool.Held items.Part)
  gates : alloc.vec.Vec (pool.Held items.Gate)
  attempts : alloc.vec.Vec pool.Attempt
  broken : Bool

/-- [yedoma::rule::Limits]
    Source: 'yedoma/src/rule.rs' -/
structure rule.Limits where
  without : Std.U64
  engine : Std.U64
  hints : Std.Usize

/-- [yedoma::profile::Shape]
    Source: 'yedoma/src/profile.rs' -/
structure profile.Shape where
  places : Std.Usize
  slots : Std.Usize
  inner : Std.Usize
  outer : Std.Usize
  levels : Std.Usize
  fans : Array Std.Usize 5#usize
  caps : Array Std.Usize 5#usize
  prefixes : Array Std.Usize 6#usize

/-- [yedoma::sort::Sorted]
    Source: 'yedoma/src/sort.rs' -/
structure sort.Sorted (C : Type) (Clause0_Wire : Type) (Clause0_Shown : Type)
  where
  place : alloc.vec.Vec Clause0_Wire
  payload : alloc.vec.Vec Clause0_Wire
  live : Clause0_Wire
  lambda : Clause0_Wire

/-- [yedoma::sort::Counts]
    Source: 'yedoma/src/sort.rs' -/
structure sort.Counts (W : Type) where
  wire : W
  outer : Std.Usize
  start : Std.Usize
  stride : Std.Usize
  len : Std.Usize

end yedoma
