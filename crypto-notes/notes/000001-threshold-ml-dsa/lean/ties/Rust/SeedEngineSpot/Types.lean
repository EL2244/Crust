-- Written by code/translate.sh from the crate seed-engine. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.SeedEngine.Funs
import Rust.MldsaListed.Funs
import Rust.SeedEngineShort.Funs
import Rust.SeedEngineRings.Funs
import Rust.SeedEnginePlan.Funs
import Rust.SeedEngineRelay.Funs
import Rust.SeedEngineDraw.Funs
import Rust.SeedEngineFirm.Funs
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace seed_engine

variable [X : seed_engine.Ext]

/-- [seed_engine::firm::claims::Tag]
    Source: 'seed-engine/src/firm/claims.rs' -/
@[discriminant isize]
inductive firm.claims.Tag where
| Summary : firm.claims.Tag
| Value : firm.claims.Tag
| Claim : firm.claims.Tag
| Point : firm.claims.Tag
| Sketch : firm.claims.Tag

/-- [seed_engine::firm::claims::Signer]
    Source: 'seed-engine/src/firm/claims.rs' -/
structure firm.claims.Signer where
  me : Std.Usize
  key : mldsa.sign.SigningKey
  context : alloc.vec.Vec Std.U8
  coins : zeroize.Zeroizing (Array Std.U8 32#usize)
  more : zeroize.Zeroizing (Array Std.U8 32#usize)
  used : Std.U64

/-- [seed_engine::firm::spot::Spot]
    Source: 'seed-engine/src/firm/spot.rs' -/
structure firm.spot.Spot where
  rid : Array Std.U8 64#usize
  set : Std.U32
  «class» : firm.pads.Class
  round : Std.Usize
  view : Array Std.U8 64#usize
  first : Std.Usize
  count : Std.Usize
  step : Std.Usize

/-- [seed_engine::firm::spot::Signed]
    Source: 'seed-engine/src/firm/spot.rs' -/
structure firm.spot.Signed where
  «by» : Std.Usize
  values : alloc.vec.Vec Std.U8
  signature : alloc.vec.Vec Std.U8

/-- [seed_engine::firm::claims::Roster]
    Source: 'seed-engine/src/firm/claims.rs' -/
structure firm.claims.Roster where
  kid : Array Std.U8 64#usize
  keys : alloc.vec.Vec mldsa.verify.PublicKey
  context : alloc.vec.Vec Std.U8

/-- [seed_engine::firm::fit::At]
    Source: 'seed-engine/src/firm/fit.rs' -/
@[discriminant isize]
inductive firm.fit.At where
| Holder : Std.Usize → firm.fit.At
| Slot : Std.Usize → firm.fit.At

/-- [seed_engine::firm::fit::Field]
    Source: 'seed-engine/src/firm/fit.rs' -/
@[discriminant isize]
inductive firm.fit.Field where
| Big : small.Small → firm.fit.Field
| Long : firm.fit.Field
| Short : firm.fit.Field
| Large : firm.fit.Field

/-- [seed_engine::firm::sketch::Opened]
    Source: 'seed-engine/src/firm/sketch.rs' -/
structure firm.sketch.Opened where
  off : Std.U32
  key : Array Std.U8 32#usize
  mask : store.Data

end seed_engine
