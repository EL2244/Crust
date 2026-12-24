-- Written by code/translate.sh from the crate gauss. Do not edit.
import Aeneas
import Rust.Std.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace gauss

/-- [gauss::width::Width]
    Source: 'common/gauss/src/width.rs' -/
structure width.Width where
  levels : Std.Usize
  ladder : Array Std.U8 12#usize
  bits : Std.Usize
  offset : Std.U32
  pattern : Array (Array Std.U8 64#usize) 104#usize

/-- [gauss::Shape]
    Source: 'common/gauss/src/lib.rs' -/
structure Shape where
  one : width.Width
  two : width.Width
  l : Std.Usize
  k : Std.Usize

/-- [gauss::width::Stack]
    Source: 'common/gauss/src/width.rs' -/
structure width.Stack where
  cells : Array Std.U8 256#usize
  len : Std.Usize

/-- [gauss::sampler::Ties]
    Source: 'common/gauss/src/sampler.rs' -/
structure sampler.Ties where
  low : Std.U64
  high : Std.U64
  four : Std.U64

/-- [gauss::sampler::Work]
    Source: 'common/gauss/src/sampler.rs' -/
structure sampler.Work where
  planes : Array Std.U64 7616#usize
  cells : Array (Array Std.U64 4#usize) 256#usize
  sets : Array (Array (Array Std.U64 4#usize) 16#usize) 64#usize
  entry : Array (Array Std.U64 4#usize) 104#usize
  ties : sampler.Ties
  fill : Array Std.U64 5#usize

/-- [gauss::Planes]
    Source: 'common/gauss/src/lib.rs' -/
structure Planes where
  one : width.Width
  l : Std.Usize

end gauss
