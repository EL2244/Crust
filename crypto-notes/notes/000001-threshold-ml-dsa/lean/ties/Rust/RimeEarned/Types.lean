-- Written by code/translate.sh from the crate rime-earned. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.Mldsa.Funs
import Rust.Gauss.Funs
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace rime_earned

/-- [rime_earned::capped::wipe::Wiped]
    Source: 'rime-earned/src/capped/wipe.rs' -/
@[reducible]
def _root_.rime_earned.capped.wipe.Wiped (T : Type) := T

/-- [rime_earned::admit::Admit]
    Source: 'rime-earned/src/admit.rs' -/
structure admit.Admit where
  al1 : Std.I64
  al2 : Std.I64
  be1 : Std.I64
  be_w : Std.I64
  be_a : Std.I64
  be_d : Std.I64
  fm : Std.U64
  fe : Std.I64
  l1 : Std.Usize
  scored : Std.Usize

/-- [rime_earned::admit::Product]
    Source: 'rime-earned/src/admit.rs' -/
structure admit.Product where
  v : Std.U64
  x : Std.I64

/-- [rime_earned::capped::spectrum::Tables]
    Source: 'rime-earned/src/capped/spectrum.rs' -/
structure capped.spectrum.Tables where
  powers : alloc.vec.Vec (Array Std.I32 128#usize)
  kernel : alloc.vec.Vec (Array Std.I32 128#usize)

/-- [rime_earned::params::Places]
    Source: 'rime-earned/src/params.rs' -/
structure params.Places where
  m : Std.Usize
  «at» : alloc.vec.Vec Std.U8

/-- [rime_earned::params::Size]
    Source: 'rime-earned/src/params.rs' -/
structure params.Size where
  k : Std.Usize
  v : Std.U64
  w : alloc.vec.Vec Std.I64

/-- [rime_earned::params::Kind]
    Source: 'rime-earned/src/params.rs' -/
@[discriminant isize]
inductive params.Kind where
| Fixed : params.Kind
| Pieces : params.Kind
| Groups : params.Kind

/-- [rime_earned::params::Row]
    Source: 'rime-earned/src/params.rs' -/
structure params.Row where
  number : Std.U8
  kind : params.Kind
  set : mldsa.params.Set
  t : Std.Usize
  n : Std.Usize
  h : Std.Usize
  b1 : Std.U64
  bw : Std.U64
  ba : Std.U64
  bb : Std.U64
  l0 : Std.U32
  l : Std.U32
  ratio : Std.U32
  fine : Std.U32
  m : Std.Usize
  hw : Std.Usize
  ha : Std.Usize
  hb : Std.Usize
  cw : Std.U64
  ca : Std.U64
  cb : Std.U64
  d0 : Std.U32
  cap : Std.U32
  s0 : Std.U32
  ng : Std.Usize
  nk : Std.Usize
  listed : Std.Usize
  peak : Std.U32
  squares : Std.U32
  k : Std.Usize
  price : Std.U64
  ceiling : Std.U64
  lm : Std.U64
  x1 : Std.U64
  x2 : Std.U64
  p1 : Std.U64
  p2 : Std.U64
  gam : Std.U64
  nb1 : Std.U32
  nb2 : Std.U32
  chi : Std.U64
  a1 : Std.U64
  a2 : Std.U64
  nr : Std.U64
  fm : Std.U64
  fe : Std.U32
  nc : Std.U64
  lv : Std.U64
  dl : Std.U64
  counts : alloc.vec.Vec Std.U64
  sizes : alloc.vec.Vec params.Size

/-- [rime_earned::capped::round::Grid]
    Source: 'rime-earned/src/capped/round.rs' -/
structure capped.round.Grid where
  points : Std.U64
  step : Std.U64
  unit : Std.U64
  side : Std.U64
  kap : Std.U128
  shift : Std.U32
  inverse : Std.U128
  gam : Std.U128
  lam : Std.U128
  gam_lam : Std.U128
  c0 : Std.U128

/-- [rime_earned::capped::round::Gap]
    Source: 'rime-earned/src/capped/round.rs' -/
structure capped.round.Gap where
  down : Std.U128
  into : Std.U128
  past : Std.U128

/-- [rime_earned::capped::round::Count]
    Source: 'rime-earned/src/capped/round.rs' -/
structure capped.round.Count where
  sum : Std.U128
  passed : Std.U64

/-- [rime_earned::capped::spectrum::Sparse]
    Source: 'rime-earned/src/capped/spectrum.rs' -/
structure capped.spectrum.Sparse where
  len : Std.Usize
  «at» : Array Std.U8 64#usize
  back : Array Std.I16 512#usize

/-- [rime_earned::Abort]
    Source: 'rime-earned/src/lib.rs' -/
@[discriminant isize]
inductive Abort where
| Malformed : Abort
| Coordinator : Abort
| Party : Std.U16 → Abort
| Nobody : Abort
| Stale : Abort
| Waited : Abort
| Fault : Abort
| Check : Abort
| Refused : Abort

/-- [rime_earned::file::File]
    Source: 'rime-earned/src/file.rs' -/
structure file.File where
  gid : Array Std.U8 64#usize
  fd : Array Std.U8 64#usize
  dual : alloc.vec.Vec (Array Std.U8 256#usize)
  mu : alloc.vec.Vec (Array Std.I16 512#usize)
  y : alloc.vec.Vec (Array Std.I32 256#usize)
  v0 : Array Std.I32 256#usize
  high : alloc.vec.Vec (Array Std.U32 256#usize)

/-- [rime_earned::file::Offset]
    Source: 'rime-earned/src/file.rs' -/
structure file.Offset where
  u0 : Array Std.I32 256#usize
  b : Std.Usize
  o : alloc.vec.Vec Std.U32

/-- [rime_earned::file::Rate]
    Source: 'rime-earned/src/file.rs' -/
structure file.Rate where
  hints : Std.U64
  squares : Std.U64
  largest : Std.U32
  most : Std.U64
  turns : Bool

/-- [rime_earned::group::Group]
    Source: 'rime-earned/src/group.rs' -/
structure group.Group where
  row : params.Row
  did : Array Std.U8 64#usize
  gid : Array Std.U8 64#usize
  a : mldsa.ring.Matrix
  a1 : alloc.vec.Vec (Array Std.U32 256#usize)
  pk : alloc.vec.Vec Std.U8
  tr : Array Std.U8 64#usize
  low : alloc.vec.Vec (Array Std.I32 256#usize)
  images : alloc.vec.Vec (alloc.vec.Vec (Array Std.U32 256#usize))
  «public» : mldsa.verify.PublicKey
  wide : capped.round.Grid
  coarse : capped.round.Grid
  fine : capped.round.Grid
  first : gauss.Planes
  tables : capped.spectrum.Tables
  admit : rime_earned.admit.Admit
  moves : alloc.vec.Vec Std.U16
  «seal» : Std.U64

/-- [rime_earned::pick::Width]
    Source: 'rime-earned/src/pick.rs' -/
structure pick.Width where
  w : Std.I64
  inverse : Std.U64

/-- [rime_earned::frame::Framed]
    Source: 'rime-earned/src/frame.rs' -/
structure frame.Framed where
  label : alloc.vec.Vec Std.U8
  input : capped.wipe.Wiped (alloc.vec.Vec Std.U8)

/-- [rime_earned::nonce::Nonce]
    Source: 'rime-earned/src/nonce.rs' -/
structure nonce.Nonce where
  y : capped.wipe.Wiped (alloc.vec.Vec (Array Std.I32 256#usize))
  n : capped.wipe.Wiped (alloc.vec.Vec (Array Std.I32 256#usize))
  k : capped.wipe.Wiped (alloc.vec.Vec (Array Std.I16 256#usize))

/-- [rime_earned::pick::Fit]
    Source: 'rime-earned/src/pick.rs' -/
structure pick.Fit where
  c : Array Std.U32 256#usize
  spec : Array Std.U32 128#usize

/-- [rime_earned::pick::Pick]
    Source: 'rime-earned/src/pick.rs' -/
structure pick.Pick where
  w1 : alloc.vec.Vec (Array Std.U32 256#usize)
  ctilde : alloc.vec.Vec Std.U8
  fit : pick.Fit

/-- [rime_earned::pick::Candidate]
    Source: 'rime-earned/src/pick.rs' -/
structure pick.Candidate where
  n : Std.U16
  ctilde : alloc.vec.Vec Std.U8
  fit : pick.Fit

/-- [rime_earned::samples::Sample]
    Source: 'rime-earned/src/samples.rs' -/
structure samples.Sample where
  c : capped.spectrum.Sparse
  auto : Array Std.I32 128#usize
  sets : Array Std.U8 287#usize

/-- [rime_earned::steer::Steering]
    Source: 'rime-earned/src/steer.rs' -/
structure steer.Steering where
  image : alloc.vec.Vec (Array Std.U32 256#usize)
  first : alloc.vec.Vec (alloc.vec.Vec Std.U16)
  bounds : alloc.vec.Vec Std.U32

/-- [rime_earned::steer::Best]
    Source: 'rime-earned/src/steer.rs' -/
structure steer.Best where
  index : Std.U16
  score : Std.U32

/-- [rime_earned::view::Low]
    Source: 'rime-earned/src/view.rs' -/
structure view.Low where
  cm : Array Std.U8 64#usize
  pads : capped.wipe.Wiped (alloc.vec.Vec Std.U8)

/-- [rime_earned::view::High]
    Source: 'rime-earned/src/view.rs' -/
structure view.High where
  cm : Array Std.U8 64#usize
  top : capped.wipe.Wiped (alloc.vec.Vec Std.U8)
  fine : capped.wipe.Wiped (alloc.vec.Vec Std.U8)

/-- [rime_earned::view::Highs]
    Source: 'rime-earned/src/view.rs' -/
structure view.Highs where
  top : alloc.vec.Vec Std.U8
  fine : alloc.vec.Vec Std.U16

end rime_earned
