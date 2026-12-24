-- Written by code/translate.sh from the crate moulin-majority-full. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinMajorityFull.Funs.Field
import Rust.MoulinMajorityFull.Funs.Hash
import Rust.MoulinMajorityFull.Funs.Secret
import Rust.MoulinMajorityFull.Funs.Wire
import Rust.MoulinMajorityFull.Models.Hash
import Rust.MoulinMajorityFull.Models.Types
import Rust.MoulinMajorityFull.Types.Field
import Rust.MoulinMajorityFull.Types.Fips
import Rust.MoulinMajorityFull.Types.Hash
import Rust.MoulinMajorityFull.Types.Secret
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_majority_full

variable [X : MoulinMajority.Rust.Ext]

/-- [moulin_majority_full::fips::K]
    Source: 'moulin/majority-full/src/fips.rs' -/
@[global_simps, irreducible] def _root_.moulin_majority_full.fips.K : Std.Usize := 6#usize

/-- [moulin_majority_full::fips::N]
    Source: 'moulin/majority-full/src/fips.rs' -/
@[global_simps, irreducible] def _root_.moulin_majority_full.fips.N : Std.Usize := 256#usize

/-- [moulin_majority_full::fips::LEN_K]
    Source: 'moulin/majority-full/src/fips.rs' -/
@[global_simps, irreducible]
def _root_.moulin_majority_full.fips.LEN_K : Result Std.Usize := fips.K * fips.N

/-- [moulin_majority_full::fips::L]
    Source: 'moulin/majority-full/src/fips.rs' -/
@[global_simps, irreducible] def _root_.moulin_majority_full.fips.L : Std.Usize := 5#usize

/-- [moulin_majority_full::fips::LEN_L]
    Source: 'moulin/majority-full/src/fips.rs' -/
@[global_simps, irreducible]
def _root_.moulin_majority_full.fips.LEN_L : Result Std.Usize := fips.L * fips.N

/-- [moulin_majority_full::fips::{moulin_majority_full::fips::PublicKey}::matrix]:
    Source: 'moulin/majority-full/src/fips.rs' -/
def _root_.moulin_majority_full.fips.PublicKey.impl.matrix
  (self : fips.PublicKey) : Result fips.Matrix := do
  ok self.matrix

/-- [moulin_majority_full::fips::{moulin_majority_full::fips::Matrix}::entry]:
    Source: 'moulin/majority-full/src/fips.rs' -/
def _root_.moulin_majority_full.fips.Matrix.entry
  (self : fips.Matrix) (c : Std.Usize) (j : Std.Usize) : Result field.Fq := do
  let i ← c / fips.N
  let i1 ← fips.L * i
  let i2 ← i1 + j
  let i3 ← fips.N * i2
  let i4 ← c % fips.N
  let i5 ← i3 + i4
  alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Fq)
    self.entries i5

/-- [moulin_majority_full::fips::{moulin_majority_full::fips::Matrix}::row]: loop body 0:
    Source: 'moulin/majority-full/src/fips.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.fips.Matrix.row_loop.body
  (self : fips.Matrix) (v : Slice field.Fq) (c : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (sum : field.Fq) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × field.Fq) field.Fq)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some j =>
    let i ← fips.N * j
    let i1 ← c % fips.N
    let i2 ← i + i1
    let f ← Slice.index_usize v i2
    let f1 ← fips.Matrix.entry self c j
    let f2 ← field.Fq.Insts.CoreOpsArithMulFqFq.mul f f1
    let sum1 ← field.Fq.Insts.CoreOpsArithAddFqFq.add sum f2
    ok (cont (iter1, sum1))

/-- [moulin_majority_full::fips::{moulin_majority_full::fips::Matrix}::row]: loop 0:
    Source: 'moulin/majority-full/src/fips.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.fips.Matrix.row_loop
  (iter : core.ops.range.Range Std.Usize) (self : fips.Matrix)
  (v : Slice field.Fq) (c : Std.Usize) (sum : field.Fq) :
  Result field.Fq
  := do
  loop
    (fun (iter1, sum1) => fips.Matrix.row_loop.body self v c iter1 sum1)
    (iter, sum)

/-- [moulin_majority_full::fips::{moulin_majority_full::fips::Matrix}::row]:
    Source: 'moulin/majority-full/src/fips.rs' -/
@[reducible]
def _root_.moulin_majority_full.fips.Matrix.row
  (self : fips.Matrix) (v : Slice field.Fq) (c : Std.Usize) :
  Result field.Fq
  := do
  fips.Matrix.row_loop { start := 0#usize, «end» := fips.L } self v c
    field.Fq.ZERO

/-- [moulin_majority_full::fips::{moulin_majority_full::fips::Matrix}::rows]: loop body 0:
    Source: 'moulin/majority-full/src/fips.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.fips.Matrix.rows_loop.body
  (self : fips.Matrix) (v : Slice field.Fq)
  (iter : core.ops.range.Range Std.Usize) (product : Slice field.Fq) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice field.Fq))
    (Slice field.Fq))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done product)
  | some c =>
    let f ← fips.Matrix.row self v c
    let s ← Slice.update product c f
    ok (cont (iter1, s))

/-- [moulin_majority_full::fips::{moulin_majority_full::fips::Matrix}::rows]: loop 0:
    Source: 'moulin/majority-full/src/fips.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.fips.Matrix.rows_loop
  (iter : core.ops.range.Range Std.Usize) (self : fips.Matrix)
  (v : Slice field.Fq) (product : Slice field.Fq) :
  Result (Slice field.Fq)
  := do
  loop
    (fun (iter1, product1) => fips.Matrix.rows_loop.body self v iter1 product1)
    (iter, product)

/-- [moulin_majority_full::fips::{moulin_majority_full::fips::Matrix}::rows]:
    Source: 'moulin/majority-full/src/fips.rs' -/
def _root_.moulin_majority_full.fips.Matrix.rows
  (self : fips.Matrix) (v : Slice field.Fq) (product : Slice field.Fq) :
  Result (Slice field.Fq)
  := do
  let i ← fips.LEN_K
  fips.Matrix.rows_loop { start := 0#usize, «end» := i } self v product

/-- [moulin_majority_full::fips::scale]: loop body 0:
    Source: 'moulin/majority-full/src/fips.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.fips.scale_loop.body
  (factor : field.Fq) (iter : core.ops.range.Range Std.Usize)
  (w : Slice field.Fq) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice field.Fq))
    (Slice field.Fq))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done w)
  | some k =>
    let f ← Slice.index_usize w k
    let f1 ← field.Fq.Insts.CoreOpsArithMulFqFq.mul f factor
    let s ← Slice.update w k f1
    ok (cont (iter1, s))

/-- [moulin_majority_full::fips::scale]: loop 0:
    Source: 'moulin/majority-full/src/fips.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.fips.scale_loop
  (iter : core.ops.range.Range Std.Usize) (w : Slice field.Fq)
  (factor : field.Fq) :
  Result (Slice field.Fq)
  := do
  loop
    (fun (iter1, w1) => fips.scale_loop.body factor iter1 w1)
    (iter, w)

/-- [moulin_majority_full::fips::scale]:
    Source: 'moulin/majority-full/src/fips.rs' -/
def _root_.moulin_majority_full.fips.scale
  (w : Slice field.Fq) (factor : field.Fq) : Result (Slice field.Fq) := do
  let i := Slice.len w
  fips.scale_loop { start := 0#usize, «end» := i } w factor

/-- [moulin_majority_full::fips::inverse_block]: loop body 0:
    Source: 'moulin/majority-full/src/fips.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.fips.inverse_block_loop.body
  (len : Std.Usize) (zeta : field.Fq) (iter : core.ops.range.Range Std.Usize)
  (w : Slice field.Fq) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice field.Fq))
    (Slice field.Fq))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done w)
  | some j =>
    let a ← Slice.index_usize w j
    let i ← j + len
    let b ← Slice.index_usize w i
    let f ← field.Fq.Insts.CoreOpsArithAddFqFq.add a b
    let w1 ← Slice.update w j f
    let f1 ← field.Fq.Insts.CoreOpsArithSubFqFq.sub b a
    let f2 ← field.Fq.Insts.CoreOpsArithMulFqFq.mul f1 zeta
    let i1 ← j + len
    let s ← Slice.update w1 i1 f2
    ok (cont (iter1, s))

/-- [moulin_majority_full::fips::inverse_block]: loop 0:
    Source: 'moulin/majority-full/src/fips.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.fips.inverse_block_loop
  (iter : core.ops.range.Range Std.Usize) (w : Slice field.Fq)
  (len : Std.Usize) (zeta : field.Fq) :
  Result (Slice field.Fq)
  := do
  loop
    (fun (iter1, w1) => fips.inverse_block_loop.body len zeta iter1 w1)
    (iter, w)

/-- [moulin_majority_full::fips::inverse_block]:
    Source: 'moulin/majority-full/src/fips.rs' -/
def _root_.moulin_majority_full.fips.inverse_block
  (w : Slice field.Fq) (start : Std.Usize) (len : Std.Usize) (zeta : field.Fq)
  :
  Result (Slice field.Fq)
  := do
  let i ← start + len
  fips.inverse_block_loop { start, «end» := i } w len zeta

/-- [moulin_majority_full::fips::ZETAS]
    Source: 'moulin/majority-full/src/fips.rs' -/
@[global_simps, irreducible]
def _root_.moulin_majority_full.fips.ZETAS : Array Std.U32 256#usize :=
  Array.make 256#usize [
    1#u32, 4808194#u32, 3765607#u32, 3761513#u32, 5178923#u32, 5496691#u32,
    5234739#u32, 5178987#u32, 7778734#u32, 3542485#u32, 2682288#u32,
    2129892#u32, 3764867#u32, 7375178#u32, 557458#u32, 7159240#u32,
    5010068#u32, 4317364#u32, 2663378#u32, 6705802#u32, 4855975#u32,
    7946292#u32, 676590#u32, 7044481#u32, 5152541#u32, 1714295#u32,
    2453983#u32, 1460718#u32, 7737789#u32, 4795319#u32, 2815639#u32,
    2283733#u32, 3602218#u32, 3182878#u32, 2740543#u32, 4793971#u32,
    5269599#u32, 2101410#u32, 3704823#u32, 1159875#u32, 394148#u32, 928749#u32,
    1095468#u32, 4874037#u32, 2071829#u32, 4361428#u32, 3241972#u32,
    2156050#u32, 3415069#u32, 1759347#u32, 7562881#u32, 4805951#u32,
    3756790#u32, 6444618#u32, 6663429#u32, 4430364#u32, 5483103#u32,
    3192354#u32, 556856#u32, 3870317#u32, 2917338#u32, 1853806#u32,
    3345963#u32, 1858416#u32, 3073009#u32, 1277625#u32, 5744944#u32,
    3852015#u32, 4183372#u32, 5157610#u32, 5258977#u32, 8106357#u32,
    2508980#u32, 2028118#u32, 1937570#u32, 4564692#u32, 2811291#u32,
    5396636#u32, 7270901#u32, 4158088#u32, 1528066#u32, 482649#u32,
    1148858#u32, 5418153#u32, 7814814#u32, 169688#u32, 2462444#u32,
    5046034#u32, 4213992#u32, 4892034#u32, 1987814#u32, 5183169#u32,
    1736313#u32, 235407#u32, 5130263#u32, 3258457#u32, 5801164#u32,
    1787943#u32, 5989328#u32, 6125690#u32, 3482206#u32, 4197502#u32,
    7080401#u32, 6018354#u32, 7062739#u32, 2461387#u32, 3035980#u32,
    621164#u32, 3901472#u32, 7153756#u32, 2925816#u32, 3374250#u32,
    1356448#u32, 5604662#u32, 2683270#u32, 5601629#u32, 4912752#u32,
    2312838#u32, 7727142#u32, 7921254#u32, 348812#u32, 8052569#u32,
    1011223#u32, 6026202#u32, 4561790#u32, 6458164#u32, 6143691#u32,
    1744507#u32, 1753#u32, 6444997#u32, 5720892#u32, 6924527#u32, 2660408#u32,
    6600190#u32, 8321269#u32, 2772600#u32, 1182243#u32, 87208#u32, 636927#u32,
    4415111#u32, 4423672#u32, 6084020#u32, 5095502#u32, 4663471#u32,
    8352605#u32, 822541#u32, 1009365#u32, 5926272#u32, 6400920#u32,
    1596822#u32, 4423473#u32, 4620952#u32, 6695264#u32, 4969849#u32,
    2678278#u32, 4611469#u32, 4829411#u32, 635956#u32, 8129971#u32,
    5925040#u32, 4234153#u32, 6607829#u32, 2192938#u32, 6653329#u32,
    2387513#u32, 4768667#u32, 8111961#u32, 5199961#u32, 3747250#u32,
    2296099#u32, 1239911#u32, 4541938#u32, 3195676#u32, 2642980#u32,
    1254190#u32, 8368000#u32, 2998219#u32, 141835#u32, 8291116#u32,
    2513018#u32, 7025525#u32, 613238#u32, 7070156#u32, 6161950#u32,
    7921677#u32, 6458423#u32, 4040196#u32, 4908348#u32, 2039144#u32,
    6500539#u32, 7561656#u32, 6201452#u32, 6757063#u32, 2105286#u32,
    6006015#u32, 6346610#u32, 586241#u32, 7200804#u32, 527981#u32, 5637006#u32,
    6903432#u32, 1994046#u32, 2491325#u32, 6987258#u32, 507927#u32,
    7192532#u32, 7655613#u32, 6545891#u32, 5346675#u32, 8041997#u32,
    2647994#u32, 3009748#u32, 5767564#u32, 4148469#u32, 749577#u32,
    4357667#u32, 3980599#u32, 2569011#u32, 6764887#u32, 1723229#u32,
    1665318#u32, 2028038#u32, 1163598#u32, 5011144#u32, 3994671#u32,
    8368538#u32, 7009900#u32, 3020393#u32, 3363542#u32, 214880#u32, 545376#u32,
    7609976#u32, 3105558#u32, 7277073#u32, 508145#u32, 7826699#u32, 860144#u32,
    3430436#u32, 140244#u32, 6866265#u32, 6195333#u32, 3123762#u32,
    2358373#u32, 6187330#u32, 5365997#u32, 6663603#u32, 2926054#u32,
    7987710#u32, 8077412#u32, 3531229#u32, 4405932#u32, 4606686#u32,
    1900052#u32, 7598542#u32, 1054478#u32, 7648983#u32
    ]

/-- [moulin_majority_full::fips::zeta]:
    Source: 'moulin/majority-full/src/fips.rs' -/
def _root_.moulin_majority_full.fips.zeta (k : Std.Usize) : Result field.Fq := do
  let i ← Array.index_usize fips.ZETAS k
  let i1 ← lift (UScalar.cast .U64 i)
  field.Fq.reduce i1

/-- [moulin_majority_full::fips::inverse_layer]: loop body 0:
    Source: 'moulin/majority-full/src/fips.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.fips.inverse_layer_loop.body
  (len : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (w : Slice field.Fq) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice field.Fq))
    (Slice field.Fq))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done w)
  | some block =>
    let i ← 2#usize * len
    let i1 ← i * block
    let i2 ← fips.N / len
    let i3 ← i2 - 1#usize
    let i4 ← 2#usize * len
    let i5 ← fips.N / i4
    let i6 ← block % i5
    let i7 ← i3 - i6
    let f ← fips.zeta i7
    let w1 ← fips.inverse_block w i1 len f
    ok (cont (iter1, w1))

/-- [moulin_majority_full::fips::inverse_layer]: loop 0:
    Source: 'moulin/majority-full/src/fips.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.fips.inverse_layer_loop
  (iter : core.ops.range.Range Std.Usize) (w : Slice field.Fq)
  (len : Std.Usize) :
  Result (Slice field.Fq)
  := do
  loop
    (fun (iter1, w1) => fips.inverse_layer_loop.body len iter1 w1)
    (iter, w)

/-- [moulin_majority_full::fips::inverse_layer]:
    Source: 'moulin/majority-full/src/fips.rs' -/
def _root_.moulin_majority_full.fips.inverse_layer
  (w : Slice field.Fq) (len : Std.Usize) : Result (Slice field.Fq) := do
  let i := Slice.len w
  let i1 ← 2#usize * len
  let i2 ← i / i1
  fips.inverse_layer_loop { start := 0#usize, «end» := i2 } w len

/-- [moulin_majority_full::fips::inverse_ntt]: loop body 0:
    Source: 'moulin/majority-full/src/fips.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.fips.inverse_ntt_loop.body
  (w : Slice field.Fq) (len : Std.Usize) :
  Result (ControlFlow ((Slice field.Fq) × Std.Usize) (Slice field.Fq))
  := do
  if len < fips.N
  then
    let w1 ← fips.inverse_layer w len
    let len1 ← len * 2#usize
    ok (cont (w1, len1))
  else ok (done w)

/-- [moulin_majority_full::fips::inverse_ntt]: loop 0:
    Source: 'moulin/majority-full/src/fips.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.fips.inverse_ntt_loop
  (w : Slice field.Fq) (len : Std.Usize) : Result (Slice field.Fq) := do
  loop
    (fun (w1, len1) => fips.inverse_ntt_loop.body w1 len1)
    (w, len)

/-- [moulin_majority_full::fips::inverse_ntt]:
    Source: 'moulin/majority-full/src/fips.rs' -/
def _root_.moulin_majority_full.fips.inverse_ntt (w : Slice field.Fq) : Result (Slice field.Fq) := do
  let w1 ← fips.inverse_ntt_loop w 1#usize
  let f ← field.Fq.reduce 8347681#u64
  fips.scale w1 f

/-- [moulin_majority_full::fips::forward_block]: loop body 0:
    Source: 'moulin/majority-full/src/fips.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.fips.forward_block_loop.body
  (len : Std.Usize) (zeta : field.Fq) (iter : core.ops.range.Range Std.Usize)
  (w : Slice field.Fq) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice field.Fq))
    (Slice field.Fq))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done w)
  | some j =>
    let a ← Slice.index_usize w j
    let i ← j + len
    let f ← Slice.index_usize w i
    let turned ← field.Fq.Insts.CoreOpsArithMulFqFq.mul f zeta
    let f1 ← field.Fq.Insts.CoreOpsArithAddFqFq.add a turned
    let w1 ← Slice.update w j f1
    let f2 ← field.Fq.Insts.CoreOpsArithSubFqFq.sub a turned
    let i1 ← j + len
    let s ← Slice.update w1 i1 f2
    ok (cont (iter1, s))

/-- [moulin_majority_full::fips::forward_block]: loop 0:
    Source: 'moulin/majority-full/src/fips.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.fips.forward_block_loop
  (iter : core.ops.range.Range Std.Usize) (w : Slice field.Fq)
  (len : Std.Usize) (zeta : field.Fq) :
  Result (Slice field.Fq)
  := do
  loop
    (fun (iter1, w1) => fips.forward_block_loop.body len zeta iter1 w1)
    (iter, w)

/-- [moulin_majority_full::fips::forward_block]:
    Source: 'moulin/majority-full/src/fips.rs' -/
def _root_.moulin_majority_full.fips.forward_block
  (w : Slice field.Fq) (start : Std.Usize) (len : Std.Usize) (zeta : field.Fq)
  :
  Result (Slice field.Fq)
  := do
  let i ← start + len
  fips.forward_block_loop { start, «end» := i } w len zeta

/-- [moulin_majority_full::fips::forward_layer]: loop body 0:
    Source: 'moulin/majority-full/src/fips.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.fips.forward_layer_loop.body
  (len : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (w : Slice field.Fq) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice field.Fq))
    (Slice field.Fq))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done w)
  | some block =>
    let i ← 2#usize * len
    let i1 ← i * block
    let i2 ← 2#usize * len
    let i3 ← fips.N / i2
    let i4 ← 2#usize * len
    let i5 ← fips.N / i4
    let i6 ← block % i5
    let i7 ← i3 + i6
    let f ← fips.zeta i7
    let w1 ← fips.forward_block w i1 len f
    ok (cont (iter1, w1))

/-- [moulin_majority_full::fips::forward_layer]: loop 0:
    Source: 'moulin/majority-full/src/fips.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.fips.forward_layer_loop
  (iter : core.ops.range.Range Std.Usize) (w : Slice field.Fq)
  (len : Std.Usize) :
  Result (Slice field.Fq)
  := do
  loop
    (fun (iter1, w1) => fips.forward_layer_loop.body len iter1 w1)
    (iter, w)

/-- [moulin_majority_full::fips::forward_layer]:
    Source: 'moulin/majority-full/src/fips.rs' -/
def _root_.moulin_majority_full.fips.forward_layer
  (w : Slice field.Fq) (len : Std.Usize) : Result (Slice field.Fq) := do
  let i := Slice.len w
  let i1 ← 2#usize * len
  let i2 ← i / i1
  fips.forward_layer_loop { start := 0#usize, «end» := i2 } w len

/-- [moulin_majority_full::fips::ntt]: loop body 0:
    Source: 'moulin/majority-full/src/fips.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.fips.ntt_loop.body
  (w : Slice field.Fq) (len : Std.Usize) :
  Result (ControlFlow ((Slice field.Fq) × Std.Usize) (Slice field.Fq))
  := do
  if len > 0#usize
  then
    let w1 ← fips.forward_layer w len
    let len1 ← len / 2#usize
    ok (cont (w1, len1))
  else ok (done w)

/-- [moulin_majority_full::fips::ntt]: loop 0:
    Source: 'moulin/majority-full/src/fips.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.fips.ntt_loop
  (w : Slice field.Fq) (len : Std.Usize) : Result (Slice field.Fq) := do
  loop
    (fun (w1, len1) => fips.ntt_loop.body w1 len1)
    (w, len)

/-- [moulin_majority_full::fips::ntt]:
    Source: 'moulin/majority-full/src/fips.rs' -/
def _root_.moulin_majority_full.fips.ntt (w : Slice field.Fq) : Result (Slice field.Fq) := do
  let len ← fips.N / 2#usize
  fips.ntt_loop w len

/-- [moulin_majority_full::fips::{moulin_majority_full::fips::Matrix}::apply]:
    Source: 'moulin/majority-full/src/fips.rs' -/
def _root_.moulin_majority_full.fips.Matrix.apply
  (self : fips.Matrix) (v : Slice field.Fq) :
  Result (secret.Secret (alloc.vec.Vec field.Fq))
  := do
  let v1 ← alloc.slice.Slice.to_vec field.Fq.Insts.CoreCloneClone v
  let v2 ←
    secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      field.Fq.Insts.ZeroizeDefaultIsZeroes) v1
  let (v3, deref_mut_back) ←
    secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      field.Fq.Insts.ZeroizeDefaultIsZeroes) v2
  let (s, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v3)
  let s1 ← fips.ntt s
  let i ← fips.LEN_K
  let v4 ← alloc.vec.from_elem field.Fq.Insts.CoreCloneClone field.Fq.ZERO i
  let product ←
    secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      field.Fq.Insts.ZeroizeDefaultIsZeroes) v4
  let v5 := deref_mut_back1 s1
  let v6 := deref_mut_back v5
  let v7 ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      field.Fq.Insts.ZeroizeDefaultIsZeroes) v6
  let s2 := alloc.vec.Vec.deref v7
  let (v8, deref_mut_back2) ←
    secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      field.Fq.Insts.ZeroizeDefaultIsZeroes) product
  let (s3, deref_mut_back3) ← lift (alloc.vec.Vec.deref_mut v8)
  let s4 ← fips.Matrix.rows self s2 s3
  let v9 := deref_mut_back3 s4
  let product1 := deref_mut_back2 v9
  let (v10, deref_mut_back4) ←
    secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      field.Fq.Insts.ZeroizeDefaultIsZeroes) product1
  let (s5, deref_mut_back5) ← lift (alloc.vec.Vec.deref_mut v10)
  let s6 ← fips.inverse_ntt s5
  let v11 := deref_mut_back5 s6
  ok (deref_mut_back4 v11)

/-- [moulin_majority_full::fips::{moulin_majority_full::fips::Matrix}::times]:
    Source: 'moulin/majority-full/src/fips.rs' -/
def _root_.moulin_majority_full.fips.Matrix.times
  (self : fips.Matrix) (v : Slice field.Fq) :
  Result (secret.Secret (alloc.vec.Vec field.Fq))
  := do
  fips.Matrix.apply self v

/-- [moulin_majority_full::fips::below]: loop body 0:
    Source: 'moulin/majority-full/src/fips.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.fips.below_loop.body
  (places : Slice Std.Usize) («end» : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (count : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done count)
  | some i =>
    let i1 ← Slice.index_usize places i
    if i1 < «end»
    then let count1 ← count + 1#usize
         ok (cont (iter1, count1))
    else ok (cont (iter1, count))

/-- [moulin_majority_full::fips::below]: loop 0:
    Source: 'moulin/majority-full/src/fips.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.fips.below_loop
  (iter : core.ops.range.Range Std.Usize) (places : Slice Std.Usize)
  («end» : Std.Usize) (count : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, count1) => fips.below_loop.body places «end» iter1 count1)
    (iter, count)

/-- [moulin_majority_full::fips::below]:
    Source: 'moulin/majority-full/src/fips.rs' -/
def _root_.moulin_majority_full.fips.below
  (places : Slice Std.Usize) («end» : Std.Usize) : Result Std.Usize := do
  let i := Slice.len places
  fips.below_loop { start := 0#usize, «end» := i } places «end» 0#usize

/-- [moulin_majority_full::fips::write_counts]: loop body 0:
    Source: 'moulin/majority-full/src/fips.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.fips.write_counts_loop.body
  (places : Slice Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← i + 1#usize
    let i2 ← fips.N * i1
    let i3 ← fips.below places i2
    let i4 ← lift (UScalar.cast .U8 i3)
    let out1 ← alloc.vec.Vec.push out i4
    ok (cont (iter1, out1))

/-- [moulin_majority_full::fips::write_counts]: loop 0:
    Source: 'moulin/majority-full/src/fips.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.fips.write_counts_loop
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8)
  (places : Slice Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => fips.write_counts_loop.body places iter1 out1)
    (iter, out)

/-- [moulin_majority_full::fips::write_counts]:
    Source: 'moulin/majority-full/src/fips.rs' -/
@[reducible]
def _root_.moulin_majority_full.fips.write_counts
  (out : alloc.vec.Vec Std.U8) (places : Slice Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  fips.write_counts_loop { start := 0#usize, «end» := fips.K } out places

/-- [moulin_majority_full::fips::OMEGA]
    Source: 'moulin/majority-full/src/fips.rs' -/
@[global_simps, irreducible] def _root_.moulin_majority_full.fips.OMEGA : Std.Usize := 55#usize

/-- [moulin_majority_full::fips::write_places]: loop body 0:
    Source: 'moulin/majority-full/src/fips.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.fips.write_places_loop.body
  (places : Slice Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 := Slice.len places
    if i < i1
    then
      let i2 ← Slice.index_usize places i
      let i3 ← i2 % fips.N
      let i4 ← lift (UScalar.cast .U8 i3)
      let out1 ← alloc.vec.Vec.push out i4
      ok (cont (iter1, out1))
    else let out1 ← alloc.vec.Vec.push out 0#u8
         ok (cont (iter1, out1))

/-- [moulin_majority_full::fips::write_places]: loop 0:
    Source: 'moulin/majority-full/src/fips.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.fips.write_places_loop
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8)
  (places : Slice Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => fips.write_places_loop.body places iter1 out1)
    (iter, out)

/-- [moulin_majority_full::fips::write_places]:
    Source: 'moulin/majority-full/src/fips.rs' -/
@[reducible]
def _root_.moulin_majority_full.fips.write_places
  (out : alloc.vec.Vec Std.U8) (places : Slice Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  fips.write_places_loop { start := 0#usize, «end» := fips.OMEGA } out places

/-- [moulin_majority_full::fips::GAMMA1]
    Source: 'moulin/majority-full/src/fips.rs' -/
@[global_simps, irreducible]
def _root_.moulin_majority_full.fips.GAMMA1 : Result Std.I64 := 1#i64 <<< 19#i32

/-- [moulin_majority_full::fips::packed]: loop body 0:
    Source: 'moulin/majority-full/src/fips.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.fips.packed_loop.body
  (z : Slice Std.I64) (iter : core.ops.range.Range Std.Usize)
  (packed1 : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done packed1)
  | some k =>
    let i ← Slice.index_usize z k
    let i1 ← fips.GAMMA1
    let i2 ← i1 - i
    let i3 ← lift (IScalar.hcast .U64 i2)
    let packed2 ← alloc.vec.Vec.push packed1 i3
    ok (cont (iter1, packed2))

/-- [moulin_majority_full::fips::packed]: loop 0:
    Source: 'moulin/majority-full/src/fips.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.fips.packed_loop
  (iter : core.ops.range.Range Std.Usize) (z : Slice Std.I64)
  (packed1 : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, packed2) => fips.packed_loop.body z iter1 packed2)
    (iter, packed1)

/-- [moulin_majority_full::fips::packed]:
    Source: 'moulin/majority-full/src/fips.rs' -/
def _root_.moulin_majority_full.fips.packed (z : Slice Std.I64) : Result (alloc.vec.Vec Std.U64) := do
  let i := Slice.len z
  let packed1 := alloc.vec.Vec.with_capacity Std.U64 i
  let i1 := Slice.len z
  fips.packed_loop { start := 0#usize, «end» := i1 } z packed1

/-- [moulin_majority_full::fips::split]:
    Source: 'moulin/majority-full/src/fips.rs' -/
def _root_.moulin_majority_full.fips.split (r : field.Fq) (m : Std.I64) : Result (Std.I64 × Std.I64) := do
  let i ← field.Fq.value r
  let r1 ← lift (UScalar.hcast .I64 i)
  let i1 ← r1 % m
  let i2 ← m / 2#i64
  let low ← if i1 > i2
            then do
                 let i3 ← r1 % m
                 i3 - m
            else r1 % m
  let i3 ← r1 - low
  let i4 ← i3 / m
  ok (i4, low)

/-- [moulin_majority_full::fips::GAMMA2]
    Source: 'moulin/majority-full/src/fips.rs' -/
@[global_simps, irreducible]
def _root_.moulin_majority_full.fips.GAMMA2 : Result Std.I64 := do
  let i ← lift (UScalar.hcast .I64 field.Q)
  let i1 ← i - 1#i64
  i1 / 32#i64

/-- [moulin_majority_full::fips::use_hint]:
    Source: 'moulin/majority-full/src/fips.rs' -/
def _root_.moulin_majority_full.fips.use_hint (hint : Bool) (r : field.Fq) : Result Std.I64 := do
  let i ← fips.GAMMA2
  let i1 ← 2#i64 * i
  let (high, low) ← fips.split r i1
  let step ← if low > 0#i64
             then ok 1#i64
             else ok (-1)#i64
  let i2 ← lift (IScalar.cast_fromBool .I64 hint)
  let i3 ← step * i2
  let i4 ← high + i3
  core.num.I64.rem_euclid i4 16#i64

/-- [moulin_majority_full::fips::differing]: loop body 0:
    Source: 'moulin/majority-full/src/fips.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.fips.differing_loop.body
  (w : Slice field.Fq) (w1 : Slice Std.I64)
  (iter : core.ops.range.Range Std.Usize) (places : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done places)
  | some k =>
    let f ← Slice.index_usize w k
    let i ← fips.use_hint false f
    let i1 ← Slice.index_usize w1 k
    if i != i1
    then let places1 ← alloc.vec.Vec.push places k
         ok (cont (iter1, places1))
    else ok (cont (iter1, places))

/-- [moulin_majority_full::fips::differing]: loop 0:
    Source: 'moulin/majority-full/src/fips.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.fips.differing_loop
  (iter : core.ops.range.Range Std.Usize) (w : Slice field.Fq)
  (w1 : Slice Std.I64) (places : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, places1) => fips.differing_loop.body w w1 iter1 places1)
    (iter, places)

/-- [moulin_majority_full::fips::differing]:
    Source: 'moulin/majority-full/src/fips.rs' -/
def _root_.moulin_majority_full.fips.differing
  (w : Slice field.Fq) (w1 : Slice Std.I64) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  let i := Slice.len w
  fips.differing_loop { start := 0#usize, «end» := i } w w1 (alloc.vec.Vec.new
    Std.Usize)

/-- [moulin_majority_full::fips::within]: loop body 0:
    Source: 'moulin/majority-full/src/fips.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.fips.within_loop.body
  (z : Slice Std.I64) (bound : Std.I64) (iter : core.ops.range.Range Std.Usize)
  (within : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done within)
  | some k =>
    if within
    then
      let i ← -. bound
      let i1 ← Slice.index_usize z k
      if i < i1
      then let i2 ← Slice.index_usize z k
           ok (cont (iter1, i2 < bound))
      else ok (cont (iter1, false))
    else ok (cont (iter1, false))

/-- [moulin_majority_full::fips::within]: loop 0:
    Source: 'moulin/majority-full/src/fips.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.fips.within_loop
  (iter : core.ops.range.Range Std.Usize) (z : Slice Std.I64) (bound : Std.I64)
  (within : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, within1) => fips.within_loop.body z bound iter1 within1)
    (iter, within)

/-- [moulin_majority_full::fips::within]:
    Source: 'moulin/majority-full/src/fips.rs' -/
def _root_.moulin_majority_full.fips.within (z : Slice Std.I64) (bound : Std.I64) : Result Bool := do
  let i := Slice.len z
  fips.within_loop { start := 0#usize, «end» := i } z bound true

/-- [moulin_majority_full::fips::hinted]: loop body 0:
    Source: 'moulin/majority-full/src/fips.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.fips.hinted_loop.body
  (w : Slice field.Fq) (hints : Slice Bool)
  (iter : core.ops.range.Range Std.Usize) (w1 : alloc.vec.Vec Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.I64)) (alloc.vec.Vec Std.I64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done w1)
  | some k =>
    let b ← Slice.index_usize hints k
    let f ← Slice.index_usize w k
    let i ← fips.use_hint b f
    let w11 ← alloc.vec.Vec.push w1 i
    ok (cont (iter1, w11))

/-- [moulin_majority_full::fips::hinted]: loop 0:
    Source: 'moulin/majority-full/src/fips.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.fips.hinted_loop
  (iter : core.ops.range.Range Std.Usize) (w : Slice field.Fq)
  (hints : Slice Bool) (w1 : alloc.vec.Vec Std.I64) :
  Result (alloc.vec.Vec Std.I64)
  := do
  loop
    (fun (iter1, w11) => fips.hinted_loop.body w hints iter1 w11)
    (iter, w1)

/-- [moulin_majority_full::fips::hinted]:
    Source: 'moulin/majority-full/src/fips.rs' -/
def _root_.moulin_majority_full.fips.hinted
  (w : Slice field.Fq) (hints : Slice Bool) :
  Result (alloc.vec.Vec Std.I64)
  := do
  let i := Slice.len w
  let w1 := alloc.vec.Vec.with_capacity Std.I64 i
  let i1 := Slice.len w
  fips.hinted_loop { start := 0#usize, «end» := i1 } w hints w1

/-- [moulin_majority_full::fips::zero]: loop body 0:
    Source: 'moulin/majority-full/src/fips.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.fips.zero_loop.body
  (places : Slice Std.U8) (iter : core.ops.range.Range Std.Usize) (zero : Bool)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done zero)
  | some k =>
    if zero
    then let i ← Slice.index_usize places k
         ok (cont (iter1, i = 0#u8))
    else ok (cont (iter1, false))

/-- [moulin_majority_full::fips::zero]: loop 0:
    Source: 'moulin/majority-full/src/fips.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.fips.zero_loop
  (iter : core.ops.range.Range Std.Usize) (places : Slice Std.U8) (zero : Bool)
  :
  Result Bool
  := do
  loop
    (fun (iter1, zero1) => fips.zero_loop.body places iter1 zero1)
    (iter, zero)

/-- [moulin_majority_full::fips::zero]:
    Source: 'moulin/majority-full/src/fips.rs' -/
@[reducible]
def _root_.moulin_majority_full.fips.zero
  (places : Slice Std.U8) («from» : Std.Usize) («end» : Std.Usize) :
  Result Bool
  := do
  fips.zero_loop { start := «from», «end» } places true

/-- [moulin_majority_full::fips::mark]: loop body 0:
    Source: 'moulin/majority-full/src/fips.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.fips.mark_loop.body
  (start : Std.Usize) (places : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize) (hints : Slice Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Bool)) (Slice
    Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done hints)
  | some k =>
    let i ← Slice.index_usize places k
    let i1 ← lift (UScalar.cast .Usize i)
    let i2 ← start + i1
    let s ← Slice.update hints i2 true
    ok (cont (iter1, s))

/-- [moulin_majority_full::fips::mark]: loop 0:
    Source: 'moulin/majority-full/src/fips.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.fips.mark_loop
  (iter : core.ops.range.Range Std.Usize) (hints : Slice Bool)
  (start : Std.Usize) (places : Slice Std.U8) :
  Result (Slice Bool)
  := do
  loop
    (fun (iter1, hints1) => fips.mark_loop.body start places iter1 hints1)
    (iter, hints)

/-- [moulin_majority_full::fips::mark]:
    Source: 'moulin/majority-full/src/fips.rs' -/
@[reducible]
def _root_.moulin_majority_full.fips.mark
  (hints : Slice Bool) (start : Std.Usize) (places : Slice Std.U8)
  («from» : Std.Usize) («end» : Std.Usize) :
  Result (Slice Bool)
  := do
  fips.mark_loop { start := «from», «end» } hints start places

/-- [moulin_majority_full::fips::rising]: loop body 0:
    Source: 'moulin/majority-full/src/fips.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.fips.rising_loop.body
  (places : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (rises : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done rises)
  | some k =>
    if rises
    then
      let i ← k - 1#usize
      let i1 ← Slice.index_usize places i
      let i2 ← Slice.index_usize places k
      ok (cont (iter1, i1 < i2))
    else ok (cont (iter1, false))

/-- [moulin_majority_full::fips::rising]: loop 0:
    Source: 'moulin/majority-full/src/fips.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.fips.rising_loop
  (iter : core.ops.range.Range Std.Usize) (places : Slice Std.U8)
  (rises : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, rises1) => fips.rising_loop.body places iter1 rises1)
    (iter, rises)

/-- [moulin_majority_full::fips::rising]:
    Source: 'moulin/majority-full/src/fips.rs' -/
def _root_.moulin_majority_full.fips.rising
  (places : Slice Std.U8) («from» : Std.Usize) («end» : Std.Usize) :
  Result Bool
  := do
  let i ← «from» + 1#usize
  fips.rising_loop { start := i, «end» } places true

/-- [moulin_majority_full::fips::hints]: loop body 0:
    Source: 'moulin/majority-full/src/fips.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.fips.hints_loop.body
  (h : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (hints : alloc.vec.Vec Bool) («from» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec Bool)
    × Std.Usize) (Option ((alloc.vec.Vec Bool) × Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (some (hints, «from»)))
  | some i =>
    let i1 ← fips.OMEGA + i
    let i2 ← Slice.index_usize h i1
    let «end» ← lift (UScalar.cast .Usize i2)
    if «end» < «from»
    then ok (done none)
    else
      if «end» > fips.OMEGA
      then ok (done none)
      else
        let b ← fips.rising h «from» «end»
        if b
        then
          let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut hints)
          let i3 ← fips.N * i
          let s1 ← fips.mark s i3 h «from» «end»
          let hints1 := deref_mut_back s1
          ok (cont (iter1, hints1, «end»))
        else ok (done none)

/-- [moulin_majority_full::fips::hints]: loop 0:
    Source: 'moulin/majority-full/src/fips.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.fips.hints_loop
  (iter : core.ops.range.Range Std.Usize) (h : Slice Std.U8)
  (hints : alloc.vec.Vec Bool) («from» : Std.Usize) :
  Result (Option ((alloc.vec.Vec Bool) × Std.Usize))
  := do
  loop
    (fun (iter1, hints1, from1) => fips.hints_loop.body h iter1 hints1 from1)
    (iter, hints, «from»)

/-- [moulin_majority_full::fips::hints]:
    Source: 'moulin/majority-full/src/fips.rs' -/
def _root_.moulin_majority_full.fips.hints
  (h : Slice Std.U8) : Result (Option ((alloc.vec.Vec Bool) × Std.Usize)) := do
  let i ← fips.LEN_K
  let hints ← alloc.vec.from_elem core.clone.CloneBool false i
  fips.hints_loop { start := 0#usize, «end» := fips.K } h hints 0#usize

/-- [moulin_majority_full::fips::centred]: loop body 0:
    Source: 'moulin/majority-full/src/fips.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.fips.centred_loop.body
  (packed1 : Slice Std.U64) (iter : core.ops.range.Range Std.Usize)
  (z : alloc.vec.Vec Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.I64)) (alloc.vec.Vec Std.I64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done z)
  | some k =>
    let i ← Slice.index_usize packed1 k
    let i1 ← lift (UScalar.hcast .I64 i)
    let i2 ← fips.GAMMA1
    let i3 ← i2 - i1
    let z1 ← alloc.vec.Vec.push z i3
    ok (cont (iter1, z1))

/-- [moulin_majority_full::fips::centred]: loop 0:
    Source: 'moulin/majority-full/src/fips.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.fips.centred_loop
  (iter : core.ops.range.Range Std.Usize) (packed1 : Slice Std.U64)
  (z : alloc.vec.Vec Std.I64) :
  Result (alloc.vec.Vec Std.I64)
  := do
  loop
    (fun (iter1, z1) => fips.centred_loop.body packed1 iter1 z1)
    (iter, z)

/-- [moulin_majority_full::fips::centred]:
    Source: 'moulin/majority-full/src/fips.rs' -/
def _root_.moulin_majority_full.fips.centred
  (packed1 : Slice Std.U64) : Result (alloc.vec.Vec Std.I64) := do
  let i := Slice.len packed1
  let z := alloc.vec.Vec.with_capacity Std.I64 i
  let i1 := Slice.len packed1
  fips.centred_loop { start := 0#usize, «end» := i1 } packed1 z

/-- [moulin_majority_full::fips::take_from]: loop body 0:
    Source: 'moulin/majority-full/src/fips.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.fips.take_from_loop.body
  (a : Slice field.Fq) (iter : core.ops.range.Range Std.Usize)
  (b : Slice field.Fq) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice field.Fq))
    (Slice field.Fq))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done b)
  | some k =>
    let f ← Slice.index_usize a k
    let f1 ← Slice.index_usize b k
    let f2 ← field.Fq.Insts.CoreOpsArithSubFqFq.sub f f1
    let s ← Slice.update b k f2
    ok (cont (iter1, s))

/-- [moulin_majority_full::fips::take_from]: loop 0:
    Source: 'moulin/majority-full/src/fips.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.fips.take_from_loop
  (iter : core.ops.range.Range Std.Usize) (a : Slice field.Fq)
  (b : Slice field.Fq) :
  Result (Slice field.Fq)
  := do
  loop
    (fun (iter1, b1) => fips.take_from_loop.body a iter1 b1)
    (iter, b)

/-- [moulin_majority_full::fips::take_from]:
    Source: 'moulin/majority-full/src/fips.rs' -/
def _root_.moulin_majority_full.fips.take_from
  (a : Slice field.Fq) (b : Slice field.Fq) : Result (Slice field.Fq) := do
  let i := Slice.len b
  fips.take_from_loop { start := 0#usize, «end» := i } a b

/-- [moulin_majority_full::fips::raised]: loop body 0:
    Source: 'moulin/majority-full/src/fips.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.fips.raised_loop.body
  (t1 : Slice Std.U64) (iter : core.ops.range.Range Std.Usize)
  (raised : alloc.vec.Vec field.Fq) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    field.Fq)) (alloc.vec.Vec field.Fq))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done raised)
  | some k =>
    let i ← Slice.index_usize t1 k
    let i1 ← i <<< 13#i32
    let f ← field.Fq.reduce i1
    let raised1 ← alloc.vec.Vec.push raised f
    ok (cont (iter1, raised1))

/-- [moulin_majority_full::fips::raised]: loop 0:
    Source: 'moulin/majority-full/src/fips.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.fips.raised_loop
  (iter : core.ops.range.Range Std.Usize) (t1 : Slice Std.U64)
  (raised : alloc.vec.Vec field.Fq) :
  Result (alloc.vec.Vec field.Fq)
  := do
  loop
    (fun (iter1, raised1) => fips.raised_loop.body t1 iter1 raised1)
    (iter, raised)

/-- [moulin_majority_full::fips::raised]:
    Source: 'moulin/majority-full/src/fips.rs' -/
def _root_.moulin_majority_full.fips.raised (t1 : Slice Std.U64) : Result (alloc.vec.Vec field.Fq) := do
  let i := Slice.len t1
  let raised := alloc.vec.Vec.with_capacity field.Fq i
  let i1 := Slice.len t1
  fips.raised_loop { start := 0#usize, «end» := i1 } t1 raised

/-- [moulin_majority_full::fips::residues]: loop body 0:
    Source: 'moulin/majority-full/src/fips.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.fips.residues_loop.body
  (z : Slice Std.I64) (iter : core.ops.range.Range Std.Usize)
  (residues : alloc.vec.Vec field.Fq) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    field.Fq)) (alloc.vec.Vec field.Fq))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done residues)
  | some k =>
    let i ← Slice.index_usize z k
    let f ← field.Fq.from_i64 i
    let residues1 ← alloc.vec.Vec.push residues f
    ok (cont (iter1, residues1))

/-- [moulin_majority_full::fips::residues]: loop 0:
    Source: 'moulin/majority-full/src/fips.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.fips.residues_loop
  (iter : core.ops.range.Range Std.Usize) (z : Slice Std.I64)
  (residues : alloc.vec.Vec field.Fq) :
  Result (alloc.vec.Vec field.Fq)
  := do
  loop
    (fun (iter1, residues1) => fips.residues_loop.body z iter1 residues1)
    (iter, residues)

/-- [moulin_majority_full::fips::residues]:
    Source: 'moulin/majority-full/src/fips.rs' -/
def _root_.moulin_majority_full.fips.residues (z : Slice Std.I64) : Result (alloc.vec.Vec field.Fq) := do
  let i := Slice.len z
  let residues := alloc.vec.Vec.with_capacity field.Fq i
  let i1 := Slice.len z
  fips.residues_loop { start := 0#usize, «end» := i1 } z residues

/-- [moulin_majority_full::fips::{moulin_majority_full::fips::Challenge}::by_entries]: loop body 0:
    Source: 'moulin/majority-full/src/fips.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.fips.Challenge.by_entries_loop.body
  (iter : core.ops.range.Range Std.Usize) (self : fips.Challenge)
  (v : Slice field.Fq) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × fips.Challenge ×
    (Slice field.Fq)) (Slice field.Fq))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some k =>
    let f ← Slice.index_usize v k
    let i ← k % fips.N
    let f1 ← Array.index_usize self i
    let f2 ← field.Fq.Insts.CoreOpsArithMulFqFq.mul f f1
    let s ← Slice.update v k f2
    ok (cont (iter1, self, s))

/-- [moulin_majority_full::fips::{moulin_majority_full::fips::Challenge}::by_entries]: loop 0:
    Source: 'moulin/majority-full/src/fips.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.fips.Challenge.by_entries_loop
  (iter : core.ops.range.Range Std.Usize) (self : fips.Challenge)
  (v : Slice field.Fq) :
  Result (Slice field.Fq)
  := do
  loop
    (fun (iter1, self1, v1) => fips.Challenge.by_entries_loop.body iter1 self1
      v1)
    (iter, self, v)

/-- [moulin_majority_full::fips::{moulin_majority_full::fips::Challenge}::by_entries]:
    Source: 'moulin/majority-full/src/fips.rs' -/
def _root_.moulin_majority_full.fips.Challenge.by_entries
  (self : fips.Challenge) (v : Slice field.Fq) : Result (Slice field.Fq) := do
  let i := Slice.len v
  fips.Challenge.by_entries_loop { start := 0#usize, «end» := i } self v

/-- [moulin_majority_full::fips::{moulin_majority_full::fips::Challenge}::times]:
    Source: 'moulin/majority-full/src/fips.rs' -/
def _root_.moulin_majority_full.fips.Challenge.times
  (self : fips.Challenge) (v : Slice field.Fq) :
  Result (alloc.vec.Vec field.Fq)
  := do
  let v1 ← alloc.slice.Slice.to_vec field.Fq.Insts.CoreCloneClone v
  let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut v1)
  let s1 ← fips.ntt s
  let v2 := deref_mut_back s1
  let (s2, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v2)
  let s3 ← fips.Challenge.by_entries self s2
  let v3 := deref_mut_back1 s3
  let (s4, deref_mut_back2) ← lift (alloc.vec.Vec.deref_mut v3)
  let s5 ← fips.inverse_ntt s4
  ok (deref_mut_back2 s5)

/-- [moulin_majority_full::fips::place]: loop body 0:
    Source: 'moulin/majority-full/src/fips.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.fips.place_loop.body
  (i : Std.Usize) (xof : hash.Stream) (j : Std.Usize) :
  Result (ControlFlow (hash.Stream × Std.Usize) (Std.Usize × hash.Stream))
  := do
  if j > i
  then
    let (a, xof1) ← hash.Stream.bytes 1#usize xof
    let i1 ← Array.index_usize a 0#usize
    let j1 ← lift (UScalar.cast .Usize i1)
    ok (cont (xof1, j1))
  else ok (done (j, xof))

/-- [moulin_majority_full::fips::place]: loop 0:
    Source: 'moulin/majority-full/src/fips.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.fips.place_loop
  (xof : hash.Stream) (i : Std.Usize) (j : Std.Usize) :
  Result (Std.Usize × hash.Stream)
  := do
  loop
    (fun (xof1, j1) => fips.place_loop.body i xof1 j1)
    (xof, j)

/-- [moulin_majority_full::fips::place]:
    Source: 'moulin/majority-full/src/fips.rs' -/
def _root_.moulin_majority_full.fips.place
  (xof : hash.Stream) (i : Std.Usize) : Result (Std.Usize × hash.Stream) := do
  let (a, xof1) ← hash.Stream.bytes 1#usize xof
  let i1 ← Array.index_usize a 0#usize
  let j ← lift (UScalar.cast .Usize i1)
  fips.place_loop xof1 i j

/-- [moulin_majority_full::fips::TAU]
    Source: 'moulin/majority-full/src/fips.rs' -/
@[global_simps, irreducible] def _root_.moulin_majority_full.fips.TAU : Std.Usize := 49#usize

/-- [moulin_majority_full::fips::ball]: loop body 0:
    Source: 'moulin/majority-full/src/fips.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.fips.ball_loop.body
  (signs : Std.U64) (iter : core.ops.range.Range Std.Usize) (xof : hash.Stream)
  (c : Array Std.I64 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × hash.Stream × (Array
    Std.I64 256#usize)) (Array Std.I64 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done c)
  | some i =>
    let (j, xof1) ← fips.place xof i
    let i1 ← Array.index_usize c j
    let c1 ← Array.update c i i1
    let i2 ← i + fips.TAU
    let i3 ← i2 - fips.N
    let i4 ← signs >>> i3
    let i5 ← lift (i4 &&& 1#u64)
    let i6 ← if i5 = 1#u64
             then ok (-1)#i64
             else ok 1#i64
    let a ← Array.update c1 j i6
    ok (cont (iter1, xof1, a))

/-- [moulin_majority_full::fips::ball]: loop 0:
    Source: 'moulin/majority-full/src/fips.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.fips.ball_loop
  (iter : core.ops.range.Range Std.Usize) (xof : hash.Stream) (signs : Std.U64)
  (c : Array Std.I64 256#usize) :
  Result (Array Std.I64 256#usize)
  := do
  loop
    (fun (iter1, xof1, c1) => fips.ball_loop.body signs iter1 xof1 c1)
    (iter, xof, c)

/-- [moulin_majority_full::fips::ball]:
    Source: 'moulin/majority-full/src/fips.rs' -/
def _root_.moulin_majority_full.fips.ball
  (ctilde : Array Std.U8 48#usize) : Result (Array Std.I64 256#usize) := do
  let s ← lift (Array.to_slice ctilde)
  let s1 ← lift (Array.to_slice (Array.make 1#usize [ s ]))
  let xof ← hash.shake 136#usize s1
  let (a, xof1) ← hash.Stream.bytes 8#usize xof
  let signs ← lift (core.num.U64.from_le_bytes a)
  let c := Array.repeat 256#usize 0#i64
  let i ← fips.N - fips.TAU
  fips.ball_loop { start := i, «end» := fips.N } xof1 signs c

/-- [moulin_majority_full::fips::{moulin_majority_full::fips::Challenge}::of]: loop body 0:
    Source: 'moulin/majority-full/src/fips.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.fips.Challenge.of_loop.body
  (c : Array Std.I64 256#usize) (iter : core.ops.range.Range Std.Usize)
  (values : Array field.Fq 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array field.Fq
    256#usize)) (Array field.Fq 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done values)
  | some i =>
    let i1 ← Array.index_usize c i
    let f ← field.Fq.from_i64 i1
    let a ← Array.update values i f
    ok (cont (iter1, a))

/-- [moulin_majority_full::fips::{moulin_majority_full::fips::Challenge}::of]: loop 0:
    Source: 'moulin/majority-full/src/fips.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.fips.Challenge.of_loop
  (iter : core.ops.range.Range Std.Usize) (c : Array Std.I64 256#usize)
  (values : Array field.Fq 256#usize) :
  Result (Array field.Fq 256#usize)
  := do
  loop
    (fun (iter1, values1) => fips.Challenge.of_loop.body c iter1 values1)
    (iter, values)

/-- [moulin_majority_full::fips::{moulin_majority_full::fips::Challenge}::of]:
    Source: 'moulin/majority-full/src/fips.rs' -/
def _root_.moulin_majority_full.fips.Challenge.of
  (c : Array Std.I64 256#usize) : Result fips.Challenge := do
  let values := Array.repeat 256#usize field.Fq.ZERO
  let values1 ←
    fips.Challenge.of_loop { start := 0#usize, «end» := fips.N } c values
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut values1)
  let s1 ← fips.ntt s
  let values2 := to_slice_mut_back s1
  ok values2

/-- [moulin_majority_full::fips::{moulin_majority_full::fips::Challenge}::sample]:
    Source: 'moulin/majority-full/src/fips.rs' -/
def _root_.moulin_majority_full.fips.Challenge.sample
  (ctilde : Array Std.U8 48#usize) : Result fips.Challenge := do
  let a ← fips.ball ctilde
  fips.Challenge.of a

/-- [moulin_majority_full::fips::{moulin_majority_full::fips::PublicKey}::near]:
    Source: 'moulin/majority-full/src/fips.rs' -/
def _root_.moulin_majority_full.fips.PublicKey.near
  (self : fips.PublicKey) (c : Array Std.U8 48#usize) (z : Slice Std.I64) :
  Result (alloc.vec.Vec field.Fq)
  := do
  let v ← fips.residues z
  let s := alloc.vec.Vec.deref v
  let az ← fips.Matrix.apply self.matrix s
  let i ← fips.LEN_K
  let v1 ← wire.Vector.integers i 10#u32
  let s1 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)) self.bytes
      { start := 32#usize }
  let v2 ← wire.Vector.read_words v1 s1
  let s2 := alloc.vec.Vec.deref v2
  let t1 ← fips.raised s2
  let c1 ← fips.Challenge.sample c
  let s3 := alloc.vec.Vec.deref t1
  let near ← fips.Challenge.times c1 s3
  let v3 ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      field.Fq.Insts.ZeroizeDefaultIsZeroes) az
  let s4 := alloc.vec.Vec.deref v3
  let (s5, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut near)
  let s6 ← fips.take_from s4 s5
  ok (deref_mut_back s6)

/-- [moulin_majority_full::fips::hash]:
    Source: 'moulin/majority-full/src/fips.rs' -/
def _root_.moulin_majority_full.fips.hash (parts : Slice (Slice Std.U8)) : Result hash.Stream := do
  hash.shake 136#usize parts

/-- [moulin_majority_full::fips::ctilde]: loop body 0:
    Source: 'moulin/majority-full/src/fips.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.fips.ctilde_loop.body
  (w1 : Slice Std.I64) (iter : core.ops.range.Range Std.Usize)
  (values : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done values)
  | some k =>
    let i ← Slice.index_usize w1 k
    let i1 ← lift (IScalar.hcast .U64 i)
    let values1 ← alloc.vec.Vec.push values i1
    ok (cont (iter1, values1))

/-- [moulin_majority_full::fips::ctilde]: loop 0:
    Source: 'moulin/majority-full/src/fips.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.fips.ctilde_loop
  (iter : core.ops.range.Range Std.Usize) (w1 : Slice Std.I64)
  (values : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, values1) => fips.ctilde_loop.body w1 iter1 values1)
    (iter, values)

/-- [moulin_majority_full::fips::ctilde]:
    Source: 'moulin/majority-full/src/fips.rs' -/
def _root_.moulin_majority_full.fips.ctilde
  (mu : Array Std.U8 64#usize) (w1 : Slice Std.I64) :
  Result (Array Std.U8 48#usize)
  := do
  let i := Slice.len w1
  let values := alloc.vec.Vec.with_capacity Std.U64 i
  let i1 := Slice.len w1
  let values1 ← fips.ctilde_loop { start := 0#usize, «end» := i1 } w1 values
  let i2 ← fips.LEN_K
  let v ← wire.Vector.integers i2 4#u32
  let s := alloc.vec.Vec.deref values1
  let encoded ← wire.Vector.write_words v (alloc.vec.Vec.new Std.U8) s
  let s1 ← lift (Array.to_slice mu)
  let s2 := alloc.vec.Vec.deref encoded
  let s3 ← lift (Array.to_slice (Array.make 2#usize [ s1, s2 ]))
  let s4 ← fips.hash s3
  let (a, _) ← hash.Stream.bytes 48#usize s4
  ok a

/-- [moulin_majority_full::fips::BETA]
    Source: 'moulin/majority-full/src/fips.rs' -/
@[global_simps, irreducible] def _root_.moulin_majority_full.fips.BETA : Std.I64 := 196#i64

/-- [moulin_majority_full::fips::{moulin_majority_full::fips::PublicKey}::verified]:
    Source: 'moulin/majority-full/src/fips.rs' -/
def _root_.moulin_majority_full.fips.PublicKey.verified
  (self : fips.PublicKey) (mu : Array Std.U8 64#usize)
  (signature : Slice Std.U8) :
  Result Bool
  := do
  let c := Array.repeat 48#usize 0#u8
  let i ← fips.LEN_L
  let i1 ← i * 20#usize
  let i2 ← i1 / 8#usize
  let i3 ← 48#usize + i2
  let h ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) signature
      { start := i3 }
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut c)
  let s1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U8) signature { «end» := 48#usize }
  let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
  let i4 ← fips.LEN_L
  let v ← wire.Vector.integers i4 20#u32
  let i5 ← fips.LEN_L
  let i6 ← i5 * 20#usize
  let i7 ← i6 / 8#usize
  let i8 ← 48#usize + i7
  let s3 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      Std.U8) signature { start := 48#usize, «end» := i8 }
  let v1 ← wire.Vector.read_words v s3
  let s4 := alloc.vec.Vec.deref v1
  let z ← fips.centred s4
  let o ← fips.hints h
  match o with
  | none => ok false
  | some p =>
    let (hints, count) := p
    let c1 := to_slice_mut_back s2
    let s5 := alloc.vec.Vec.deref z
    let v2 ← fips.PublicKey.near self c1 s5
    let s6 := alloc.vec.Vec.deref v2
    let s7 := alloc.vec.Vec.deref hints
    let w1 ← fips.hinted s6 s7
    let b ← fips.zero h count fips.OMEGA
    if b
    then
      let s8 := alloc.vec.Vec.deref z
      let i9 ← fips.GAMMA1
      let i10 ← i9 - fips.BETA
      let b1 ← fips.within s8 i10
      if b1
      then
        let s9 := alloc.vec.Vec.deref w1
        let a ← fips.ctilde mu s9
        core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a c1
      else ok false
    else ok false

/-- [moulin_majority_full::fips::{moulin_majority_full::fips::PublicKey}::signature]:
    Source: 'moulin/majority-full/src/fips.rs' -/
def _root_.moulin_majority_full.fips.PublicKey.signature
  (self : fips.PublicKey) (mu : Array Std.U8 64#usize)
  (c : Array Std.U8 48#usize) (z : Slice Std.I64) (w1 : Slice Std.I64) :
  Result (Option (alloc.vec.Vec Std.U8))
  := do
  let v ← fips.PublicKey.near self c z
  let s := alloc.vec.Vec.deref v
  let places ← fips.differing s w1
  let i := alloc.vec.Vec.len places
  if i > fips.OMEGA
  then ok none
  else
    let i1 ← fips.GAMMA1
    let b ← fips.within z i1
    if b
    then
      let s1 ← lift (Array.to_slice c)
      let signature ← alloc.slice.Slice.to_vec core.clone.CloneU8 s1
      let i2 ← fips.LEN_L
      let v1 ← wire.Vector.integers i2 20#u32
      let v2 ← fips.packed z
      let s2 := alloc.vec.Vec.deref v2
      let signature1 ← wire.Vector.write_words v1 signature s2
      let s3 := alloc.vec.Vec.deref places
      let signature2 ← fips.write_places signature1 s3
      let s4 := alloc.vec.Vec.deref places
      let signature3 ← fips.write_counts signature2 s4
      let s5 := alloc.vec.Vec.deref signature3
      let b1 ← fips.PublicKey.verified self mu s5
      if b1
      then ok (some signature3)
      else ok none
    else ok none

/-- [moulin_majority_full::fips::high_parts]: loop body 0:
    Source: 'moulin/majority-full/src/fips.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.fips.high_parts_loop.body
  (t : Slice field.Fq) (iter : core.ops.range.Range Std.Usize)
  (high : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done high)
  | some k =>
    let f ← Slice.index_usize t k
    let i ← 1#i64 <<< 13#i32
    let (i1, _) ← fips.split f i
    let i2 ← lift (IScalar.hcast .U64 i1)
    let high1 ← alloc.vec.Vec.push high i2
    ok (cont (iter1, high1))

/-- [moulin_majority_full::fips::high_parts]: loop 0:
    Source: 'moulin/majority-full/src/fips.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.fips.high_parts_loop
  (iter : core.ops.range.Range Std.Usize) (t : Slice field.Fq)
  (high : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, high1) => fips.high_parts_loop.body t iter1 high1)
    (iter, high)

/-- [moulin_majority_full::fips::high_parts]:
    Source: 'moulin/majority-full/src/fips.rs' -/
def _root_.moulin_majority_full.fips.high_parts (t : Slice field.Fq) : Result (alloc.vec.Vec Std.U64) := do
  let i := Slice.len t
  let high := alloc.vec.Vec.with_capacity Std.U64 i
  let i1 := Slice.len t
  fips.high_parts_loop { start := 0#usize, «end» := i1 } t high

/-- [moulin_majority_full::fips::{moulin_majority_full::fips::PublicKey}::new]:
    Source: 'moulin/majority-full/src/fips.rs' -/
def _root_.moulin_majority_full.fips.PublicKey.new
  (matrix : fips.Matrix) (t : alloc.vec.Vec field.Fq) :
  Result fips.PublicKey
  := do
  let s ← lift (Array.to_slice matrix.rho)
  let written ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
  let bytes := Array.repeat 1952#usize 0#u8
  let i ← fips.LEN_K
  let v ← wire.Vector.integers i 10#u32
  let s1 := alloc.vec.Vec.deref t
  let v1 ← fips.high_parts s1
  let s2 := alloc.vec.Vec.deref v1
  let written1 ← wire.Vector.write_words v written s2
  let (s3, to_slice_mut_back) ← lift (Array.to_slice_mut bytes)
  let s4 := alloc.vec.Vec.deref written1
  let s5 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s3 s4
  let bytes1 := to_slice_mut_back s5
  ok { matrix, t, bytes := bytes1 }

/-- [moulin_majority_full::fips::{moulin_majority_full::fips::Matrix}::element]: loop body 0:
    Source: 'moulin/majority-full/src/fips.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.fips.Matrix.element_loop.body
  (iter : core.ops.range.Range Std.Usize) (entries : alloc.vec.Vec field.Fq)
  (stream : hash.Stream) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    field.Fq) × hash.Stream) (alloc.vec.Vec field.Fq))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done entries)
  | some _ =>
    let (f, stream1) ←
      hash.Stream.value field.Fq.Insts.Moulin_majority_fullFieldScalar stream
    let entries1 ← alloc.vec.Vec.push entries f
    ok (cont (iter1, entries1, stream1))

/-- [moulin_majority_full::fips::{moulin_majority_full::fips::Matrix}::element]: loop 0:
    Source: 'moulin/majority-full/src/fips.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.fips.Matrix.element_loop
  (iter : core.ops.range.Range Std.Usize) (entries : alloc.vec.Vec field.Fq)
  (stream : hash.Stream) :
  Result (alloc.vec.Vec field.Fq)
  := do
  loop
    (fun (iter1, entries1, stream1) => fips.Matrix.element_loop.body iter1
      entries1 stream1)
    (iter, entries, stream)

/-- [moulin_majority_full::fips::{moulin_majority_full::fips::Matrix}::element]:
    Source: 'moulin/majority-full/src/fips.rs' -/
def _root_.moulin_majority_full.fips.Matrix.element
  (rho : Array Std.U8 32#usize) (e : Std.Usize)
  (entries : alloc.vec.Vec field.Fq) :
  Result (alloc.vec.Vec field.Fq)
  := do
  let s ← lift (Array.to_slice rho)
  let i ← e % fips.L
  let i1 ← lift (UScalar.cast .U8 i)
  let i2 ← e / fips.L
  let i3 ← lift (UScalar.cast .U8 i2)
  let s1 ← lift (Array.to_slice (Array.make 2#usize [ i1, i3 ]))
  let s2 ← lift (Array.to_slice (Array.make 2#usize [ s, s1 ]))
  let stream ← hash.shake 168#usize s2
  fips.Matrix.element_loop { start := 0#usize, «end» := fips.N } entries stream

/-- [moulin_majority_full::fips::{moulin_majority_full::fips::Matrix}::expand]: loop body 0:
    Source: 'moulin/majority-full/src/fips.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.fips.Matrix.expand_loop.body
  (rho : Array Std.U8 32#usize) (iter : core.ops.range.Range Std.Usize)
  (entries : alloc.vec.Vec field.Fq) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    field.Fq)) (alloc.vec.Vec field.Fq))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done entries)
  | some e =>
    let entries1 ← fips.Matrix.element rho e entries
    ok (cont (iter1, entries1))

/-- [moulin_majority_full::fips::{moulin_majority_full::fips::Matrix}::expand]: loop 0:
    Source: 'moulin/majority-full/src/fips.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.fips.Matrix.expand_loop
  (iter : core.ops.range.Range Std.Usize) (rho : Array Std.U8 32#usize)
  (entries : alloc.vec.Vec field.Fq) :
  Result (alloc.vec.Vec field.Fq)
  := do
  loop
    (fun (iter1, entries1) => fips.Matrix.expand_loop.body rho iter1 entries1)
    (iter, entries)

/-- [moulin_majority_full::fips::{moulin_majority_full::fips::Matrix}::expand]:
    Source: 'moulin/majority-full/src/fips.rs' -/
def _root_.moulin_majority_full.fips.Matrix.expand (rho : Array Std.U8 32#usize) : Result fips.Matrix := do
  let i ← fips.K * fips.L
  let i1 ← i * fips.N
  let entries := alloc.vec.Vec.with_capacity field.Fq i1
  let i2 ← fips.K * fips.L
  let entries1 ←
    fips.Matrix.expand_loop { start := 0#usize, «end» := i2 } rho entries
  ok { rho, entries := entries1 }

/-- [moulin_majority_full::fips::{moulin_majority_full::fips::PublicKey}::t]:
    Source: 'moulin/majority-full/src/fips.rs' -/
def _root_.moulin_majority_full.fips.PublicKey.impl.t
  (self : fips.PublicKey) : Result (Slice field.Fq) := do
  ok (alloc.vec.Vec.deref self.t)

/-- [moulin_majority_full::fips::{moulin_majority_full::fips::Matrix}::rho]:
    Source: 'moulin/majority-full/src/fips.rs' -/
def _root_.moulin_majority_full.fips.Matrix.impl.rho
  (self : fips.Matrix) : Result (Array Std.U8 32#usize) := do
  ok self.rho

/-- [moulin_majority_full::fips::{moulin_majority_full::fips::PublicKey}::tr]:
    Source: 'moulin/majority-full/src/fips.rs' -/
def _root_.moulin_majority_full.fips.PublicKey.tr
  (self : fips.PublicKey) : Result (Array Std.U8 64#usize) := do
  let s ← lift (Array.to_slice self.bytes)
  let s1 ← lift (Array.to_slice (Array.make 1#usize [ s ]))
  let s2 ← fips.hash s1
  let (a, _) ← hash.Stream.bytes 64#usize s2
  ok a

/-- [moulin_majority_full::fips::{moulin_majority_full::fips::PublicKey}::mu]:
    Source: 'moulin/majority-full/src/fips.rs' -/
def _root_.moulin_majority_full.fips.PublicKey.mu
  (self : fips.PublicKey) (message : Slice Std.U8) :
  Result (Array Std.U8 64#usize)
  := do
  let a ← fips.PublicKey.tr self
  let s ← lift (Array.to_slice a)
  let s1 ← lift (Array.to_slice (Array.make 2#usize [ s, message ]))
  let s2 ← fips.hash s1
  let (a1, _) ← hash.Stream.bytes 64#usize s2
  ok a1

/-- [moulin_majority_full::fips::PK_BYTES]
    Source: 'moulin/majority-full/src/fips.rs' -/
@[global_simps, irreducible] def _root_.moulin_majority_full.fips.PK_BYTES : Std.Usize := 1952#usize

/-- [moulin_majority_full::fips::SIGNATURE_BYTES]
    Source: 'moulin/majority-full/src/fips.rs' -/
@[global_simps, irreducible] def _root_.moulin_majority_full.fips.SIGNATURE_BYTES : Std.Usize := 3309#usize

/-- [moulin_majority_full::fips::{impl core::clone::Clone for moulin_majority_full::fips::Matrix}::clone]:
    Source: 'moulin/majority-full/src/fips.rs' -/
def _root_.moulin_majority_full.fips.Matrix.Insts.CoreCloneClone.clone
  (self : fips.Matrix) : Result fips.Matrix := do
  let a ← core.array.CloneArray.clone core.clone.CloneU8 self.rho
  let v ← alloc.vec.CloneVec.clone field.Fq.Insts.CoreCloneClone self.entries
  ok { rho := a, entries := v }

/-- Trait implementation: [moulin_majority_full::fips::{impl core::clone::Clone for moulin_majority_full::fips::Matrix}]
    Source: 'moulin/majority-full/src/fips.rs' -/
@[reducible]
def _root_.moulin_majority_full.fips.Matrix.Insts.CoreCloneClone : core.clone.Clone fips.Matrix := {
  clone := fips.Matrix.Insts.CoreCloneClone.clone
}

/-- [moulin_majority_full::fips::{impl core::clone::Clone for moulin_majority_full::fips::PublicKey}::clone]:
    Source: 'moulin/majority-full/src/fips.rs' -/
def _root_.moulin_majority_full.fips.PublicKey.Insts.CoreCloneClone.clone
  (self : fips.PublicKey) : Result fips.PublicKey := do
  let m ← fips.Matrix.Insts.CoreCloneClone.clone self.matrix
  let v ← alloc.vec.CloneVec.clone field.Fq.Insts.CoreCloneClone self.t
  let a ← core.array.CloneArray.clone core.clone.CloneU8 self.bytes
  ok { matrix := m, t := v, bytes := a }

/-- Trait implementation: [moulin_majority_full::fips::{impl core::clone::Clone for moulin_majority_full::fips::PublicKey}]
    Source: 'moulin/majority-full/src/fips.rs' -/
@[reducible]
def _root_.moulin_majority_full.fips.PublicKey.Insts.CoreCloneClone : core.clone.Clone fips.PublicKey := {
  clone := fips.PublicKey.Insts.CoreCloneClone.clone
}

/-- [moulin_majority_full::fips::{moulin_majority_full::fips::PublicKey}::bytes]:
    Source: 'moulin/majority-full/src/fips.rs' -/
def _root_.moulin_majority_full.fips.PublicKey.impl.bytes
  (self : fips.PublicKey) : Result (Array Std.U8 1952#usize) := do
  ok self.bytes

/-- [moulin_majority_full::fips::{moulin_majority_full::fips::PublicKey}::verifies]:
    Source: 'moulin/majority-full/src/fips.rs' -/
def _root_.moulin_majority_full.fips.PublicKey.verifies
  (self : fips.PublicKey) (message : Slice Std.U8) (signature : Slice Std.U8) :
  Result Bool
  := do
  let i := Slice.len signature
  if i = fips.SIGNATURE_BYTES
  then
    let a ← fips.PublicKey.mu self message
    fips.PublicKey.verified self a signature
  else ok false

end moulin_majority_full
