-- Written by code/translate.sh from the crate mldsa. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Mldsa.Types
import Rust.Mldsa.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace mldsa

/-- [mldsa::ring::sign_mask]:
    Source: 'common/mldsa/src/ring.rs' -/
def _root_.mldsa.ring.sign_mask (x : Std.U32) : Result Std.U32 := do
  let i ← x >>> 31#i32
  ok (core.num.U32.wrapping_sub 0#u32 i)

/-- [mldsa::ring::Q]
    Source: 'common/mldsa/src/ring.rs' -/
@[global_simps, irreducible] def _root_.mldsa.ring.Q : Std.U32 := 8380417#u32

/-- [mldsa::ring::sub]:
    Source: 'common/mldsa/src/ring.rs' -/
def _root_.mldsa.ring.sub (a : Std.U32) (b : Std.U32) : Result Std.U32 := do
  let d ← lift (core.num.U32.wrapping_sub a b)
  let i ← ring.sign_mask d
  let i1 ← lift (ring.Q &&& i)
  ok (core.num.U32.wrapping_add d i1)

/-- [mldsa::ring::ZETAS]
    Source: 'common/mldsa/src/ring.rs' -/
@[global_simps, irreducible]
def _root_.mldsa.ring.ZETAS : Array Std.U32 256#usize :=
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

/-- [mldsa::ring::reduce_once]:
    Source: 'common/mldsa/src/ring.rs' -/
def _root_.mldsa.ring.reduce_once (x : Std.U32) : Result Std.U32 := do
  let d ← lift (core.num.U32.wrapping_sub x ring.Q)
  let i ← ring.sign_mask d
  let i1 ← lift (ring.Q &&& i)
  ok (core.num.U32.wrapping_add d i1)

/-- [mldsa::ring::reduce]:
    Source: 'common/mldsa/src/ring.rs' -/
def _root_.mldsa.ring.reduce (x : Std.U64) : Result Std.U32 := do
  let i ← x >>> 22#i32
  let i1 ← lift (core.num.U64.wrapping_mul i 8396807#u64)
  let t ← i1 >>> 24#i32
  let i2 ← lift (UScalar.cast .U64 ring.Q)
  let i3 ← lift (core.num.U64.wrapping_mul t i2)
  let i4 ← lift (core.num.U64.wrapping_sub x i3)
  let i5 ← lift (UScalar.cast .U32 i4)
  ring.reduce_once i5

/-- [mldsa::ring::reduce_signed]:
    Source: 'common/mldsa/src/ring.rs' -/
def _root_.mldsa.ring.reduce_signed (x : Std.I64) : Result Std.U32 := do
  let i ← lift (UScalar.hcast .I64 ring.Q)
  let i1 ← i <<< 28#i32
  let i2 ← lift (core.num.I64.wrapping_add x i1)
  let i3 ← lift (IScalar.hcast .U64 i2)
  ring.reduce i3

/-- [mldsa::ring::from_signed]:
    Source: 'common/mldsa/src/ring.rs' -/
def _root_.mldsa.ring.from_signed (x : Std.I32) : Result Std.U32 := do
  let y ← lift (IScalar.hcast .U32 x)
  let i ← ring.sign_mask y
  let i1 ← lift (ring.Q &&& i)
  ok (core.num.U32.wrapping_add y i1)

/-- [mldsa::ring::centre]:
    Source: 'common/mldsa/src/ring.rs' -/
def _root_.mldsa.ring.centre (x : Std.U32) : Result Std.I32 := do
  let i ← lift (core.num.U32.wrapping_sub 4190208#u32 x)
  let above ← ring.sign_mask i
  let i1 ← lift (UScalar.hcast .I32 x)
  let i2 ← lift (ring.Q &&& above)
  let i3 ← lift (UScalar.hcast .I32 i2)
  ok (core.num.I32.wrapping_sub i1 i3)

/-- [mldsa::ring::add]:
    Source: 'common/mldsa/src/ring.rs' -/
def _root_.mldsa.ring.add (a : Std.U32) (b : Std.U32) : Result Std.U32 := do
  let i ← lift (core.num.U32.wrapping_add a b)
  ring.reduce_once i

/-- [mldsa::ring::mul]:
    Source: 'common/mldsa/src/ring.rs' -/
def _root_.mldsa.ring.mul (a : Std.U32) (b : Std.U32) : Result Std.U32 := do
  let i ← lift (UScalar.cast .U64 a)
  let i1 ← lift (UScalar.cast .U64 b)
  let i2 ← lift (core.num.U64.wrapping_mul i i1)
  ring.reduce i2

/-- [mldsa::ring::larger]:
    Source: 'common/mldsa/src/ring.rs' -/
def _root_.mldsa.ring.larger (a : Std.U32) (b : Std.U32) : Result Std.U32 := do
  let d ← lift (core.num.U32.wrapping_sub b a)
  let i ← ring.sign_mask d
  let i1 ← lift (d &&& i)
  ok (core.num.U32.wrapping_sub b i1)

/-- [mldsa::ring::size]:
    Source: 'common/mldsa/src/ring.rs' -/
def _root_.mldsa.ring.size (x : Std.I32) : Result Std.U32 := do
  let y ← lift (IScalar.hcast .U32 x)
  let m ← ring.sign_mask y
  let i ← lift (y ^^^ m)
  ok (core.num.U32.wrapping_sub i m)

/-- [mldsa::ring::add_assign]: loop body 0:
    Source: 'common/mldsa/src/ring.rs' -/
@[rust_loop_body]
def _root_.mldsa.ring.add_assign_loop.body
  (b : Array Std.U32 256#usize) (iter : core.ops.range.Range Std.Usize)
  (a : Array Std.U32 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    256#usize)) (Array Std.U32 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done a)
  | some j =>
    let i ← Array.index_usize a j
    let i1 ← Array.index_usize b j
    let i2 ← ring.add i i1
    let a1 ← Array.update a j i2
    ok (cont (iter1, a1))

/-- [mldsa::ring::add_assign]: loop 0:
    Source: 'common/mldsa/src/ring.rs' -/
@[rust_loop]
def _root_.mldsa.ring.add_assign_loop
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U32 256#usize)
  (b : Array Std.U32 256#usize) :
  Result (Array Std.U32 256#usize)
  := do
  loop
    (fun (iter1, a1) => ring.add_assign_loop.body b iter1 a1)
    (iter, a)

/-- [mldsa::ring::add_assign]:
    Source: 'common/mldsa/src/ring.rs' -/
@[reducible]
def _root_.mldsa.ring.add_assign
  (a : Array Std.U32 256#usize) (b : Array Std.U32 256#usize) :
  Result (Array Std.U32 256#usize)
  := do
  ring.add_assign_loop { start := 0#usize, «end» := 256#usize } a b

/-- [mldsa::ring::sub_assign]: loop body 0:
    Source: 'common/mldsa/src/ring.rs' -/
@[rust_loop_body]
def _root_.mldsa.ring.sub_assign_loop.body
  (b : Array Std.U32 256#usize) (iter : core.ops.range.Range Std.Usize)
  (a : Array Std.U32 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    256#usize)) (Array Std.U32 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done a)
  | some j =>
    let i ← Array.index_usize a j
    let i1 ← Array.index_usize b j
    let i2 ← ring.sub i i1
    let a1 ← Array.update a j i2
    ok (cont (iter1, a1))

/-- [mldsa::ring::sub_assign]: loop 0:
    Source: 'common/mldsa/src/ring.rs' -/
@[rust_loop]
def _root_.mldsa.ring.sub_assign_loop
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U32 256#usize)
  (b : Array Std.U32 256#usize) :
  Result (Array Std.U32 256#usize)
  := do
  loop
    (fun (iter1, a1) => ring.sub_assign_loop.body b iter1 a1)
    (iter, a)

/-- [mldsa::ring::sub_assign]:
    Source: 'common/mldsa/src/ring.rs' -/
@[reducible]
def _root_.mldsa.ring.sub_assign
  (a : Array Std.U32 256#usize) (b : Array Std.U32 256#usize) :
  Result (Array Std.U32 256#usize)
  := do
  ring.sub_assign_loop { start := 0#usize, «end» := 256#usize } a b

/-- [mldsa::ring::scale]: loop body 0:
    Source: 'common/mldsa/src/ring.rs' -/
@[rust_loop_body]
def _root_.mldsa.ring.scale_loop.body
  (s : Std.U32) (iter : core.ops.range.Range Std.Usize)
  (a : Array Std.U32 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    256#usize)) (Array Std.U32 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done a)
  | some j =>
    let i ← Array.index_usize a j
    let i1 ← ring.mul s i
    let a1 ← Array.update a j i1
    ok (cont (iter1, a1))

/-- [mldsa::ring::scale]: loop 0:
    Source: 'common/mldsa/src/ring.rs' -/
@[rust_loop]
def _root_.mldsa.ring.scale_loop
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U32 256#usize)
  (s : Std.U32) :
  Result (Array Std.U32 256#usize)
  := do
  loop
    (fun (iter1, a1) => ring.scale_loop.body s iter1 a1)
    (iter, a)

/-- [mldsa::ring::scale]:
    Source: 'common/mldsa/src/ring.rs' -/
@[reducible]
def _root_.mldsa.ring.scale
  (a : Array Std.U32 256#usize) (s : Std.U32) :
  Result (Array Std.U32 256#usize)
  := do
  ring.scale_loop { start := 0#usize, «end» := 256#usize } a s

/-- [mldsa::ring::product]: loop body 0:
    Source: 'common/mldsa/src/ring.rs' -/
@[rust_loop_body]
def _root_.mldsa.ring.product_loop.body
  (a : Array Std.U32 256#usize) (b : Array Std.U32 256#usize)
  (iter : core.ops.range.Range Std.Usize) (c : Array Std.U32 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    256#usize)) (Array Std.U32 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done c)
  | some j =>
    let i ← Array.index_usize a j
    let i1 ← Array.index_usize b j
    let i2 ← ring.mul i i1
    let a1 ← Array.update c j i2
    ok (cont (iter1, a1))

/-- [mldsa::ring::product]: loop 0:
    Source: 'common/mldsa/src/ring.rs' -/
@[rust_loop]
def _root_.mldsa.ring.product_loop
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U32 256#usize)
  (b : Array Std.U32 256#usize) (c : Array Std.U32 256#usize) :
  Result (Array Std.U32 256#usize)
  := do
  loop
    (fun (iter1, c1) => ring.product_loop.body a b iter1 c1)
    (iter, c)

/-- [mldsa::ring::product]:
    Source: 'common/mldsa/src/ring.rs' -/
def _root_.mldsa.ring.product
  (a : Array Std.U32 256#usize) (b : Array Std.U32 256#usize) :
  Result (Array Std.U32 256#usize)
  := do
  let c := Array.repeat 256#usize 0#u32
  ring.product_loop { start := 0#usize, «end» := 256#usize } a b c

/-- [mldsa::ring::add_product]: loop body 0:
    Source: 'common/mldsa/src/ring.rs' -/
@[rust_loop_body]
def _root_.mldsa.ring.add_product_loop.body
  (a : Array Std.U32 256#usize) (b : Array Std.U32 256#usize)
  (iter : core.ops.range.Range Std.Usize) (sum : Array Std.U32 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    256#usize)) (Array Std.U32 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some j =>
    let i ← Array.index_usize sum j
    let i1 ← Array.index_usize a j
    let i2 ← Array.index_usize b j
    let i3 ← ring.mul i1 i2
    let i4 ← ring.add i i3
    let a1 ← Array.update sum j i4
    ok (cont (iter1, a1))

/-- [mldsa::ring::add_product]: loop 0:
    Source: 'common/mldsa/src/ring.rs' -/
@[rust_loop]
def _root_.mldsa.ring.add_product_loop
  (iter : core.ops.range.Range Std.Usize) (sum : Array Std.U32 256#usize)
  (a : Array Std.U32 256#usize) (b : Array Std.U32 256#usize) :
  Result (Array Std.U32 256#usize)
  := do
  loop
    (fun (iter1, sum1) => ring.add_product_loop.body a b iter1 sum1)
    (iter, sum)

/-- [mldsa::ring::add_product]:
    Source: 'common/mldsa/src/ring.rs' -/
@[reducible]
def _root_.mldsa.ring.add_product
  (sum : Array Std.U32 256#usize) (a : Array Std.U32 256#usize)
  (b : Array Std.U32 256#usize) :
  Result (Array Std.U32 256#usize)
  := do
  ring.add_product_loop { start := 0#usize, «end» := 256#usize } sum a b

/-- [mldsa::ring::sub_product]: loop body 0:
    Source: 'common/mldsa/src/ring.rs' -/
@[rust_loop_body]
def _root_.mldsa.ring.sub_product_loop.body
  (a : Array Std.U32 256#usize) (b : Array Std.U32 256#usize)
  (iter : core.ops.range.Range Std.Usize) (sum : Array Std.U32 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    256#usize)) (Array Std.U32 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some j =>
    let i ← Array.index_usize sum j
    let i1 ← Array.index_usize a j
    let i2 ← Array.index_usize b j
    let i3 ← ring.mul i1 i2
    let i4 ← ring.sub i i3
    let a1 ← Array.update sum j i4
    ok (cont (iter1, a1))

/-- [mldsa::ring::sub_product]: loop 0:
    Source: 'common/mldsa/src/ring.rs' -/
@[rust_loop]
def _root_.mldsa.ring.sub_product_loop
  (iter : core.ops.range.Range Std.Usize) (sum : Array Std.U32 256#usize)
  (a : Array Std.U32 256#usize) (b : Array Std.U32 256#usize) :
  Result (Array Std.U32 256#usize)
  := do
  loop
    (fun (iter1, sum1) => ring.sub_product_loop.body a b iter1 sum1)
    (iter, sum)

/-- [mldsa::ring::sub_product]:
    Source: 'common/mldsa/src/ring.rs' -/
@[reducible]
def _root_.mldsa.ring.sub_product
  (sum : Array Std.U32 256#usize) (a : Array Std.U32 256#usize)
  (b : Array Std.U32 256#usize) :
  Result (Array Std.U32 256#usize)
  := do
  ring.sub_product_loop { start := 0#usize, «end» := 256#usize } sum a b

/-- [mldsa::ring::centred]: loop body 0:
    Source: 'common/mldsa/src/ring.rs' -/
@[rust_loop_body]
def _root_.mldsa.ring.centred_loop.body
  (a : Array Std.U32 256#usize) (iter : core.ops.range.Range Std.Usize)
  (c : Array Std.I32 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I32
    256#usize)) (Array Std.I32 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done c)
  | some j =>
    let i ← Array.index_usize a j
    let i1 ← ring.centre i
    let a1 ← Array.update c j i1
    ok (cont (iter1, a1))

/-- [mldsa::ring::centred]: loop 0:
    Source: 'common/mldsa/src/ring.rs' -/
@[rust_loop]
def _root_.mldsa.ring.centred_loop
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U32 256#usize)
  (c : Array Std.I32 256#usize) :
  Result (Array Std.I32 256#usize)
  := do
  loop
    (fun (iter1, c1) => ring.centred_loop.body a iter1 c1)
    (iter, c)

/-- [mldsa::ring::centred]:
    Source: 'common/mldsa/src/ring.rs' -/
def _root_.mldsa.ring.centred
  (a : Array Std.U32 256#usize) : Result (Array Std.I32 256#usize) := do
  let c := Array.repeat 256#usize 0#i32
  ring.centred_loop { start := 0#usize, «end» := 256#usize } a c

/-- [mldsa::ring::lifted]: loop body 0:
    Source: 'common/mldsa/src/ring.rs' -/
@[rust_loop_body]
def _root_.mldsa.ring.lifted_loop.body
  (a : Array Std.I32 256#usize) (iter : core.ops.range.Range Std.Usize)
  (c : Array Std.U32 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    256#usize)) (Array Std.U32 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done c)
  | some j =>
    let i ← Array.index_usize a j
    let i1 ← ring.from_signed i
    let a1 ← Array.update c j i1
    ok (cont (iter1, a1))

/-- [mldsa::ring::lifted]: loop 0:
    Source: 'common/mldsa/src/ring.rs' -/
@[rust_loop]
def _root_.mldsa.ring.lifted_loop
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.I32 256#usize)
  (c : Array Std.U32 256#usize) :
  Result (Array Std.U32 256#usize)
  := do
  loop
    (fun (iter1, c1) => ring.lifted_loop.body a iter1 c1)
    (iter, c)

/-- [mldsa::ring::lifted]:
    Source: 'common/mldsa/src/ring.rs' -/
def _root_.mldsa.ring.lifted
  (a : Array Std.I32 256#usize) : Result (Array Std.U32 256#usize) := do
  let c := Array.repeat 256#usize 0#u32
  ring.lifted_loop { start := 0#usize, «end» := 256#usize } a c

/-- [mldsa::ring::norm]: loop body 0:
    Source: 'common/mldsa/src/ring.rs' -/
@[rust_loop_body]
def _root_.mldsa.ring.norm_loop.body
  (a : Array Std.U32 256#usize) (iter : core.ops.range.Range Std.Usize)
  (m : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done m)
  | some j =>
    let i ← Array.index_usize a j
    let i1 ← ring.centre i
    let i2 ← ring.size i1
    let m1 ← ring.larger m i2
    ok (cont (iter1, m1))

/-- [mldsa::ring::norm]: loop 0:
    Source: 'common/mldsa/src/ring.rs' -/
@[rust_loop]
def _root_.mldsa.ring.norm_loop
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U32 256#usize)
  (m : Std.U32) :
  Result Std.U32
  := do
  loop
    (fun (iter1, m1) => ring.norm_loop.body a iter1 m1)
    (iter, m)

/-- [mldsa::ring::norm]:
    Source: 'common/mldsa/src/ring.rs' -/
@[reducible]
def _root_.mldsa.ring.norm (a : Array Std.U32 256#usize) : Result Std.U32 := do
  ring.norm_loop { start := 0#usize, «end» := 256#usize } a 0#u32

/-- [mldsa::ring::signed_norm]: loop body 0:
    Source: 'common/mldsa/src/ring.rs' -/
@[rust_loop_body]
def _root_.mldsa.ring.signed_norm_loop.body
  (a : Array Std.I32 256#usize) (iter : core.ops.range.Range Std.Usize)
  (m : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done m)
  | some j =>
    let i ← Array.index_usize a j
    let i1 ← ring.size i
    let m1 ← ring.larger m i1
    ok (cont (iter1, m1))

/-- [mldsa::ring::signed_norm]: loop 0:
    Source: 'common/mldsa/src/ring.rs' -/
@[rust_loop]
def _root_.mldsa.ring.signed_norm_loop
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.I32 256#usize)
  (m : Std.U32) :
  Result Std.U32
  := do
  loop
    (fun (iter1, m1) => ring.signed_norm_loop.body a iter1 m1)
    (iter, m)

/-- [mldsa::ring::signed_norm]:
    Source: 'common/mldsa/src/ring.rs' -/
@[reducible]
def _root_.mldsa.ring.signed_norm (a : Array Std.I32 256#usize) : Result Std.U32 := do
  ring.signed_norm_loop { start := 0#usize, «end» := 256#usize } a 0#u32

/-- [mldsa::ring::vector_norm]: loop body 0:
    Source: 'common/mldsa/src/ring.rs' -/
@[rust_loop_body]
def _root_.mldsa.ring.vector_norm_loop.body
  (v : Slice (Array Std.U32 256#usize)) (iter : core.ops.range.Range Std.Usize)
  (m : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done m)
  | some i =>
    let a ← Slice.index_usize v i
    let i1 ← ring.norm a
    let m1 ← ring.larger m i1
    ok (cont (iter1, m1))

/-- [mldsa::ring::vector_norm]: loop 0:
    Source: 'common/mldsa/src/ring.rs' -/
@[rust_loop]
def _root_.mldsa.ring.vector_norm_loop
  (iter : core.ops.range.Range Std.Usize) (v : Slice (Array Std.U32 256#usize))
  (m : Std.U32) :
  Result Std.U32
  := do
  loop
    (fun (iter1, m1) => ring.vector_norm_loop.body v iter1 m1)
    (iter, m)

/-- [mldsa::ring::vector_norm]:
    Source: 'common/mldsa/src/ring.rs' -/
@[reducible]
def _root_.mldsa.ring.vector_norm
  (v : Slice (Array Std.U32 256#usize)) (n : Std.Usize) : Result Std.U32 := do
  ring.vector_norm_loop { start := 0#usize, «end» := n } v 0#u32

/-- [mldsa::ring::forward_layer]: loop body 1:
    Source: 'common/mldsa/src/ring.rs' -/
@[rust_loop_body]
def _root_.mldsa.ring.forward_layer_loop0_loop0.body
  (a : Array Std.U32 256#usize) (len : Std.Usize) (b : Std.Usize) (z : Std.U32)
  (iter : core.ops.range.Range Std.Usize) (out : Array Std.U32 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    256#usize)) (Array Std.U32 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let i ← 2#usize * len
    let i1 ← i * b
    let i2 ← i1 + j
    let i3 ← i2 + len
    let i4 ← Array.index_usize a i3
    let t ← ring.mul z i4
    let i5 ← Array.index_usize a i2
    let i6 ← ring.add i5 t
    let out1 ← Array.update out i2 i6
    let i7 ← Array.index_usize a i2
    let i8 ← ring.sub i7 t
    let i9 ← i2 + len
    let a1 ← Array.update out1 i9 i8
    ok (cont (iter1, a1))

/-- [mldsa::ring::forward_layer]: loop 1:
    Source: 'common/mldsa/src/ring.rs' -/
@[rust_loop]
def _root_.mldsa.ring.forward_layer_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U32 256#usize)
  (len : Std.Usize) (out : Array Std.U32 256#usize) (b : Std.Usize)
  (z : Std.U32) :
  Result (Array Std.U32 256#usize)
  := do
  loop
    (fun (iter1, out1) => ring.forward_layer_loop0_loop0.body a len b z iter1
      out1)
    (iter, out)

/-- [mldsa::ring::forward_layer]: loop body 0:
    Source: 'common/mldsa/src/ring.rs' -/
@[rust_loop_body]
def _root_.mldsa.ring.forward_layer_loop0.body
  (a : Array Std.U32 256#usize) (len : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : Array Std.U32 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    256#usize)) (Array Std.U32 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some b =>
    let i ← 128#usize / len
    let i1 ← i + b
    let z ← Array.index_usize ring.ZETAS i1
    let out1 ←
      ring.forward_layer_loop0_loop0 { start := 0#usize, «end» := len } a len
        out b z
    ok (cont (iter1, out1))

/-- [mldsa::ring::forward_layer]: loop 0:
    Source: 'common/mldsa/src/ring.rs' -/
@[rust_loop]
def _root_.mldsa.ring.forward_layer_loop0
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U32 256#usize)
  (len : Std.Usize) (out : Array Std.U32 256#usize) :
  Result (Array Std.U32 256#usize)
  := do
  loop
    (fun (iter1, out1) => ring.forward_layer_loop0.body a len iter1 out1)
    (iter, out)

/-- [mldsa::ring::forward_layer]:
    Source: 'common/mldsa/src/ring.rs' -/
def _root_.mldsa.ring.forward_layer
  (a : Array Std.U32 256#usize) (len : Std.Usize)
  (out : Array Std.U32 256#usize) :
  Result (Array Std.U32 256#usize)
  := do
  let i ← 128#usize / len
  ring.forward_layer_loop0 { start := 0#usize, «end» := i } a len out

/-- [mldsa::ring::inverse_layer]: loop body 1:
    Source: 'common/mldsa/src/ring.rs' -/
@[rust_loop_body]
def _root_.mldsa.ring.inverse_layer_loop0_loop0.body
  (a : Array Std.U32 256#usize) (len : Std.Usize) (b : Std.Usize) (z : Std.U32)
  (iter : core.ops.range.Range Std.Usize) (out : Array Std.U32 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    256#usize)) (Array Std.U32 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let i ← 2#usize * len
    let i1 ← i * b
    let i2 ← i1 + j
    let i3 ← Array.index_usize a i2
    let i4 ← i2 + len
    let i5 ← Array.index_usize a i4
    let i6 ← ring.add i3 i5
    let out1 ← Array.update out i2 i6
    let i7 ← Array.index_usize a i2
    let i8 ← i2 + len
    let i9 ← Array.index_usize a i8
    let i10 ← ring.sub i7 i9
    let i11 ← ring.mul z i10
    let i12 ← i2 + len
    let a1 ← Array.update out1 i12 i11
    ok (cont (iter1, a1))

/-- [mldsa::ring::inverse_layer]: loop 1:
    Source: 'common/mldsa/src/ring.rs' -/
@[rust_loop]
def _root_.mldsa.ring.inverse_layer_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U32 256#usize)
  (len : Std.Usize) (out : Array Std.U32 256#usize) (b : Std.Usize)
  (z : Std.U32) :
  Result (Array Std.U32 256#usize)
  := do
  loop
    (fun (iter1, out1) => ring.inverse_layer_loop0_loop0.body a len b z iter1
      out1)
    (iter, out)

/-- [mldsa::ring::inverse_layer]: loop body 0:
    Source: 'common/mldsa/src/ring.rs' -/
@[rust_loop_body]
def _root_.mldsa.ring.inverse_layer_loop0.body
  (a : Array Std.U32 256#usize) (len : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : Array Std.U32 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    256#usize)) (Array Std.U32 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some b =>
    let i ← 256#usize / len
    let i1 ← i - 1#usize
    let i2 ← i1 - b
    let i3 ← Array.index_usize ring.ZETAS i2
    let z ← ring.Q - i3
    let out1 ←
      ring.inverse_layer_loop0_loop0 { start := 0#usize, «end» := len } a len
        out b z
    ok (cont (iter1, out1))

/-- [mldsa::ring::inverse_layer]: loop 0:
    Source: 'common/mldsa/src/ring.rs' -/
@[rust_loop]
def _root_.mldsa.ring.inverse_layer_loop0
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U32 256#usize)
  (len : Std.Usize) (out : Array Std.U32 256#usize) :
  Result (Array Std.U32 256#usize)
  := do
  loop
    (fun (iter1, out1) => ring.inverse_layer_loop0.body a len iter1 out1)
    (iter, out)

/-- [mldsa::ring::inverse_layer]:
    Source: 'common/mldsa/src/ring.rs' -/
def _root_.mldsa.ring.inverse_layer
  (a : Array Std.U32 256#usize) (len : Std.Usize)
  (out : Array Std.U32 256#usize) :
  Result (Array Std.U32 256#usize)
  := do
  let i ← 128#usize / len
  ring.inverse_layer_loop0 { start := 0#usize, «end» := i } a len out

/-- [mldsa::ring::ntt]:
    Source: 'common/mldsa/src/ring.rs' -/
def _root_.mldsa.ring.ntt
  (w : Array Std.U32 256#usize) : Result (Array Std.U32 256#usize) := do
  let e := Array.repeat 256#usize 0#u32
  let e1 ← ring.forward_layer w 128#usize e
  let w1 ← ring.forward_layer e1 64#usize w
  let e2 ← ring.forward_layer w1 32#usize e1
  let w2 ← ring.forward_layer e2 16#usize w1
  let e3 ← ring.forward_layer w2 8#usize e2
  let w3 ← ring.forward_layer e3 4#usize w2
  let e4 ← ring.forward_layer w3 2#usize e3
  let w4 ← ring.forward_layer e4 1#usize w3
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) e4
  ok w4

/-- [mldsa::ring::intt]:
    Source: 'common/mldsa/src/ring.rs' -/
def _root_.mldsa.ring.intt
  (w : Array Std.U32 256#usize) : Result (Array Std.U32 256#usize) := do
  let e := Array.repeat 256#usize 0#u32
  let e1 ← ring.inverse_layer w 1#usize e
  let w1 ← ring.inverse_layer e1 2#usize w
  let e2 ← ring.inverse_layer w1 4#usize e1
  let w2 ← ring.inverse_layer e2 8#usize w1
  let e3 ← ring.inverse_layer w2 16#usize e2
  let w3 ← ring.inverse_layer e3 32#usize w2
  let e4 ← ring.inverse_layer w3 64#usize e3
  let w4 ← ring.inverse_layer e4 128#usize w3
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) e4
  ring.scale w4 8347681#u32

/-- [mldsa::ring::multiply]:
    Source: 'common/mldsa/src/ring.rs' -/
def _root_.mldsa.ring.multiply
  (a : Array Std.U32 256#usize) (b : Array Std.U32 256#usize) :
  Result (Array Std.U32 256#usize)
  := do
  let a1 ← ring.ntt a
  let b1 ← ring.ntt b
  let c ← ring.product a1 b1
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) a1
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) b1
  ring.intt c

/-- [mldsa::ring::multiply_out]:
    Source: 'common/mldsa/src/ring.rs' -/
def _root_.mldsa.ring.multiply_out
  (a : Array Std.U32 256#usize) (b : Array Std.U32 256#usize) :
  Result (Array Std.U32 256#usize)
  := do
  let c ← ring.product a b
  ring.intt c

/-- [mldsa::ring::vector_ntt]: loop body 0:
    Source: 'common/mldsa/src/ring.rs' -/
@[rust_loop_body]
def _root_.mldsa.ring.vector_ntt_loop.body
  (iter : core.ops.range.Range Std.Usize) (v : Slice (Array Std.U32 256#usize))
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.U32
    256#usize))) (Slice (Array Std.U32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some i =>
    let (a, index_mut_back) ← Slice.index_mut_usize v i
    let a1 ← ring.ntt a
    let s := index_mut_back a1
    ok (cont (iter1, s))

/-- [mldsa::ring::vector_ntt]: loop 0:
    Source: 'common/mldsa/src/ring.rs' -/
@[rust_loop]
def _root_.mldsa.ring.vector_ntt_loop
  (iter : core.ops.range.Range Std.Usize) (v : Slice (Array Std.U32 256#usize))
  :
  Result (Slice (Array Std.U32 256#usize))
  := do
  loop
    (fun (iter1, v1) => ring.vector_ntt_loop.body iter1 v1)
    (iter, v)

/-- [mldsa::ring::vector_ntt]:
    Source: 'common/mldsa/src/ring.rs' -/
@[reducible]
def _root_.mldsa.ring.vector_ntt
  (v : Slice (Array Std.U32 256#usize)) (n : Std.Usize) :
  Result (Slice (Array Std.U32 256#usize))
  := do
  ring.vector_ntt_loop { start := 0#usize, «end» := n } v

/-- [mldsa::ring::vector_intt]: loop body 0:
    Source: 'common/mldsa/src/ring.rs' -/
@[rust_loop_body]
def _root_.mldsa.ring.vector_intt_loop.body
  (iter : core.ops.range.Range Std.Usize) (v : Slice (Array Std.U32 256#usize))
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.U32
    256#usize))) (Slice (Array Std.U32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some i =>
    let (a, index_mut_back) ← Slice.index_mut_usize v i
    let a1 ← ring.intt a
    let s := index_mut_back a1
    ok (cont (iter1, s))

/-- [mldsa::ring::vector_intt]: loop 0:
    Source: 'common/mldsa/src/ring.rs' -/
@[rust_loop]
def _root_.mldsa.ring.vector_intt_loop
  (iter : core.ops.range.Range Std.Usize) (v : Slice (Array Std.U32 256#usize))
  :
  Result (Slice (Array Std.U32 256#usize))
  := do
  loop
    (fun (iter1, v1) => ring.vector_intt_loop.body iter1 v1)
    (iter, v)

/-- [mldsa::ring::vector_intt]:
    Source: 'common/mldsa/src/ring.rs' -/
@[reducible]
def _root_.mldsa.ring.vector_intt
  (v : Slice (Array Std.U32 256#usize)) (n : Std.Usize) :
  Result (Slice (Array Std.U32 256#usize))
  := do
  ring.vector_intt_loop { start := 0#usize, «end» := n } v

/-- [mldsa::ring::add_shifted]: loop body 0:
    Source: 'common/mldsa/src/ring.rs' -/
@[rust_loop_body]
def _root_.mldsa.ring.add_shifted_loop0.body
  (s : Array Std.I32 256#usize) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (sum : Array Std.I32 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I32
    256#usize)) (Array Std.I32 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some j =>
    let i1 ← i + j
    let i2 ← Array.index_usize sum i1
    let i3 ← Array.index_usize s j
    let i4 ← lift (core.num.I32.wrapping_add i2 i3)
    let i5 ← i + j
    let a ← Array.update sum i5 i4
    ok (cont (iter1, a))

/-- [mldsa::ring::add_shifted]: loop 0:
    Source: 'common/mldsa/src/ring.rs' -/
@[rust_loop]
def _root_.mldsa.ring.add_shifted_loop0
  (iter : core.ops.range.Range Std.Usize) (sum : Array Std.I32 256#usize)
  (s : Array Std.I32 256#usize) (i : Std.Usize) :
  Result (Array Std.I32 256#usize)
  := do
  loop
    (fun (iter1, sum1) => ring.add_shifted_loop0.body s i iter1 sum1)
    (iter, sum)

/-- [mldsa::ring::add_shifted]: loop body 1:
    Source: 'common/mldsa/src/ring.rs' -/
@[rust_loop_body]
def _root_.mldsa.ring.add_shifted_loop1.body
  (s : Array Std.I32 256#usize) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (sum : Array Std.I32 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I32
    256#usize)) (Array Std.I32 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some j =>
    let i1 ← i + j
    let i2 ← i1 - 256#usize
    let i3 ← Array.index_usize sum i2
    let i4 ← Array.index_usize s j
    let i5 ← lift (core.num.I32.wrapping_sub i3 i4)
    let i6 ← i + j
    let i7 ← i6 - 256#usize
    let a ← Array.update sum i7 i5
    ok (cont (iter1, a))

/-- [mldsa::ring::add_shifted]: loop 1:
    Source: 'common/mldsa/src/ring.rs' -/
@[rust_loop]
def _root_.mldsa.ring.add_shifted_loop1
  (iter : core.ops.range.Range Std.Usize) (sum : Array Std.I32 256#usize)
  (s : Array Std.I32 256#usize) (i : Std.Usize) :
  Result (Array Std.I32 256#usize)
  := do
  loop
    (fun (iter1, sum1) => ring.add_shifted_loop1.body s i iter1 sum1)
    (iter, sum)

/-- [mldsa::ring::add_shifted]:
    Source: 'common/mldsa/src/ring.rs' -/
def _root_.mldsa.ring.add_shifted
  (sum : Array Std.I32 256#usize) (s : Array Std.I32 256#usize) (i : Std.Usize)
  :
  Result (Array Std.I32 256#usize)
  := do
  let i1 ← 256#usize - i
  let sum1 ← ring.add_shifted_loop0 { start := 0#usize, «end» := i1 } sum s i
  let i2 ← 256#usize - i
  ring.add_shifted_loop1 { start := i2, «end» := 256#usize } sum1 s i

/-- [mldsa::ring::sub_shifted]: loop body 0:
    Source: 'common/mldsa/src/ring.rs' -/
@[rust_loop_body]
def _root_.mldsa.ring.sub_shifted_loop0.body
  (s : Array Std.I32 256#usize) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (sum : Array Std.I32 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I32
    256#usize)) (Array Std.I32 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some j =>
    let i1 ← i + j
    let i2 ← Array.index_usize sum i1
    let i3 ← Array.index_usize s j
    let i4 ← lift (core.num.I32.wrapping_sub i2 i3)
    let i5 ← i + j
    let a ← Array.update sum i5 i4
    ok (cont (iter1, a))

/-- [mldsa::ring::sub_shifted]: loop 0:
    Source: 'common/mldsa/src/ring.rs' -/
@[rust_loop]
def _root_.mldsa.ring.sub_shifted_loop0
  (iter : core.ops.range.Range Std.Usize) (sum : Array Std.I32 256#usize)
  (s : Array Std.I32 256#usize) (i : Std.Usize) :
  Result (Array Std.I32 256#usize)
  := do
  loop
    (fun (iter1, sum1) => ring.sub_shifted_loop0.body s i iter1 sum1)
    (iter, sum)

/-- [mldsa::ring::sub_shifted]: loop body 1:
    Source: 'common/mldsa/src/ring.rs' -/
@[rust_loop_body]
def _root_.mldsa.ring.sub_shifted_loop1.body
  (s : Array Std.I32 256#usize) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (sum : Array Std.I32 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I32
    256#usize)) (Array Std.I32 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some j =>
    let i1 ← i + j
    let i2 ← i1 - 256#usize
    let i3 ← Array.index_usize sum i2
    let i4 ← Array.index_usize s j
    let i5 ← lift (core.num.I32.wrapping_add i3 i4)
    let i6 ← i + j
    let i7 ← i6 - 256#usize
    let a ← Array.update sum i7 i5
    ok (cont (iter1, a))

/-- [mldsa::ring::sub_shifted]: loop 1:
    Source: 'common/mldsa/src/ring.rs' -/
@[rust_loop]
def _root_.mldsa.ring.sub_shifted_loop1
  (iter : core.ops.range.Range Std.Usize) (sum : Array Std.I32 256#usize)
  (s : Array Std.I32 256#usize) (i : Std.Usize) :
  Result (Array Std.I32 256#usize)
  := do
  loop
    (fun (iter1, sum1) => ring.sub_shifted_loop1.body s i iter1 sum1)
    (iter, sum)

/-- [mldsa::ring::sub_shifted]:
    Source: 'common/mldsa/src/ring.rs' -/
def _root_.mldsa.ring.sub_shifted
  (sum : Array Std.I32 256#usize) (s : Array Std.I32 256#usize) (i : Std.Usize)
  :
  Result (Array Std.I32 256#usize)
  := do
  let i1 ← 256#usize - i
  let sum1 ← ring.sub_shifted_loop0 { start := 0#usize, «end» := i1 } sum s i
  let i2 ← 256#usize - i
  ring.sub_shifted_loop1 { start := i2, «end» := 256#usize } sum1 s i

/-- [mldsa::ring::challenge_times]: loop body 0:
    Source: 'common/mldsa/src/ring.rs' -/
@[rust_loop_body]
def _root_.mldsa.ring.challenge_times_loop.body
  (c : Array Std.U32 256#usize) (s : Array Std.I32 256#usize)
  (iter : core.ops.range.Range Std.Usize) (sum : Array Std.I32 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I32
    256#usize)) (Array Std.I32 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some i =>
    let i1 ← Array.index_usize c i
    if i1 = 1#u32
    then let sum1 ← ring.add_shifted sum s i
         ok (cont (iter1, sum1))
    else
      let i2 ← Array.index_usize c i
      let i3 ← ring.Q - 1#u32
      if i2 = i3
      then let sum1 ← ring.sub_shifted sum s i
           ok (cont (iter1, sum1))
      else ok (cont (iter1, sum))

/-- [mldsa::ring::challenge_times]: loop 0:
    Source: 'common/mldsa/src/ring.rs' -/
@[rust_loop]
def _root_.mldsa.ring.challenge_times_loop
  (iter : core.ops.range.Range Std.Usize) (c : Array Std.U32 256#usize)
  (s : Array Std.I32 256#usize) (sum : Array Std.I32 256#usize) :
  Result (Array Std.I32 256#usize)
  := do
  loop
    (fun (iter1, sum1) => ring.challenge_times_loop.body c s iter1 sum1)
    (iter, sum)

/-- [mldsa::ring::challenge_times]:
    Source: 'common/mldsa/src/ring.rs' -/
def _root_.mldsa.ring.challenge_times
  (c : Array Std.U32 256#usize) (s : Array Std.I32 256#usize) :
  Result (Array Std.I32 256#usize)
  := do
  let sum := Array.repeat 256#usize 0#i32
  ring.challenge_times_loop { start := 0#usize, «end» := 256#usize } c s sum

/-- [mldsa::ring::{impl core::clone::Clone for mldsa::ring::Matrix}::clone]:
    Source: 'common/mldsa/src/ring.rs' -/
def _root_.mldsa.ring.Matrix.Insts.CoreCloneClone.clone
  (self : ring.Matrix) : Result ring.Matrix := do
  let i ← lift (core.clone.impls.CloneUsize.clone self.k)
  let i1 ← lift (core.clone.impls.CloneUsize.clone self.l)
  let a ←
    core.array.CloneArray.clone (core.clone.CloneArray 7#usize
      (core.clone.CloneArray 256#usize core.clone.CloneU32)) self.rows
  ok { k := i, l := i1, rows := a }

/-- Trait implementation: [mldsa::ring::{impl core::clone::Clone for mldsa::ring::Matrix}]
    Source: 'common/mldsa/src/ring.rs' -/
@[reducible]
def _root_.mldsa.ring.Matrix.Insts.CoreCloneClone : core.clone.Clone ring.Matrix := {
  clone := ring.Matrix.Insts.CoreCloneClone.clone
}

/-- [mldsa::ring::inner]: loop body 1:
    Source: 'common/mldsa/src/ring.rs' -/
@[rust_loop_body]
def _root_.mldsa.ring.inner_loop0_loop0.body
  (a : Array Std.U32 256#usize) (b : Array Std.U32 256#usize)
  (iter : core.ops.range.Range Std.Usize) (sum : Array Std.U64 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    256#usize)) (Array Std.U64 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some j =>
    let i ← Array.index_usize sum j
    let i1 ← Array.index_usize a j
    let i2 ← lift (UScalar.cast .U64 i1)
    let i3 ← Array.index_usize b j
    let i4 ← lift (UScalar.cast .U64 i3)
    let i5 ← lift (core.num.U64.wrapping_mul i2 i4)
    let i6 ← lift (core.num.U64.wrapping_add i i5)
    let a1 ← Array.update sum j i6
    ok (cont (iter1, a1))

/-- [mldsa::ring::inner]: loop 1:
    Source: 'common/mldsa/src/ring.rs' -/
@[rust_loop]
def _root_.mldsa.ring.inner_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (sum : Array Std.U64 256#usize)
  (a : Array Std.U32 256#usize) (b : Array Std.U32 256#usize) :
  Result (Array Std.U64 256#usize)
  := do
  loop
    (fun (iter1, sum1) => ring.inner_loop0_loop0.body a b iter1 sum1)
    (iter, sum)

/-- [mldsa::ring::inner]: loop body 0:
    Source: 'common/mldsa/src/ring.rs' -/
@[rust_loop_body]
def _root_.mldsa.ring.inner_loop0.body
  (row : Array (Array Std.U32 256#usize) 7#usize)
  (v : Slice (Array Std.U32 256#usize)) (iter : core.ops.range.Range Std.Usize)
  (sum : Array Std.U64 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    256#usize)) (Array Std.U64 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some s =>
    let a ← Array.index_usize row s
    let b ← Slice.index_usize v s
    let sum1 ←
      ring.inner_loop0_loop0 { start := 0#usize, «end» := 256#usize } sum a b
    ok (cont (iter1, sum1))

/-- [mldsa::ring::inner]: loop 0:
    Source: 'common/mldsa/src/ring.rs' -/
@[rust_loop]
def _root_.mldsa.ring.inner_loop0
  (iter : core.ops.range.Range Std.Usize)
  (row : Array (Array Std.U32 256#usize) 7#usize)
  (v : Slice (Array Std.U32 256#usize)) (sum : Array Std.U64 256#usize) :
  Result (Array Std.U64 256#usize)
  := do
  loop
    (fun (iter1, sum1) => ring.inner_loop0.body row v iter1 sum1)
    (iter, sum)

/-- [mldsa::ring::inner]: loop body 2:
    Source: 'common/mldsa/src/ring.rs' -/
@[rust_loop_body]
def _root_.mldsa.ring.inner_loop1.body
  (sum : Array Std.U64 256#usize) (iter : core.ops.range.Range Std.Usize)
  (out : Array Std.U32 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    256#usize)) (Array Std.U32 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let i ← Array.index_usize sum j
    let i1 ← ring.reduce i
    let a ← Array.update out j i1
    ok (cont (iter1, a))

/-- [mldsa::ring::inner]: loop 2:
    Source: 'common/mldsa/src/ring.rs' -/
@[rust_loop]
def _root_.mldsa.ring.inner_loop1
  (iter : core.ops.range.Range Std.Usize) (sum : Array Std.U64 256#usize)
  (out : Array Std.U32 256#usize) :
  Result (Array Std.U32 256#usize)
  := do
  loop
    (fun (iter1, out1) => ring.inner_loop1.body sum iter1 out1)
    (iter, out)

/-- [mldsa::ring::inner]:
    Source: 'common/mldsa/src/ring.rs' -/
def _root_.mldsa.ring.inner
  (row : Array (Array Std.U32 256#usize) 7#usize)
  (v : Slice (Array Std.U32 256#usize)) (l : Std.Usize) :
  Result (Array Std.U32 256#usize)
  := do
  let sum := Array.repeat 256#usize 0#u64
  let sum1 ← ring.inner_loop0 { start := 0#usize, «end» := l } row v sum
  let out := Array.repeat 256#usize 0#u32
  let out1 ← ring.inner_loop1 { start := 0#usize, «end» := 256#usize } sum1 out
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes) sum1
  ok out1

/-- [mldsa::ring::{mldsa::ring::Matrix}::times_ntt]: loop body 0:
    Source: 'common/mldsa/src/ring.rs' -/
@[rust_loop_body]
def _root_.mldsa.ring.Matrix.times_ntt_loop.body
  (i : Std.Usize) (a : Array (Array (Array Std.U32 256#usize) 7#usize) 8#usize)
  (v : Slice (Array Std.U32 256#usize)) (iter : core.ops.range.Range Std.Usize)
  (out : Slice (Array Std.U32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.U32
    256#usize))) (Slice (Array Std.U32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some r =>
    let a1 ← Array.index_usize a r
    let a2 ← ring.inner a1 v i
    let s ← Slice.update out r a2
    ok (cont (iter1, s))

/-- [mldsa::ring::{mldsa::ring::Matrix}::times_ntt]: loop 0:
    Source: 'common/mldsa/src/ring.rs' -/
@[rust_loop]
def _root_.mldsa.ring.Matrix.times_ntt_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (a : Array (Array (Array Std.U32 256#usize) 7#usize) 8#usize)
  (v : Slice (Array Std.U32 256#usize)) (out : Slice (Array Std.U32 256#usize))
  :
  Result (Slice (Array Std.U32 256#usize))
  := do
  loop
    (fun (iter1, out1) => ring.Matrix.times_ntt_loop.body i a v iter1 out1)
    (iter, out)

/-- [mldsa::ring::{mldsa::ring::Matrix}::times_ntt]:
    Source: 'common/mldsa/src/ring.rs' -/
@[reducible]
def _root_.mldsa.ring.Matrix.times_ntt
  (self : ring.Matrix) (v : Slice (Array Std.U32 256#usize))
  (out : Slice (Array Std.U32 256#usize)) :
  Result (Slice (Array Std.U32 256#usize))
  := do
  ring.Matrix.times_ntt_loop { start := 0#usize, «end» := self.k } self.l
    self.rows v out

/-- [mldsa::ring::{mldsa::ring::Matrix}::times]: loop body 0:
    Source: 'common/mldsa/src/ring.rs' -/
@[rust_loop_body]
def _root_.mldsa.ring.Matrix.times_loop.body
  (v : Slice (Array Std.U32 256#usize)) (iter : core.ops.range.Range Std.Usize)
  (hat : Array (Array Std.U32 256#usize) 7#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U32
    256#usize) 7#usize)) (Array (Array Std.U32 256#usize) 7#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done hat)
  | some s =>
    let a ← Slice.index_usize v s
    let a1 ← Array.update hat s a
    ok (cont (iter1, a1))

/-- [mldsa::ring::{mldsa::ring::Matrix}::times]: loop 0:
    Source: 'common/mldsa/src/ring.rs' -/
@[rust_loop]
def _root_.mldsa.ring.Matrix.times_loop
  (iter : core.ops.range.Range Std.Usize) (v : Slice (Array Std.U32 256#usize))
  (hat : Array (Array Std.U32 256#usize) 7#usize) :
  Result (Array (Array Std.U32 256#usize) 7#usize)
  := do
  loop
    (fun (iter1, hat1) => ring.Matrix.times_loop.body v iter1 hat1)
    (iter, hat)

/-- [mldsa::ring::{mldsa::ring::Matrix}::times]:
    Source: 'common/mldsa/src/ring.rs' -/
def _root_.mldsa.ring.Matrix.times
  (self : ring.Matrix) (v : Slice (Array Std.U32 256#usize))
  (out : Slice (Array Std.U32 256#usize)) :
  Result (Slice (Array Std.U32 256#usize))
  := do
  let a := Array.repeat 256#usize 0#u32
  let hat := Array.repeat 7#usize a
  let hat1 ← ring.Matrix.times_loop { start := 0#usize, «end» := self.l } v hat
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut hat1)
  let s1 ← ring.vector_ntt s self.l
  let hat2 := to_slice_mut_back s1
  let s2 ← lift (Array.to_slice hat2)
  let out1 ← ring.Matrix.times_ntt self s2 out
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize 256#usize
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) hat2
  ring.vector_intt out1 self.k

end mldsa
