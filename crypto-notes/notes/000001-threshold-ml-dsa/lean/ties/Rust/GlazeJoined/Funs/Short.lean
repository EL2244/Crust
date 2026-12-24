-- Written by code/translate.sh from the crate glaze-joined. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GlazeJoined.Types
import Rust.GlazeJoined.Ext
import Rust.GlazeJoined.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_joined

variable [X : Ext]

/-- [glaze_joined::short::DIM]
    Source: 'glaze/joined/src/short.rs' -/
@[global_simps, irreducible] def _root_.glaze_joined.short.DIM : Std.Usize := 257#usize

/-- [glaze_joined::short::wide]:
    Source: 'glaze/joined/src/short.rs' -/
def _root_.glaze_joined.short.wide
  (d : glaze.draw.Draw) : Result (Std.U128 × glaze.draw.Draw) := do
  let (i, d1) ← glaze.draw.Draw.u64 d
  let i1 ← lift (UScalar.cast .U128 i)
  let (i2, d2) ← glaze.draw.Draw.u64 d1
  let i3 ← lift (UScalar.cast .U128 i2)
  let i4 ← i3 <<< 64#i32
  let i5 ← lift (i1 ||| i4)
  ok (i5, d2)

/-- [glaze_joined::short::TERMS]
    Source: 'glaze/joined/src/short.rs' -/
@[global_simps, irreducible] def _root_.glaze_joined.short.TERMS : Std.I128 := 28#i128

/-- [glaze_joined::short::CHANCE]
    Source: 'glaze/joined/src/short.rs' -/
@[global_simps, irreducible] def _root_.glaze_joined.short.CHANCE : Std.U32 := 120#u32

/-- [glaze_joined::short::EXPONENT]
    Source: 'glaze/joined/src/short.rs' -/
@[global_simps, irreducible] def _root_.glaze_joined.short.EXPONENT : Std.U32 := 100#u32

/-- [glaze_joined::short::LN2]
    Source: 'glaze/joined/src/short.rs' -/
@[global_simps, irreducible]
def _root_.glaze_joined.short.LN2 : Std.I128 := 58966440806378323534486035691038621099#i128

/-- [glaze_joined::short::power]: loop body 0:
    Source: 'glaze/joined/src/short.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.short.power_loop.body
  (one : Std.I128) (t : Std.I128) (iter : core.ops.range.Range Std.I128)
  (acc : Std.I128) :
  Result (ControlFlow ((core.ops.range.Range Std.I128) × Std.I128) Std.I128)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepI128 iter
  match o with
  | none => ok (done acc)
  | some step =>
    let i ← glaze.fixed.mul_shift t acc short.CHANCE
    let i1 ← short.TERMS - step
    let i2 ← one / i1
    let term ← glaze.fixed.mul_shift i i2 short.CHANCE
    let acc1 ← lift (core.num.I128.wrapping_sub one term)
    ok (cont (iter1, acc1))

/-- [glaze_joined::short::power]: loop 0:
    Source: 'glaze/joined/src/short.rs' -/
@[rust_loop]
def _root_.glaze_joined.short.power_loop
  (iter : core.ops.range.Range Std.I128) (one : Std.I128) (t : Std.I128)
  (acc : Std.I128) :
  Result Std.I128
  := do
  loop
    (fun (iter1, acc1) => short.power_loop.body one t iter1 acc1)
    (iter, acc)

/-- [glaze_joined::short::power]:
    Source: 'glaze/joined/src/short.rs' -/
def _root_.glaze_joined.short.power (f : Std.I128) : Result Std.I128 := do
  let one ← 1#i128 <<< short.CHANCE
  let i ← short.CHANCE - short.EXPONENT
  let i1 ← f <<< i
  let t ← glaze.fixed.mul_shift i1 short.LN2 126#u32
  let acc ←
    short.power_loop { start := 0#i128, «end» := short.TERMS } one t one
  let i2 ← short.CHANCE - 110#u32
  let i3 ← 1#i128 <<< i2
  ok (core.num.I128.wrapping_add acc i3)

/-- [glaze_joined::short::coin]: loop body 0:
    Source: 'glaze/joined/src/short.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.short.coin_loop.body
  (whole : Std.I64) (bits : Std.U128) (iter : core.ops.range.Range Std.I32)
  (set : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.I32) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepI32 iter
  match o with
  | none => ok (done set)
  | some i =>
    let i1 ← bits >>> i
    let i2 ← lift (UScalar.cast .U64 i1)
    let i3 ← lift (i2 &&& 1#u64)
    let i4 ← lift (IScalar.cast .I64 i)
    let i5 ← lift (core.num.I64.wrapping_sub i4 whole)
    let i6 ← i5 >>> 63#i32
    let i7 ← core.hint.black_box i6
    let i8 ← lift (IScalar.hcast .U64 i7)
    let i9 ← lift (i3 &&& i8)
    let set1 ← lift (set ||| i9)
    ok (cont (iter1, set1))

/-- [glaze_joined::short::coin]: loop 0:
    Source: 'glaze/joined/src/short.rs' -/
@[rust_loop]
def _root_.glaze_joined.short.coin_loop
  (iter : core.ops.range.Range Std.I32) (whole : Std.I64) (bits : Std.U128)
  (set : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, set1) => short.coin_loop.body whole bits iter1 set1)
    (iter, set)

/-- [glaze_joined::short::coin]:
    Source: 'glaze/joined/src/short.rs' -/
def _root_.glaze_joined.short.coin
  (d : glaze.draw.Draw) (e : Std.I128) :
  Result (Std.U64 × glaze.draw.Draw)
  := do
  let i ← e >>> short.EXPONENT
  let whole ← lift (IScalar.cast .I64 i)
  let (bits, d1) ← short.wide d
  let set ←
    short.coin_loop { start := 0#i32, «end» := 128#i32 } whole bits 0#u64
  let (i1, d2) ← short.wide d1
  let i2 ← 128#u32 - short.CHANCE
  let i3 ← i1 >>> i2
  let i4 ← lift (UScalar.hcast .I128 i3)
  let i5 ← 1#i128 <<< short.EXPONENT
  let i6 ← i5 - 1#i128
  let i7 ← lift (e &&& i6)
  let i8 ← short.power i7
  let i9 ← lift (core.num.I128.wrapping_sub i4 i8)
  let below ← i9 >>> 127#i32
  let i10 ← lift (IScalar.hcast .U64 below)
  let i11 ← lift (i10 &&& 1#u64)
  let i12 ← lift (~~~ set)
  let i13 ← lift (i11 &&& i12)
  ok (i13, d2)

/-- [glaze_joined::short::exponent]:
    Source: 'glaze/joined/src/short.rs' -/
def _root_.glaze_joined.short.exponent (t : form.Test) (gap : Std.I64) : Result Std.I128 := do
  let i ← lift (IScalar.cast .I128 gap)
  let i1 ← i <<< 14#i32
  let e ← glaze.fixed.mul_shift i1 t.per_square 64#u32
  let i2 ← short.EXPONENT - 96#u32
  let i3 ← 1#i128 <<< i2
  let i4 ← t.log_m - i3
  let i5 ← lift (core.num.I128.wrapping_add e i4)
  glaze.fixed.larger i5 0#i128

/-- [glaze_joined::short::squares]: loop body 0:
    Source: 'glaze/joined/src/short.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.short.squares_loop.body
  (x : Slice Std.I64) (iter : core.ops.range.Range Std.Usize) (sum : Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I64) Std.I64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some j =>
    let i ← Slice.index_usize x j
    let i1 ← Slice.index_usize x j
    let i2 ← lift (core.num.I64.wrapping_mul i i1)
    let sum1 ← lift (core.num.I64.wrapping_add sum i2)
    ok (cont (iter1, sum1))

/-- [glaze_joined::short::squares]: loop 0:
    Source: 'glaze/joined/src/short.rs' -/
@[rust_loop]
def _root_.glaze_joined.short.squares_loop
  (iter : core.ops.range.Range Std.Usize) (x : Slice Std.I64) (sum : Std.I64) :
  Result Std.I64
  := do
  loop
    (fun (iter1, sum1) => short.squares_loop.body x iter1 sum1)
    (iter, sum)

/-- [glaze_joined::short::squares]:
    Source: 'glaze/joined/src/short.rs' -/
def _root_.glaze_joined.short.squares (x : Slice Std.I64) : Result Std.I64 := do
  let i := Slice.len x
  short.squares_loop { start := 0#usize, «end» := i } x 0#i64

/-- [glaze_joined::short::keep]: loop body 0:
    Source: 'glaze/joined/src/short.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.short.keep_loop.body
  (i : Std.I64) (z : Slice Std.I64) (iter : core.ops.range.Range Std.Usize)
  («over» : Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I64) Std.I64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «over»)
  | some j =>
    let i1 ← 4#i64 * i
    let i2 ← Slice.index_usize z j
    let i3 ← lift (core.num.I64.wrapping_sub i1 i2)
    let i4 ← 4#i64 * i
    let i5 ← Slice.index_usize z j
    let i6 ← lift (core.num.I64.wrapping_add i4 i5)
    let i7 ← lift (i3 ||| i6)
    let over1 ← lift («over» ||| i7)
    ok (cont (iter1, over1))

/-- [glaze_joined::short::keep]: loop 0:
    Source: 'glaze/joined/src/short.rs' -/
@[rust_loop]
def _root_.glaze_joined.short.keep_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.I64) (z : Slice Std.I64)
  («over» : Std.I64) :
  Result Std.I64
  := do
  loop
    (fun (iter1, over1) => short.keep_loop.body i z iter1 over1)
    (iter, «over»)

/-- [glaze_joined::short::keep]:
    Source: 'glaze/joined/src/short.rs' -/
def _root_.glaze_joined.short.keep
  (t : form.Test) (d : glaze.draw.Draw) (y : Slice Std.I64) (z : Slice Std.I64)
  :
  Result (Bool × glaze.draw.Draw)
  := do
  let length ← short.squares z
  let «over» ← lift (core.num.I64.wrapping_sub t.bound length)
  let i := Slice.len z
  let over1 ← short.keep_loop { start := 0#usize, «end» := i } t.sigma z «over»
  let i1 ← short.squares y
  let i2 ← lift (core.num.I64.wrapping_sub length i1)
  let i3 ← short.exponent t i2
  let (kept, d1) ← short.coin d i3
  let i4 ← over1 >>> 63#i32
  let i5 ← lift (~~~ i4)
  let i6 ← lift (IScalar.hcast .U64 i5)
  let i7 ← lift (kept &&& i6)
  let i8 ← lift (i7 &&& 1#u64)
  let i9 ← core.hint.black_box i8
  let b ← ct.open core.core.marker.CopyBool (i9 = 1#u64)
  ok (b, d1)

/-- [glaze_joined::short::respond]: loop body 1:
    Source: 'glaze/joined/src/short.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.short.respond_loop0_loop0.body
  (g : Slice Std.I16) (a : Array Std.I32 257#usize) (j : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (v : Std.I32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I32) Std.I32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some i =>
    let i1 ← j * short.DIM
    let i2 ← i1 + i
    let i3 ← Slice.index_usize g i2
    let i4 ← lift (IScalar.cast .I32 i3)
    let i5 ← Array.index_usize a i
    let i6 ← lift (core.num.I32.wrapping_mul i4 i5)
    let v1 ← lift (core.num.I32.wrapping_add v i6)
    ok (cont (iter1, v1))

/-- [glaze_joined::short::respond]: loop 1:
    Source: 'glaze/joined/src/short.rs' -/
@[rust_loop]
def _root_.glaze_joined.short.respond_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (g : Slice Std.I16)
  (a : Array Std.I32 257#usize) (j : Std.Usize) (v : Std.I32) :
  Result Std.I32
  := do
  loop
    (fun (iter1, v1) => short.respond_loop0_loop0.body g a j iter1 v1)
    (iter, v)

/-- [glaze_joined::short::respond]: loop body 0:
    Source: 'glaze/joined/src/short.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.short.respond_loop0.body
  (g : Slice Std.I16) (a : Array Std.I32 257#usize) (y : Slice Std.I64)
  (iter : core.ops.range.Range Std.Usize) (z : Slice Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.I64))
    (Slice Std.I64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done z)
  | some j =>
    let v ←
      short.respond_loop0_loop0 { start := 0#usize, «end» := short.DIM } g a j
        0#i32
    let i ← Slice.index_usize y j
    let i1 ← lift (IScalar.cast .I64 v)
    let i2 ← lift (core.num.I64.wrapping_add i i1)
    let s ← Slice.update z j i2
    ok (cont (iter1, s))

/-- [glaze_joined::short::respond]: loop 0:
    Source: 'glaze/joined/src/short.rs' -/
@[rust_loop]
def _root_.glaze_joined.short.respond_loop0
  (iter : core.ops.range.Range Std.Usize) (g : Slice Std.I16)
  (a : Array Std.I32 257#usize) (y : Slice Std.I64) (z : Slice Std.I64) :
  Result (Slice Std.I64)
  := do
  loop
    (fun (iter1, z1) => short.respond_loop0.body g a y iter1 z1)
    (iter, z)

/-- [glaze_joined::short::respond]:
    Source: 'glaze/joined/src/short.rs' -/
def _root_.glaze_joined.short.respond
  (g : Slice Std.I16) (a : Array Std.I32 257#usize) (y : Slice Std.I64)
  (z : Slice Std.I64) :
  Result (Slice Std.I64)
  := do
  let i := Slice.len z
  short.respond_loop0 { start := 0#usize, «end» := i } g a y z

/-- [glaze_joined::short::mask]: loop body 0:
    Source: 'glaze/joined/src/short.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.short.mask_loop.body
  (rounder : glaze.normal.Rounder) (root : Std.I128)
  (iter : core.ops.range.Range Std.Usize) (d : glaze.draw.Draw)
  (y : Slice Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × glaze.draw.Draw ×
    (Slice Std.I64)) (glaze.draw.Draw × (Slice Std.I64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (d, y))
  | some j =>
    let (i, d1) ← glaze.normal.standard d
    let i1 ← 96#u32 + glaze.normal.NORMAL_FRAC
    let i2 ← i1 - glaze.fixed.FRAC
    let centre ← glaze.fixed.mul_shift root i i2
    let (i3, d2) ← glaze.normal.Rounder.round rounder d1 centre
    let s ← Slice.update y j i3
    ok (cont (iter1, d2, s))

/-- [glaze_joined::short::mask]: loop 0:
    Source: 'glaze/joined/src/short.rs' -/
@[rust_loop]
def _root_.glaze_joined.short.mask_loop
  (iter : core.ops.range.Range Std.Usize) (d : glaze.draw.Draw)
  (rounder : glaze.normal.Rounder) (y : Slice Std.I64) (root : Std.I128) :
  Result (glaze.draw.Draw × (Slice Std.I64))
  := do
  loop
    (fun (iter1, d1, y1) => short.mask_loop.body rounder root iter1 d1 y1)
    (iter, d, y)

/-- [glaze_joined::short::mask]:
    Source: 'glaze/joined/src/short.rs' -/
def _root_.glaze_joined.short.mask
  (t : form.Test) (d : glaze.draw.Draw) (rounder : glaze.normal.Rounder)
  (y : Slice Std.I64) :
  Result (glaze.draw.Draw × (Slice Std.I64))
  := do
  let i ← t.sigma * t.sigma
  let i1 ← i - 256#i64
  let i2 ← lift (IScalar.hcast .U128 i1)
  let i3 ← i2 <<< 64#i32
  let i4 ← glaze.fixed.isqrt_wide i3 0#u128
  let root ← lift (UScalar.hcast .I128 i4)
  let i5 := Slice.len y
  short.mask_loop { start := 0#usize, «end» := i5 } d rounder y root

/-- [glaze_joined::short::SIZES]
    Source: 'glaze/joined/src/short.rs' -/
@[global_simps, irreducible]
def _root_.glaze_joined.short.SIZES : Array Std.U32 191#usize :=
  Array.make 191#usize [
    26772563#u32, 80291550#u32, 133732198#u32, 187042535#u32, 240170969#u32,
    293066441#u32, 345678568#u32, 397957789#u32, 449855505#u32, 501324212#u32,
    552317634#u32, 602790846#u32, 652700391#u32, 702004392#u32, 750662655#u32,
    798636765#u32, 845890173#u32, 892388275#u32, 938098483#u32, 982990287#u32,
    1027035306#u32, 1070207332#u32, 1112482364#u32, 1153838632#u32,
    1194256613#u32, 1233719039#u32, 1272210893#u32, 1309719399#u32,
    1346234002#u32, 1381746342#u32, 1416250217#u32, 1449741543#u32,
    1482218303#u32, 1513680492#u32, 1544130055#u32, 1573570819#u32,
    1602008421#u32, 1629450230#u32, 1655905269#u32, 1681384126#u32,
    1705898871#u32, 1729462962#u32, 1752091156#u32, 1773799414#u32,
    1794604808#u32, 1814525425#u32, 1833580274#u32, 1851789192#u32,
    1869172749#u32, 1885752157#u32, 1901549182#u32, 1916586053#u32,
    1930885377#u32, 1944470057#u32, 1957363213#u32, 1969588102#u32,
    1981168047#u32, 1992126367#u32, 2002486309#u32, 2012270987#u32,
    2021503324#u32, 2030205997#u32, 2038401385#u32, 2046111526#u32,
    2053358070#u32, 2060162245#u32, 2066544820#u32, 2072526074#u32,
    2078125769#u32, 2083363130#u32, 2088256820#u32, 2092824927#u32,
    2097084950#u32, 2101053790#u32, 2104747741#u32, 2108182486#u32,
    2111373096#u32, 2114334031#u32, 2117079142#u32, 2119621676#u32,
    2121974284#u32, 2124149029#u32, 2126157395#u32, 2128010301#u32,
    2129718111#u32, 2131290651#u32, 2132737223#u32, 2134066618#u32,
    2135287135#u32, 2136406597#u32, 2137432370#u32, 2138371377#u32,
    2139230118#u32, 2140014687#u32, 2140730792#u32, 2141383768#u32,
    2141978600#u32, 2142519936#u32, 2143012107#u32, 2143459141#u32,
    2143864781#u32, 2144232501#u32, 2144565520#u32, 2144866819#u32,
    2145139153#u32, 2145385066#u32, 2145606905#u32, 2145806831#u32,
    2145986832#u32, 2146148737#u32, 2146294222#u32, 2146424825#u32,
    2146541954#u32, 2146646896#u32, 2146740828#u32, 2146824823#u32,
    2146899858#u32, 2146966824#u32, 2147026531#u32, 2147079713#u32,
    2147127037#u32, 2147169107#u32, 2147206470#u32, 2147239621#u32,
    2147269005#u32, 2147295025#u32, 2147318044#u32, 2147338388#u32,
    2147356350#u32, 2147372194#u32, 2147386155#u32, 2147398446#u32,
    2147409255#u32, 2147418752#u32, 2147427088#u32, 2147434398#u32,
    2147440802#u32, 2147446407#u32, 2147451308#u32, 2147455589#u32,
    2147459324#u32, 2147462580#u32, 2147465416#u32, 2147467884#u32,
    2147470029#u32, 2147471891#u32, 2147473507#u32, 2147474907#u32,
    2147476119#u32, 2147477168#u32, 2147478074#u32, 2147478856#u32,
    2147479531#u32, 2147480112#u32, 2147480612#u32, 2147481042#u32,
    2147481411#u32, 2147481728#u32, 2147482000#u32, 2147482233#u32,
    2147482432#u32, 2147482602#u32, 2147482747#u32, 2147482871#u32,
    2147482976#u32, 2147483066#u32, 2147483142#u32, 2147483207#u32,
    2147483262#u32, 2147483309#u32, 2147483348#u32, 2147483381#u32,
    2147483409#u32, 2147483433#u32, 2147483453#u32, 2147483470#u32,
    2147483484#u32, 2147483496#u32, 2147483506#u32, 2147483514#u32,
    2147483521#u32, 2147483527#u32, 2147483532#u32, 2147483536#u32,
    2147483539#u32, 2147483541#u32, 2147483543#u32, 2147483545#u32,
    2147483546#u32, 2147483547#u32, 2147483548#u32
    ]

/-- [glaze_joined::short::past_the_table]:
    Source: 'glaze/joined/src/short.rs' -/
def _root_.glaze_joined.short.past_the_table (word : Std.U32) : Result Bool := do
  let i ← word >>> 1#i32
  let s ← lift (Array.to_slice short.SIZES)
  let i1 := Slice.len s
  let i2 ← i1 - 1#usize
  let i3 ← Array.index_usize short.SIZES i2
  ok (i >= i3)

/-- [glaze_joined::short::words]: loop body 0:
    Source: 'glaze/joined/src/short.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.short.words_loop.body
  (b : alloc.vec.Vec Std.U8) (iter : core.ops.range.Range Std.Usize)
  (out : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32))
    (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← 4#usize * i
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) b i1
    let i3 ← 4#usize * i
    let i4 ← i3 + 1#usize
    let i5 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) b i4
    let i6 ← 4#usize * i
    let i7 ← i6 + 2#usize
    let i8 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) b i7
    let i9 ← 4#usize * i
    let i10 ← i9 + 3#usize
    let i11 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) b i10
    let i12 ←
      lift (core.num.U32.from_le_bytes
        (Array.make 4#usize [ i2, i5, i8, i11 ]))
    let s ← Slice.update out i i12
    ok (cont (iter1, s))

/-- [glaze_joined::short::words]: loop 0:
    Source: 'glaze/joined/src/short.rs' -/
@[rust_loop]
def _root_.glaze_joined.short.words_loop
  (iter : core.ops.range.Range Std.Usize) (out : Slice Std.U32)
  (b : alloc.vec.Vec Std.U8) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, out1) => short.words_loop.body b iter1 out1)
    (iter, out)

/-- [glaze_joined::short::words]:
    Source: 'glaze/joined/src/short.rs' -/
def _root_.glaze_joined.short.words
  (s : mldsa.keccak.Stream) (out : Slice Std.U32) :
  Result (mldsa.keccak.Stream × (Slice Std.U32))
  := do
  let i := Slice.len out
  let i1 ← 4#usize * i
  let b ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i1
  let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut b)
  let (s2, s3) ← mldsa.keccak.Stream.squeeze s s1
  let i2 := Slice.len out
  let b1 := deref_mut_back s3
  let out1 ← short.words_loop { start := 0#usize, «end» := i2 } out b1
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) b1
  ok (s2, out1)

/-- [glaze_joined::short::matrix_row]: loop body 0:
    Source: 'glaze/joined/src/short.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.short.matrix_row_loop0.body
  (w : Array Std.U32 257#usize) (iter : core.ops.range.Range Std.Usize)
  (again : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done again)
  | some i =>
    let i1 ← Array.index_usize w i
    let b ← short.past_the_table i1
    ok (cont (iter1, again || b))

/-- [glaze_joined::short::matrix_row]: loop 0:
    Source: 'glaze/joined/src/short.rs' -/
@[rust_loop]
def _root_.glaze_joined.short.matrix_row_loop0
  (iter : core.ops.range.Range Std.Usize) (w : Array Std.U32 257#usize)
  (again : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, again1) => short.matrix_row_loop0.body w iter1 again1)
    (iter, again)

/-- [glaze_joined::short::matrix_row]: loop body 2:
    Source: 'glaze/joined/src/short.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.short.matrix_row_loop1_loop0.body
  (i : Std.Usize) (s : mldsa.keccak.Stream) (w : Array Std.U32 257#usize) :
  Result (ControlFlow (mldsa.keccak.Stream × (Array Std.U32 257#usize))
    (mldsa.keccak.Stream × (Array Std.U32 257#usize)))
  := do
  let i1 ← Array.index_usize w i
  let b ← short.past_the_table i1
  let b1 ← ct.open core.core.marker.CopyBool b
  if b1
  then
    let i2 ← i + 1#usize
    let (s1, index_mut_back) ←
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeUsizeSlice Std.U32)) w
        { start := i, «end» := i2 }
    let (s2, s3) ← short.words s s1
    let w1 := index_mut_back s3
    ok (cont (s2, w1))
  else ok (done (s, w))

/-- [glaze_joined::short::matrix_row]: loop 2:
    Source: 'glaze/joined/src/short.rs' -/
@[rust_loop]
def _root_.glaze_joined.short.matrix_row_loop1_loop0
  (s : mldsa.keccak.Stream) (w : Array Std.U32 257#usize) (i : Std.Usize) :
  Result (mldsa.keccak.Stream × (Array Std.U32 257#usize))
  := do
  loop
    (fun (s1, w1) => short.matrix_row_loop1_loop0.body i s1 w1)
    (s, w)

/-- [glaze_joined::short::matrix_row]: loop body 1:
    Source: 'glaze/joined/src/short.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.short.matrix_row_loop1.body
  (iter : core.ops.range.Range Std.Usize) (s : mldsa.keccak.Stream)
  (w : Array Std.U32 257#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mldsa.keccak.Stream ×
    (Array Std.U32 257#usize)) (mldsa.keccak.Stream × (Array Std.U32
    257#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (s, w))
  | some i =>
    let (s1, w1) ← short.matrix_row_loop1_loop0 s w i
    ok (cont (iter1, s1, w1))

/-- [glaze_joined::short::matrix_row]: loop 1:
    Source: 'glaze/joined/src/short.rs' -/
@[rust_loop]
def _root_.glaze_joined.short.matrix_row_loop1
  (iter : core.ops.range.Range Std.Usize) (s : mldsa.keccak.Stream)
  (w : Array Std.U32 257#usize) :
  Result (mldsa.keccak.Stream × (Array Std.U32 257#usize))
  := do
  loop
    (fun (iter1, s1, w1) => short.matrix_row_loop1.body iter1 s1 w1)
    (iter, s, w)

/-- [glaze_joined::short::matrix_row]: loop body 4:
    Source: 'glaze/joined/src/short.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.short.matrix_row_loop2_loop0.body
  (w : Array Std.U32 257#usize) (j : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (size : Array Std.U32 257#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    257#usize)) (Array Std.U32 257#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done size)
  | some i =>
    let i1 ← Array.index_usize size i
    let i2 ← Array.index_usize w i
    let i3 ← i2 >>> 1#i32
    let i4 ← Array.index_usize short.SIZES j
    let i5 ← lift (UScalar.cast_fromBool .U32 (i3 >= i4))
    let i6 ← lift (core.num.U32.wrapping_add i1 i5)
    let a ← Array.update size i i6
    ok (cont (iter1, a))

/-- [glaze_joined::short::matrix_row]: loop 4:
    Source: 'glaze/joined/src/short.rs' -/
@[rust_loop]
def _root_.glaze_joined.short.matrix_row_loop2_loop0
  (iter : core.ops.range.Range Std.Usize) (w : Array Std.U32 257#usize)
  (size : Array Std.U32 257#usize) (j : Std.Usize) :
  Result (Array Std.U32 257#usize)
  := do
  loop
    (fun (iter1, size1) => short.matrix_row_loop2_loop0.body w j iter1 size1)
    (iter, size)

/-- [glaze_joined::short::matrix_row]: loop body 3:
    Source: 'glaze/joined/src/short.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.short.matrix_row_loop2.body
  (w : Array Std.U32 257#usize) (iter : core.ops.range.Range Std.Usize)
  (size : Array Std.U32 257#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    257#usize)) (Array Std.U32 257#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done size)
  | some j =>
    let size1 ←
      short.matrix_row_loop2_loop0 { start := 0#usize, «end» := short.DIM } w
        size j
    ok (cont (iter1, size1))

/-- [glaze_joined::short::matrix_row]: loop 3:
    Source: 'glaze/joined/src/short.rs' -/
@[rust_loop]
def _root_.glaze_joined.short.matrix_row_loop2
  (iter : core.ops.range.Range Std.Usize) (w : Array Std.U32 257#usize)
  (size : Array Std.U32 257#usize) :
  Result (Array Std.U32 257#usize)
  := do
  loop
    (fun (iter1, size1) => short.matrix_row_loop2.body w iter1 size1)
    (iter, size)

/-- [glaze_joined::short::matrix_row]: loop body 5:
    Source: 'glaze/joined/src/short.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.short.matrix_row_loop3.body
  (w : Array Std.U32 257#usize) (size : Array Std.U32 257#usize)
  (iter : core.ops.range.Range Std.Usize) (out : Slice Std.I16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.I16))
    (Slice Std.I16))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Array.index_usize w i
    let i2 ← lift (i1 &&& 1#u32)
    let sign1 ← lift (core.num.U32.wrapping_sub 0#u32 i2)
    let i3 ← Array.index_usize size i
    let i4 ← lift (i3 ^^^ sign1)
    let i5 ← lift (core.num.U32.wrapping_sub i4 sign1)
    let i6 ← lift (UScalar.hcast .I16 i5)
    let s ← Slice.update out i i6
    ok (cont (iter1, s))

/-- [glaze_joined::short::matrix_row]: loop 5:
    Source: 'glaze/joined/src/short.rs' -/
@[rust_loop]
def _root_.glaze_joined.short.matrix_row_loop3
  (iter : core.ops.range.Range Std.Usize) (out : Slice Std.I16)
  (w : Array Std.U32 257#usize) (size : Array Std.U32 257#usize) :
  Result (Slice Std.I16)
  := do
  loop
    (fun (iter1, out1) => short.matrix_row_loop3.body w size iter1 out1)
    (iter, out)

/-- [glaze_joined::short::matrix_row]: loop body 7:
    Source: 'glaze/joined/src/short.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.short.matrix_row_loop4_loop0.body
  (w : Array Std.U32 257#usize) (j : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (size : Array Std.U32 257#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    257#usize)) (Array Std.U32 257#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done size)
  | some i =>
    let i1 ← Array.index_usize size i
    let i2 ← Array.index_usize w i
    let i3 ← i2 >>> 1#i32
    let i4 ← Array.index_usize short.SIZES j
    let i5 ← lift (UScalar.cast_fromBool .U32 (i3 >= i4))
    let i6 ← lift (core.num.U32.wrapping_add i1 i5)
    let a ← Array.update size i i6
    ok (cont (iter1, a))

/-- [glaze_joined::short::matrix_row]: loop 7:
    Source: 'glaze/joined/src/short.rs' -/
@[rust_loop]
def _root_.glaze_joined.short.matrix_row_loop4_loop0
  (iter : core.ops.range.Range Std.Usize) (w : Array Std.U32 257#usize)
  (size : Array Std.U32 257#usize) (j : Std.Usize) :
  Result (Array Std.U32 257#usize)
  := do
  loop
    (fun (iter1, size1) => short.matrix_row_loop4_loop0.body w j iter1 size1)
    (iter, size)

/-- [glaze_joined::short::matrix_row]: loop body 6:
    Source: 'glaze/joined/src/short.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.short.matrix_row_loop4.body
  (w : Array Std.U32 257#usize) (iter : core.ops.range.Range Std.Usize)
  (size : Array Std.U32 257#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    257#usize)) (Array Std.U32 257#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done size)
  | some j =>
    let size1 ←
      short.matrix_row_loop4_loop0 { start := 0#usize, «end» := short.DIM } w
        size j
    ok (cont (iter1, size1))

/-- [glaze_joined::short::matrix_row]: loop 6:
    Source: 'glaze/joined/src/short.rs' -/
@[rust_loop]
def _root_.glaze_joined.short.matrix_row_loop4
  (iter : core.ops.range.Range Std.Usize) (w : Array Std.U32 257#usize)
  (size : Array Std.U32 257#usize) :
  Result (Array Std.U32 257#usize)
  := do
  loop
    (fun (iter1, size1) => short.matrix_row_loop4.body w iter1 size1)
    (iter, size)

/-- [glaze_joined::short::matrix_row]: loop body 8:
    Source: 'glaze/joined/src/short.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.short.matrix_row_loop5.body
  (w : Array Std.U32 257#usize) (size : Array Std.U32 257#usize)
  (iter : core.ops.range.Range Std.Usize) (out : Slice Std.I16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.I16))
    (Slice Std.I16))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Array.index_usize w i
    let i2 ← lift (i1 &&& 1#u32)
    let sign1 ← lift (core.num.U32.wrapping_sub 0#u32 i2)
    let i3 ← Array.index_usize size i
    let i4 ← lift (i3 ^^^ sign1)
    let i5 ← lift (core.num.U32.wrapping_sub i4 sign1)
    let i6 ← lift (UScalar.hcast .I16 i5)
    let s ← Slice.update out i i6
    ok (cont (iter1, s))

/-- [glaze_joined::short::matrix_row]: loop 8:
    Source: 'glaze/joined/src/short.rs' -/
@[rust_loop]
def _root_.glaze_joined.short.matrix_row_loop5
  (iter : core.ops.range.Range Std.Usize) (out : Slice Std.I16)
  (w : Array Std.U32 257#usize) (size : Array Std.U32 257#usize) :
  Result (Slice Std.I16)
  := do
  loop
    (fun (iter1, out1) => short.matrix_row_loop5.body w size iter1 out1)
    (iter, out)

/-- [glaze_joined::short::matrix_row]:
    Source: 'glaze/joined/src/short.rs' -/
def _root_.glaze_joined.short.matrix_row
  (s : mldsa.keccak.Stream) (out : Slice Std.I16) :
  Result (mldsa.keccak.Stream × (Slice Std.I16))
  := do
  let w := Array.repeat 257#usize 0#u32
  let (s1, to_slice_mut_back) ← lift (Array.to_slice_mut w)
  let (s2, s3) ← short.words s s1
  let w1 := to_slice_mut_back s3
  let again ←
    short.matrix_row_loop0 { start := 0#usize, «end» := short.DIM } w1 false
  let b ← ct.open core.core.marker.CopyBool again
  if b
  then
    let (s4, w2) ←
      short.matrix_row_loop1 { start := 0#usize, «end» := short.DIM } s2 w1
    let size := Array.repeat 257#usize 0#u32
    let s5 ← lift (Array.to_slice short.SIZES)
    let i := Slice.len s5
    let i1 ← i - 1#usize
    let size1 ←
      short.matrix_row_loop2 { start := 0#usize, «end» := i1 } w2 size
    let out1 ←
      short.matrix_row_loop3 { start := 0#usize, «end» := short.DIM } out w2
        size1
    ok (s4, out1)
  else
    let size := Array.repeat 257#usize 0#u32
    let s4 ← lift (Array.to_slice short.SIZES)
    let i := Slice.len s4
    let i1 ← i - 1#usize
    let size1 ←
      short.matrix_row_loop4 { start := 0#usize, «end» := i1 } w1 size
    let out1 ←
      short.matrix_row_loop5 { start := 0#usize, «end» := short.DIM } out w1
        size1
    ok (s2, out1)

/-- [glaze_joined::short::matrix]: loop body 0:
    Source: 'glaze/joined/src/short.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.short.matrix_loop.body
  (iter : core.ops.range.Range Std.Usize) (s : mldsa.keccak.Stream)
  (g : alloc.vec.Vec Std.I16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mldsa.keccak.Stream ×
    (alloc.vec.Vec Std.I16)) ((alloc.vec.Vec Std.I16) × mldsa.keccak.Stream))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (g, s))
  | some j =>
    let i ← j * short.DIM
    let i1 ← j + 1#usize
    let i2 ← i1 * short.DIM
    let (s1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
        Std.I16) g { start := i, «end» := i2 }
    let (s2, s3) ← short.matrix_row s s1
    let g1 := index_mut_back s3
    ok (cont (iter1, s2, g1))

/-- [glaze_joined::short::matrix]: loop 0:
    Source: 'glaze/joined/src/short.rs' -/
@[rust_loop]
def _root_.glaze_joined.short.matrix_loop
  (iter : core.ops.range.Range Std.Usize) (s : mldsa.keccak.Stream)
  (g : alloc.vec.Vec Std.I16) :
  Result ((alloc.vec.Vec Std.I16) × mldsa.keccak.Stream)
  := do
  loop
    (fun (iter1, s1, g1) => short.matrix_loop.body iter1 s1 g1)
    (iter, s, g)

/-- [glaze_joined::short::matrix]:
    Source: 'glaze/joined/src/short.rs' -/
def _root_.glaze_joined.short.matrix
  (t : form.Test) (s : mldsa.keccak.Stream) :
  Result ((alloc.vec.Vec Std.I16) × mldsa.keccak.Stream)
  := do
  let i ← t.rows * short.DIM
  let g ← alloc.vec.from_elem core.clone.CloneI16 0#i16 i
  short.matrix_loop { start := 0#usize, «end» := t.rows } s g

/-- [glaze_joined::short::TRIALS]
    Source: 'glaze/joined/src/short.rs' -/
@[global_simps, irreducible]
def _root_.glaze_joined.short.TRIALS : Result Std.Usize := 1#usize <<< 12#i32

/-- [glaze_joined::short::bounded]:
    Source: 'glaze/joined/src/short.rs' -/
def _root_.glaze_joined.short.bounded (t : form.Test) (z : Slice Std.I64) : Result Bool := do
  let i ← short.squares z
  ok (i <= t.bound)

end glaze_joined
