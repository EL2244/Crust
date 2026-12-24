-- Written by code/translate.sh from the crate nilas-root. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.NilasRoot.Types
import Rust.NilasRoot.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace nilas_root

variable [X : Ext]

/-- [nilas_root::plain::RESERVED]
    Source: 'nilas-root/src/plain.rs' -/
@[global_simps, irreducible]
def _root_.nilas_root.plain.RESERVED : Array Std.U8 11#usize :=
  Array.make 11#usize [
    110#u8, 105#u8, 108#u8, 97#u8, 115#u8, 45#u8, 114#u8, 111#u8, 111#u8,
    116#u8, 47#u8
    ]

/-- [nilas_root::plain::reserved]:
    Source: 'nilas-root/src/plain.rs' -/
def _root_.nilas_root.plain.reserved (ctx : Slice Std.U8) : Result Bool := do
  let i := Slice.len ctx
  if i >= 11#usize
  then
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) ctx
        { «end» := 11#usize }
    let s1 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U8)) plain.RESERVED ()
    core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 s s1
  else ok false

/-- [nilas_root::free]:
    Source: 'nilas-root/src/lib.rs' -/
def free (ctx : Slice Std.U8) : Result Bool := do
  let b ← core.slice.Slice.is_empty ctx
  if b
  then ok false
  else
    let i := Slice.len ctx
    if i <= 255#usize
    then let b1 ← plain.reserved ctx
         ok (¬ b1)
    else ok false

/-- [nilas_root::x509::host_name]: loop body 0:
    Source: 'nilas-root/src/x509.rs' -/
@[rust_loop_body]
def _root_.nilas_root.x509.host_name_loop.body
  (note : Slice Std.U8) (iter : core.ops.range.Range Std.Usize) (good : Bool)
  (run : Std.I32) (number : Bool) (last : Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool × Std.I32 × Bool
    × Std.U8) (Bool × Bool × Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (good, number, last))
  | some i =>
    let x ← Slice.index_usize note i
    let digit ← if x >= 48#u8
                then ok (x <= 57#u8)
                else ok false
    if x = 46#u8
    then
      if good
      then
        if run > 0#i32
        then ok (cont (iter1, last != 45#u8, 0#i32, true, x))
        else ok (cont (iter1, false, 0#i32, true, x))
      else ok (cont (iter1, false, 0#i32, true, x))
    else
      let (digit1, good1) ←
        if good
        then
          if run < 63#i32
          then
            do
            let b : Bool ←
              if digit
              then ok true
              else
                if x >= 97#u8
                then
                  if x <= 122#u8
                  then ok true
                  else if x = 45#u8
                       then ok (run > 0#i32)
                       else ok false
                else if x = 45#u8
                     then ok (run > 0#i32)
                     else ok false
            ok (digit, b)
          else ok (digit, false)
        else ok (digit, false)
      let number1 : Bool ←
        if run = 0#i32
        then
          if digit1
          then ok true
          else if run > 0#i32
               then ok number
               else ok false
        else if run > 0#i32
             then ok number
             else ok false
      let run1 ← run + 1#i32
      ok (cont (iter1, good1, run1, number1, x))

/-- [nilas_root::x509::host_name]: loop 0:
    Source: 'nilas-root/src/x509.rs' -/
@[rust_loop]
def _root_.nilas_root.x509.host_name_loop
  (iter : core.ops.range.Range Std.Usize) (note : Slice Std.U8) (good : Bool)
  (run : Std.I32) (number : Bool) (last : Std.U8) :
  Result (Bool × Bool × Std.U8)
  := do
  loop
    (fun (iter1, good1, run1, number1, last1) => x509.host_name_loop.body note
      iter1 good1 run1 number1 last1)
    (iter, good, run, number, last)

/-- [nilas_root::x509::host_name]:
    Source: 'nilas-root/src/x509.rs' -/
def _root_.nilas_root.x509.host_name (note : Slice Std.U8) : Result Bool := do
  let i := Slice.len note
  let (good, number, last) ←
    x509.host_name_loop { start := 0#usize, «end» := i } note true 0#i32 true
      46#u8
  if good
  then if number
       then ok false
       else ok (last != 45#u8)
  else ok false

/-- [nilas_root::{nilas_root::Policy}::allows]:
    Source: 'nilas-root/src/lib.rs' -/
def _root_.nilas_root.Policy.allows
  (self : Policy) (terms : nilas.certificate.Terms) (now : Std.U64) :
  Result Bool
  := do
  let i ← core.cmp.Ord.max.trait_default core.cmp.OrdU64 terms.not_before now
  let i1 ← core.cmp.Ord.min.trait_default core.cmp.OrdU64 terms.not_before now
  let gap ← i - i1
  let n := alloc.vec.Vec.len terms.note
  let m := alloc.vec.Vec.len self.suffix
  let «open» : Bool ←
    if n = m
    then ok true
    else
      if m > 0#usize
      then
        do
        let i2 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8)
            self.suffix 0#usize
        if i2 = 46#u8
        then
          if n <= 253#usize
          then let s := alloc.vec.Vec.deref terms.note
               x509.host_name s
          else ok false
        else ok false
      else ok false
  if terms.not_before <= terms.not_after
  then
    let i2 ← terms.not_after - terms.not_before
    if i2 <= self.longest
    then
      if gap <= self.skew
      then
        if «open»
        then
          if n >= m
          then
            let i3 ← n - m
            let s ←
              alloc.vec.Vec.index
                (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)
                terms.note { start := i3 }
            let s1 := alloc.vec.Vec.deref self.suffix
            core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 s s1
          else ok false
        else ok false
      else ok false
    else ok false
  else ok false

/-- [nilas_root::{nilas_root::Approver}::new]:
    Source: 'nilas-root/src/lib.rs' -/
def _root_.nilas_root.Approver.new
  (list : Slice Std.U8) (policy : Policy) :
  Result (core.result.Result Approver nilas.Abort)
  := do
  let r ← nilas.list.List.decode list
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let b ← nilas.list.List.distinct val
    if b
    then ok (core.result.Result.Ok { list := val, policy })
    else ok (core.result.Result.Err nilas.Abort.Malformed)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      Approver (core.convert.FromSame nilas.Abort) residual

/-- [nilas_root::{nilas_root::Approver}::passed]:
    Source: 'nilas-root/src/lib.rs' -/
def _root_.nilas_root.Approver.passed
  (self : Approver) (certificate : Slice Std.U8) (now : Std.U64) :
  Result (core.result.Result nilas.certificate.Certified nilas.Abort)
  := do
  let r ← nilas.certificate.check self.list certificate
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let b ← Policy.allows self.policy val.terms now
    if b
    then ok (core.result.Result.Ok val)
    else ok (core.result.Result.Err nilas.Abort.Terms)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      nilas.certificate.Certified (core.convert.FromSame nilas.Abort) residual

/-- [nilas_root::plain::string]:
    Source: 'nilas-root/src/plain.rs' -/
def _root_.nilas_root.plain.string
  (key : nilas.certificate.Certified) : Result (alloc.vec.Vec Std.U8) := do
  let s ← lift (Array.to_slice key.list)
  let out ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
  let s1 := alloc.vec.Vec.deref key.pk
  let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s1
  let v ← nilas.certificate.Terms.encode key.terms
  let s2 := alloc.vec.Vec.deref v
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s2

/-- [nilas_root::{nilas_root::Approver}::plain]:
    Source: 'nilas-root/src/lib.rs' -/
def _root_.nilas_root.Approver.plain
  (self : Approver) (certificate : Slice Std.U8) (now : Std.U64) :
  Result (core.result.Result (alloc.vec.Vec Std.U8) nilas.Abort)
  := do
  let r ← Approver.passed self certificate now
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let v ← plain.string val
    ok (core.result.Result.Ok v)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (alloc.vec.Vec Std.U8) (core.convert.FromSame nilas.Abort) residual

/-- [nilas_root::x509::tlv]:
    Source: 'nilas-root/src/x509.rs' -/
def _root_.nilas_root.x509.tlv
  (tag : Std.U8) (value : Slice Std.U8) : Result (alloc.vec.Vec Std.U8) := do
  let n := Slice.len value
  let out ← alloc.vec.Vec.push (alloc.vec.Vec.new Std.U8) tag
  let out1 ←
    if n >= 256#usize
    then
      do
      let out2 ← alloc.vec.Vec.push out 130#u8
      let i ← n >>> 8#i32
      let i1 ← lift (UScalar.cast .U8 i)
      alloc.vec.Vec.push out2 i1
    else if n >= 128#usize
         then alloc.vec.Vec.push out 129#u8
         else ok out
  let i ← lift (UScalar.cast .U8 n)
  let out2 ← alloc.vec.Vec.push out1 i
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out2 value

/-- [nilas_root::x509::purpose]:
    Source: 'nilas-root/src/x509.rs' -/
def _root_.nilas_root.x509.purpose (arc : Std.U8) : Result (alloc.vec.Vec Std.U8) := do
  let s ←
    lift (Array.to_slice
      (Array.make 8#usize [ 43#u8, 6#u8, 1#u8, 5#u8, 5#u8, 7#u8, 3#u8, arc ]))
  x509.tlv 6#u8 s

/-- [nilas_root::x509::SEQUENCE]
    Source: 'nilas-root/src/x509.rs' -/
@[global_simps, irreducible] def _root_.nilas_root.x509.SEQUENCE : Std.U8 := 48#u8

/-- [nilas_root::x509::algorithm]:
    Source: 'nilas-root/src/x509.rs' -/
def _root_.nilas_root.x509.algorithm
  (set : mldsa.params.Set) : Result (alloc.vec.Vec Std.U8) := do
  let last ←
    match set with
    | mldsa.params.Set.MlDsa44 => ok 17#u8
    | mldsa.params.Set.MlDsa65 => ok 18#u8
    | mldsa.params.Set.MlDsa87 => ok 19#u8
  let s ←
    lift (Array.to_slice
      (Array.make 11#usize [
        6#u8, 9#u8, 96#u8, 134#u8, 72#u8, 1#u8, 101#u8, 3#u8, 4#u8, 3#u8, last
        ]))
  x509.tlv x509.SEQUENCE s

/-- [nilas_root::x509::pair]:
    Source: 'nilas-root/src/x509.rs' -/
def _root_.nilas_root.x509.pair
  (a : Slice Std.U8) (b : Slice Std.U8) : Result (alloc.vec.Vec Std.U8) := do
  let out ← alloc.slice.Slice.to_vec core.clone.CloneU8 a
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out b

/-- [nilas_root::x509::INTEGER]
    Source: 'nilas-root/src/x509.rs' -/
@[global_simps, irreducible] def _root_.nilas_root.x509.INTEGER : Std.U8 := 2#u8

/-- [nilas_root::x509::to_be_signed]:
    Source: 'nilas-root/src/x509.rs' -/
def _root_.nilas_root.x509.to_be_signed
  (root : x509.Anchor) (serial : Slice Std.U8) (dates : Slice Std.U8)
  (subject : Slice Std.U8) (key : Slice Std.U8) (more : Slice Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let s ←
    lift (Array.to_slice (Array.make 3#usize [ x509.INTEGER, 1#u8, 2#u8 ]))
  let out ← x509.tlv 160#u8 s
  let i ← Slice.index_usize serial 0#usize
  let i1 ← lift (i &&& 63#u8)
  let i2 ← lift (i1 ||| 64#u8)
  let s1 ← lift (Array.to_slice (Array.make 1#usize [ i2 ]))
  let s2 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      Std.U8) serial { start := 1#usize, «end» := 20#usize }
  let v ← x509.pair s1 s2
  let s3 := alloc.vec.Vec.deref v
  let v1 ← x509.tlv x509.INTEGER s3
  let s4 := alloc.vec.Vec.deref v1
  let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s4
  let v2 ← x509.algorithm root.set
  let s5 := alloc.vec.Vec.deref v2
  let out2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s5
  let s6 := alloc.vec.Vec.deref root.name
  let out3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out2 s6
  let v3 ← x509.tlv x509.SEQUENCE dates
  let s7 := alloc.vec.Vec.deref v3
  let out4 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out3 s7
  let out5 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out4 subject
  let v4 ← x509.tlv x509.SEQUENCE key
  let s8 := alloc.vec.Vec.deref v4
  let out6 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out5 s8
  let v5 ← x509.tlv x509.SEQUENCE more
  let s9 := alloc.vec.Vec.deref v5
  let v6 ← x509.tlv 163#u8 s9
  let s10 := alloc.vec.Vec.deref v6
  let out7 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out6 s10
  let s11 := alloc.vec.Vec.deref out7
  x509.tlv x509.SEQUENCE s11

/-- [nilas_root::x509::leap]:
    Source: 'nilas-root/src/x509.rs' -/
def _root_.nilas_root.x509.leap (year : Std.U64) : Result Bool := do
  let b ← core.num.U64.is_multiple_of year 4#u64
  if b
  then
    let b1 ← core.num.U64.is_multiple_of year 100#u64
    if b1
    then core.num.U64.is_multiple_of year 400#u64
    else ok true
  else ok false

/-- [nilas_root::x509::days_of_month]:
    Source: 'nilas-root/src/x509.rs' -/
def _root_.nilas_root.x509.days_of_month
  (year : Std.U64) (month : Std.U64) : Result Std.U64 := do
  if month = 2#u64
  then let b ← x509.leap year
       if b
       then ok 29#u64
       else ok 28#u64
  else
    if month = 4#u64
    then ok 30#u64
    else
      if month = 6#u64
      then ok 30#u64
      else
        if month = 9#u64
        then ok 30#u64
        else if month = 11#u64
             then ok 30#u64
             else ok 31#u64

/-- [nilas_root::x509::days_of_year]:
    Source: 'nilas-root/src/x509.rs' -/
def _root_.nilas_root.x509.days_of_year (year : Std.U64) : Result Std.U64 := do
  let b ← x509.leap year
  if b
  then ok 366#u64
  else ok 365#u64

/-- [nilas_root::x509::date]: loop body 0:
    Source: 'nilas-root/src/x509.rs' -/
@[rust_loop_body]
def _root_.nilas_root.x509.date_loop0.body
  (days : Std.U64) (counted : Std.U64) (year : Std.U64) :
  Result (ControlFlow (Std.U64 × Std.U64) (Std.U64 × Std.U64))
  := do
  let i ← x509.days_of_year year
  let i1 ← counted + i
  if i1 <= days
  then
    let i2 ← x509.days_of_year year
    let counted1 ← counted + i2
    let year1 ← year + 1#u64
    ok (cont (counted1, year1))
  else ok (done (counted, year))

/-- [nilas_root::x509::date]: loop 0:
    Source: 'nilas-root/src/x509.rs' -/
@[rust_loop]
def _root_.nilas_root.x509.date_loop0
  (days : Std.U64) (counted : Std.U64) (year : Std.U64) :
  Result (Std.U64 × Std.U64)
  := do
  loop
    (fun (counted1, year1) => x509.date_loop0.body days counted1 year1)
    (counted, year)

/-- [nilas_root::x509::date]: loop body 1:
    Source: 'nilas-root/src/x509.rs' -/
@[rust_loop_body]
def _root_.nilas_root.x509.date_loop1.body
  (days : Std.U64) (year : Std.U64) (counted : Std.U64) (month : Std.U64) :
  Result (ControlFlow (Std.U64 × Std.U64) (Std.U64 × Std.U64))
  := do
  let i ← x509.days_of_month year month
  let i1 ← counted + i
  if i1 <= days
  then
    let i2 ← x509.days_of_month year month
    let counted1 ← counted + i2
    let month1 ← month + 1#u64
    ok (cont (counted1, month1))
  else ok (done (counted, month))

/-- [nilas_root::x509::date]: loop 1:
    Source: 'nilas-root/src/x509.rs' -/
@[rust_loop]
def _root_.nilas_root.x509.date_loop1
  (days : Std.U64) (counted : Std.U64) (year : Std.U64) (month : Std.U64) :
  Result (Std.U64 × Std.U64)
  := do
  loop
    (fun (counted1, month1) => x509.date_loop1.body days year counted1 month1)
    (counted, month)

/-- [nilas_root::x509::date]:
    Source: 'nilas-root/src/x509.rs' -/
def _root_.nilas_root.x509.date (days : Std.U64) : Result (Std.U64 × Std.U64 × Std.U64) := do
  let (counted, year) ← x509.date_loop0 days 0#u64 1970#u64
  let (counted1, month) ← x509.date_loop1 days counted year 1#u64
  let i ← days - counted1
  let i1 ← i + 1#u64
  ok (year, month, i1)

/-- [nilas_root::x509::two_digits]:
    Source: 'nilas-root/src/x509.rs' -/
def _root_.nilas_root.x509.two_digits
  (out : alloc.vec.Vec Std.U8) (x : Std.U64) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i ← x / 10#u64
  let i1 ← lift (UScalar.cast .U8 i)
  let i2 ← 48#u8 + i1
  let out1 ← alloc.vec.Vec.push out i2
  let i3 ← x % 10#u64
  let i4 ← lift (UScalar.cast .U8 i3)
  let i5 ← 48#u8 + i4
  alloc.vec.Vec.push out1 i5

/-- [nilas_root::x509::time]:
    Source: 'nilas-root/src/x509.rs' -/
def _root_.nilas_root.x509.time (seconds : Std.U64) : Result (alloc.vec.Vec Std.U8) := do
  let i ← seconds / 86400#u64
  let (year, month, day) ← x509.date i
  let text ←
    if year >= 2050#u64
    then
      do
      let i1 ← year / 100#u64
      x509.two_digits (alloc.vec.Vec.new Std.U8) i1
    else ok (alloc.vec.Vec.new Std.U8)
  let i1 ← year % 100#u64
  let text1 ← x509.two_digits text i1
  let text2 ← x509.two_digits text1 month
  let text3 ← x509.two_digits text2 day
  let i2 ← seconds / 3600#u64
  let i3 ← i2 % 24#u64
  let text4 ← x509.two_digits text3 i3
  let i4 ← seconds / 60#u64
  let i5 ← i4 % 60#u64
  let text5 ← x509.two_digits text4 i5
  let i6 ← seconds % 60#u64
  let text6 ← x509.two_digits text5 i6
  let text7 ← alloc.vec.Vec.push text6 90#u8
  let i7 ← if year >= 2050#u64
           then ok 24#u8
           else ok 23#u8
  let s := alloc.vec.Vec.deref text7
  x509.tlv i7 s

/-- [nilas_root::x509::OCTET_STRING]
    Source: 'nilas-root/src/x509.rs' -/
@[global_simps, irreducible] def _root_.nilas_root.x509.OCTET_STRING : Std.U8 := 4#u8

/-- [nilas_root::x509::BOOLEAN]
    Source: 'nilas-root/src/x509.rs' -/
@[global_simps, irreducible] def _root_.nilas_root.x509.BOOLEAN : Std.U8 := 1#u8

/-- [nilas_root::x509::extension]:
    Source: 'nilas-root/src/x509.rs' -/
def _root_.nilas_root.x509.extension
  (arc : Std.U8) (critical : Bool) (value : Slice Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let s ← lift (Array.to_slice (Array.make 3#usize [ 85#u8, 29#u8, arc ]))
  let out ← x509.tlv 6#u8 s
  let out1 ←
    if critical
    then
      do
      let s1 ←
        lift (Array.to_slice
          (Array.make 3#usize [ x509.BOOLEAN, 1#u8, 255#u8 ]))
      alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s1
    else ok out
  let v ← x509.tlv x509.OCTET_STRING value
  let s1 := alloc.vec.Vec.deref v
  let out2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s1
  let s2 := alloc.vec.Vec.deref out2
  x509.tlv x509.SEQUENCE s2

/-- [nilas_root::x509::SET]
    Source: 'nilas-root/src/x509.rs' -/
@[global_simps, irreducible] def _root_.nilas_root.x509.SET : Std.U8 := 49#u8

/-- [nilas_root::x509::PRINTABLE_STRING]
    Source: 'nilas-root/src/x509.rs' -/
@[global_simps, irreducible] def _root_.nilas_root.x509.PRINTABLE_STRING : Std.U8 := 19#u8

/-- [nilas_root::x509::part]:
    Source: 'nilas-root/src/x509.rs' -/
def _root_.nilas_root.x509.part
  (arc : Std.U8) (text : Slice Std.U8) : Result (alloc.vec.Vec Std.U8) := do
  let s ←
    lift (Array.to_slice (Array.make 5#usize [ 6#u8, 3#u8, 85#u8, 4#u8, arc ]))
  let v ← x509.tlv x509.PRINTABLE_STRING text
  let s1 := alloc.vec.Vec.deref v
  let v1 ← x509.pair s s1
  let s2 := alloc.vec.Vec.deref v1
  let v2 ← x509.tlv x509.SEQUENCE s2
  let s3 := alloc.vec.Vec.deref v2
  x509.tlv x509.SET s3

/-- [nilas_root::x509::hex_digit]:
    Source: 'nilas-root/src/x509.rs' -/
def _root_.nilas_root.x509.hex_digit (x : Std.U8) : Result Std.U8 := do
  if x < 10#u8
  then 48#u8 + x
  else 87#u8 + x

/-- [nilas_root::x509::DN_QUALIFIER]
    Source: 'nilas-root/src/x509.rs' -/
@[global_simps, irreducible] def _root_.nilas_root.x509.DN_QUALIFIER : Std.U8 := 46#u8

/-- [nilas_root::x509::UNIT]
    Source: 'nilas-root/src/x509.rs' -/
@[global_simps, irreducible] def _root_.nilas_root.x509.UNIT : Std.U8 := 11#u8

/-- [nilas_root::x509::name]: loop body 0:
    Source: 'nilas-root/src/x509.rs' -/
@[rust_loop_body]
def _root_.nilas_root.x509.name_loop.body
  (data : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (digits : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done digits)
  | some i =>
    let i1 ← Slice.index_usize data i
    let i2 ← i1 >>> 4#i32
    let i3 ← x509.hex_digit i2
    let digits1 ← alloc.vec.Vec.push digits i3
    let i4 ← Slice.index_usize data i
    let i5 ← lift (i4 &&& 15#u8)
    let i6 ← x509.hex_digit i5
    let digits2 ← alloc.vec.Vec.push digits1 i6
    ok (cont (iter1, digits2))

/-- [nilas_root::x509::name]: loop 0:
    Source: 'nilas-root/src/x509.rs' -/
@[rust_loop]
def _root_.nilas_root.x509.name_loop
  (iter : core.ops.range.Range Std.Usize) (data : Slice Std.U8)
  (digits : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, digits1) => x509.name_loop.body data iter1 digits1)
    (iter, digits)

/-- [nilas_root::x509::name]:
    Source: 'nilas-root/src/x509.rs' -/
def _root_.nilas_root.x509.name
  (unit : Slice Std.U8) (data : Slice Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len data
  let digits ←
    x509.name_loop { start := 0#usize, «end» := i } data (alloc.vec.Vec.new
      Std.U8)
  let b ← core.slice.Slice.is_empty unit
  let first ←
    if b
    then ok (alloc.vec.Vec.new Std.U8)
    else x509.part x509.UNIT unit
  let s := alloc.vec.Vec.deref first
  let s1 := alloc.vec.Vec.deref digits
  let v ← x509.part x509.DN_QUALIFIER s1
  let s2 := alloc.vec.Vec.deref v
  let v1 ← x509.pair s s2
  let s3 := alloc.vec.Vec.deref v1
  x509.tlv x509.SEQUENCE s3

/-- [nilas_root::x509::BIT_STRING]
    Source: 'nilas-root/src/x509.rs' -/
@[global_simps, irreducible] def _root_.nilas_root.x509.BIT_STRING : Std.U8 := 3#u8

/-- [nilas_root::x509::bits]:
    Source: 'nilas-root/src/x509.rs' -/
def _root_.nilas_root.x509.bits (data : Slice Std.U8) : Result (alloc.vec.Vec Std.U8) := do
  let s ← lift (Array.to_slice (Array.make 1#usize [ 0#u8 ]))
  let v ← x509.pair s data
  let s1 := alloc.vec.Vec.deref v
  x509.tlv x509.BIT_STRING s1

/-- [nilas_root::x509::EXTENDED_USAGE]
    Source: 'nilas-root/src/x509.rs' -/
@[global_simps, irreducible] def _root_.nilas_root.x509.EXTENDED_USAGE : Std.U8 := 37#u8

/-- [nilas_root::x509::AUTHORITY_KEY_ID]
    Source: 'nilas-root/src/x509.rs' -/
@[global_simps, irreducible] def _root_.nilas_root.x509.AUTHORITY_KEY_ID : Std.U8 := 35#u8

/-- [nilas_root::x509::BASIC_CONSTRAINTS]
    Source: 'nilas-root/src/x509.rs' -/
@[global_simps, irreducible] def _root_.nilas_root.x509.BASIC_CONSTRAINTS : Std.U8 := 19#u8

/-- [nilas_root::x509::ALT_NAME]
    Source: 'nilas-root/src/x509.rs' -/
@[global_simps, irreducible] def _root_.nilas_root.x509.ALT_NAME : Std.U8 := 17#u8

/-- [nilas_root::x509::KEY_USAGE]
    Source: 'nilas-root/src/x509.rs' -/
@[global_simps, irreducible] def _root_.nilas_root.x509.KEY_USAGE : Std.U8 := 15#u8

/-- [nilas_root::x509::LAST]
    Source: 'nilas-root/src/x509.rs' -/
@[global_simps, irreducible] def _root_.nilas_root.x509.LAST : Std.U64 := 253402300799#u64

/-- [nilas_root::x509::SERIAL]
    Source: 'nilas-root/src/x509.rs' -/
@[global_simps, irreducible]
def _root_.nilas_root.x509.SERIAL : Array Std.U8 17#usize :=
  Array.make 17#usize [
    110#u8, 105#u8, 108#u8, 97#u8, 115#u8, 45#u8, 114#u8, 111#u8, 111#u8,
    116#u8, 47#u8, 115#u8, 101#u8, 114#u8, 105#u8, 97#u8, 108#u8
    ]

/-- [nilas_root::x509::write]:
    Source: 'nilas-root/src/x509.rs' -/
def _root_.nilas_root.x509.write
  (unit : Slice Std.U8) (root : x509.Anchor)
  (key : nilas.certificate.Certified) :
  Result (core.result.Result (alloc.vec.Vec Std.U8) nilas.Abort)
  := do
  if key.terms.not_before > key.terms.not_after
  then ok (core.result.Result.Err nilas.Abort.Terms)
  else
    if key.terms.not_after > x509.LAST
    then ok (core.result.Result.Err nilas.Abort.Terms)
    else
      let i := alloc.vec.Vec.len key.terms.note
      if i > 253#usize
      then ok (core.result.Result.Err nilas.Abort.Terms)
      else
        let b ← alloc.vec.Vec.is_empty Global key.terms.note
        if b
        then
          let i1 := alloc.vec.Vec.len key.pk
          let i2 ← mldsa.params.Set.pk_len mldsa.params.Set.MlDsa65
          if i1 != i2
          then ok (core.result.Result.Err nilas.Abort.Terms)
          else
            let s ←
              lift (Array.to_slice
                (Array.make 2#usize [ x509.SEQUENCE, 0#u8 ]))
            let more ← x509.extension x509.BASIC_CONSTRAINTS true s
            let s1 ←
              lift (Array.to_slice
                (Array.make 4#usize [ x509.BIT_STRING, 2#u8, 7#u8, 128#u8 ]))
            let v ← x509.extension x509.KEY_USAGE true s1
            let s2 := alloc.vec.Vec.deref v
            let more1 ←
              alloc.vec.Vec.extend_from_slice core.clone.CloneU8 more s2
            let b1 ← alloc.vec.Vec.is_empty Global key.terms.note
            let purposes ←
              if b1
              then x509.purpose 36#u8
              else
                do
                let v1 ← x509.purpose 1#u8
                let s3 := alloc.vec.Vec.deref v1
                let v2 ← x509.purpose 2#u8
                let s4 := alloc.vec.Vec.deref v2
                x509.pair s3 s4
            let s3 := alloc.vec.Vec.deref purposes
            let v1 ← x509.tlv x509.SEQUENCE s3
            let s4 := alloc.vec.Vec.deref v1
            let v2 ← x509.extension x509.EXTENDED_USAGE false s4
            let s5 := alloc.vec.Vec.deref v2
            let more2 ←
              alloc.vec.Vec.extend_from_slice core.clone.CloneU8 more1 s5
            let s6 ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
                Std.U8) root.digest { «end» := 20#usize }
            let v3 ← x509.tlv 128#u8 s6
            let s7 := alloc.vec.Vec.deref v3
            let v4 ← x509.tlv x509.SEQUENCE s7
            let s8 := alloc.vec.Vec.deref v4
            let v5 ← x509.extension x509.AUTHORITY_KEY_ID false s8
            let s9 := alloc.vec.Vec.deref v5
            let more3 ←
              alloc.vec.Vec.extend_from_slice core.clone.CloneU8 more2 s9
            let b2 ← alloc.vec.Vec.is_empty Global key.terms.note
            let more4 ←
              if b2
              then ok more3
              else
                do
                let s10 := alloc.vec.Vec.deref key.terms.note
                let v6 ← x509.tlv 130#u8 s10
                let s11 := alloc.vec.Vec.deref v6
                let v7 ← x509.tlv x509.SEQUENCE s11
                let s12 := alloc.vec.Vec.deref v7
                let v8 ← x509.extension x509.ALT_NAME false s12
                let s13 := alloc.vec.Vec.deref v8
                alloc.vec.Vec.extend_from_slice core.clone.CloneU8 more3 s13
            let v6 ← x509.algorithm mldsa.params.Set.MlDsa65
            let s10 := alloc.vec.Vec.deref v6
            let s11 := alloc.vec.Vec.deref key.pk
            let v7 ← x509.bits s11
            let s12 := alloc.vec.Vec.deref v7
            let info ← x509.pair s10 s12
            let v8 ← x509.time key.terms.not_before
            let s13 := alloc.vec.Vec.deref v8
            let v9 ← x509.time key.terms.not_after
            let s14 := alloc.vec.Vec.deref v9
            let dates ← x509.pair s13 s14
            let s15 ← lift (Array.to_slice x509.SERIAL)
            let v10 ← plain.string key
            let s16 := alloc.vec.Vec.deref v10
            let serial ← nilas.hash.g s15 s16 20#usize
            let s17 := alloc.vec.Vec.deref serial
            let s18 := alloc.vec.Vec.deref dates
            let s19 ← lift (Array.to_slice key.list)
            let v11 ← x509.name unit s19
            let s20 := alloc.vec.Vec.deref v11
            let s21 := alloc.vec.Vec.deref info
            let s22 := alloc.vec.Vec.deref more4
            let v12 ← x509.to_be_signed root s17 s18 s20 s21 s22
            ok (core.result.Result.Ok v12)
        else
          let s := alloc.vec.Vec.deref key.terms.note
          let b1 ← x509.host_name s
          if b1
          then
            let i1 := alloc.vec.Vec.len key.pk
            let i2 ← mldsa.params.Set.pk_len mldsa.params.Set.MlDsa65
            if i1 != i2
            then ok (core.result.Result.Err nilas.Abort.Terms)
            else
              let s1 ←
                lift (Array.to_slice
                  (Array.make 2#usize [ x509.SEQUENCE, 0#u8 ]))
              let more ← x509.extension x509.BASIC_CONSTRAINTS true s1
              let s2 ←
                lift (Array.to_slice
                  (Array.make 4#usize [ x509.BIT_STRING, 2#u8, 7#u8, 128#u8 ]))
              let v ← x509.extension x509.KEY_USAGE true s2
              let s3 := alloc.vec.Vec.deref v
              let more1 ←
                alloc.vec.Vec.extend_from_slice core.clone.CloneU8 more s3
              let b2 ← alloc.vec.Vec.is_empty Global key.terms.note
              let purposes ←
                if b2
                then x509.purpose 36#u8
                else
                  do
                  let v1 ← x509.purpose 1#u8
                  let s4 := alloc.vec.Vec.deref v1
                  let v2 ← x509.purpose 2#u8
                  let s5 := alloc.vec.Vec.deref v2
                  x509.pair s4 s5
              let s4 := alloc.vec.Vec.deref purposes
              let v1 ← x509.tlv x509.SEQUENCE s4
              let s5 := alloc.vec.Vec.deref v1
              let v2 ← x509.extension x509.EXTENDED_USAGE false s5
              let s6 := alloc.vec.Vec.deref v2
              let more2 ←
                alloc.vec.Vec.extend_from_slice core.clone.CloneU8 more1 s6
              let s7 ←
                alloc.vec.Vec.index
                  (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)
                  root.digest { «end» := 20#usize }
              let v3 ← x509.tlv 128#u8 s7
              let s8 := alloc.vec.Vec.deref v3
              let v4 ← x509.tlv x509.SEQUENCE s8
              let s9 := alloc.vec.Vec.deref v4
              let v5 ← x509.extension x509.AUTHORITY_KEY_ID false s9
              let s10 := alloc.vec.Vec.deref v5
              let more3 ←
                alloc.vec.Vec.extend_from_slice core.clone.CloneU8 more2 s10
              let b3 ← alloc.vec.Vec.is_empty Global key.terms.note
              let more4 ←
                if b3
                then ok more3
                else
                  do
                  let s11 := alloc.vec.Vec.deref key.terms.note
                  let v6 ← x509.tlv 130#u8 s11
                  let s12 := alloc.vec.Vec.deref v6
                  let v7 ← x509.tlv x509.SEQUENCE s12
                  let s13 := alloc.vec.Vec.deref v7
                  let v8 ← x509.extension x509.ALT_NAME false s13
                  let s14 := alloc.vec.Vec.deref v8
                  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 more3 s14
              let v6 ← x509.algorithm mldsa.params.Set.MlDsa65
              let s11 := alloc.vec.Vec.deref v6
              let s12 := alloc.vec.Vec.deref key.pk
              let v7 ← x509.bits s12
              let s13 := alloc.vec.Vec.deref v7
              let info ← x509.pair s11 s13
              let v8 ← x509.time key.terms.not_before
              let s14 := alloc.vec.Vec.deref v8
              let v9 ← x509.time key.terms.not_after
              let s15 := alloc.vec.Vec.deref v9
              let dates ← x509.pair s14 s15
              let s16 ← lift (Array.to_slice x509.SERIAL)
              let v10 ← plain.string key
              let s17 := alloc.vec.Vec.deref v10
              let serial ← nilas.hash.g s16 s17 20#usize
              let s18 := alloc.vec.Vec.deref serial
              let s19 := alloc.vec.Vec.deref dates
              let s20 ← lift (Array.to_slice key.list)
              let v11 ← x509.name unit s20
              let s21 := alloc.vec.Vec.deref v11
              let s22 := alloc.vec.Vec.deref info
              let s23 := alloc.vec.Vec.deref more4
              let v12 ← x509.to_be_signed root s18 s19 s21 s22 s23
              ok (core.result.Result.Ok v12)
          else ok (core.result.Result.Err nilas.Abort.Terms)

/-- [nilas_root::x509::string_in]:
    Source: 'nilas-root/src/x509.rs' -/
def _root_.nilas_root.x509.string_in
  (unit : Slice Std.U8) (root : x509.Anchor)
  (key : nilas.certificate.Certified) :
  Result (core.result.Result (alloc.vec.Vec Std.U8) nilas.Abort)
  := do
  let s := alloc.vec.Vec.deref key.pk
  let s1 := alloc.vec.Vec.deref root.key
  let b ← core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 s s1
  if b
  then ok (core.result.Result.Err nilas.Abort.Malformed)
  else x509.write unit root key

/-- [nilas_root::x509::string]:
    Source: 'nilas-root/src/x509.rs' -/
def _root_.nilas_root.x509.string
  (root : x509.Anchor) (key : nilas.certificate.Certified) :
  Result (core.result.Result (alloc.vec.Vec Std.U8) nilas.Abort)
  := do
  let s ← lift (Array.to_slice (Std.Array.empty Std.U8))
  x509.string_in s root key

/-- [nilas_root::{nilas_root::Approver}::x509]:
    Source: 'nilas-root/src/lib.rs' -/
def _root_.nilas_root.Approver.x509
  (self : Approver) (root : x509.Anchor) (certificate : Slice Std.U8)
  (now : Std.U64) :
  Result (core.result.Result (alloc.vec.Vec Std.U8) nilas.Abort)
  := do
  let r ← Approver.passed self certificate now
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val => x509.string root val
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (alloc.vec.Vec Std.U8) (core.convert.FromSame nilas.Abort) residual

/-- [nilas_root::plain::CONTEXT]
    Source: 'nilas-root/src/plain.rs' -/
@[global_simps, irreducible]
def _root_.nilas_root.plain.CONTEXT : Array Std.U8 22#usize :=
  Array.make 22#usize [
    110#u8, 105#u8, 108#u8, 97#u8, 115#u8, 45#u8, 114#u8, 111#u8, 111#u8,
    116#u8, 47#u8, 99#u8, 101#u8, 114#u8, 116#u8, 105#u8, 102#u8, 105#u8,
    99#u8, 97#u8, 116#u8, 101#u8
    ]

/-- [nilas_root::plain::FLURRY]
    Source: 'nilas-root/src/plain.rs' -/
@[global_simps, irreducible]
def _root_.nilas_root.plain.FLURRY : Array Std.U8 17#usize :=
  Array.make 17#usize [
    110#u8, 105#u8, 108#u8, 97#u8, 115#u8, 45#u8, 114#u8, 111#u8, 111#u8,
    116#u8, 47#u8, 102#u8, 108#u8, 117#u8, 114#u8, 114#u8, 121#u8
    ]

/-- [nilas_root::plain::RANGE_KEYS]
    Source: 'nilas-root/src/plain.rs' -/
@[global_simps, irreducible]
def _root_.nilas_root.plain.RANGE_KEYS : Array Std.U8 21#usize :=
  Array.make 21#usize [
    110#u8, 105#u8, 108#u8, 97#u8, 115#u8, 45#u8, 114#u8, 111#u8, 111#u8,
    116#u8, 47#u8, 114#u8, 97#u8, 110#u8, 103#u8, 101#u8, 45#u8, 107#u8,
    101#u8, 121#u8, 115#u8
    ]

/-- [nilas_root::plain::credential]:
    Source: 'nilas-root/src/plain.rs' -/
def _root_.nilas_root.plain.credential
  (string : Slice Std.U8) (signature : Slice Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let out ← alloc.slice.Slice.to_vec core.clone.CloneU8 string
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out signature

/-- [nilas_root::plain::check_under]:
    Source: 'nilas-root/src/plain.rs' -/
def _root_.nilas_root.plain.check_under
  (ctx : Slice Std.U8) (set : mldsa.params.Set) (root : Slice Std.U8)
  (credential : Slice Std.U8) :
  Result (core.result.Result nilas.certificate.Certified nilas.Abort)
  := do
  let b ← plain.reserved ctx
  if b
  then
    let i ← 64#usize + nilas.suite.PK_LEN
    let r ← nilas.certificate.Terms.decode credential i
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (terms, «end») := val
      let i1 ← 64#usize + nilas.suite.PK_LEN
      let s ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) credential
          { start := 64#usize, «end» := i1 }
      let pk ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
      let s1 := alloc.vec.Vec.deref pk
      let b1 ← core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 s1 root
      if b1
      then ok (core.result.Result.Err nilas.Abort.Malformed)
      else
        let s2 ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) credential
            { «end» }
        let s3 ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) credential
            { start := «end» }
        let b2 ← nilas.ext.verify set root ctx s2 s3
        if b2
        then
          let a ← nilas.commit.digest_from credential 0#usize
          ok (core.result.Result.Ok
            { list := a, signers := (alloc.vec.Vec.new Std.U8), pk, terms })
        else ok (core.result.Result.Err nilas.Abort.Vouch)
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        nilas.certificate.Certified (core.convert.FromSame nilas.Abort)
        residual
  else ok (core.result.Result.Err nilas.Abort.Malformed)

/-- [nilas_root::plain::check]:
    Source: 'nilas-root/src/plain.rs' -/
def _root_.nilas_root.plain.check
  (set : mldsa.params.Set) (root : Slice Std.U8) (credential : Slice Std.U8) :
  Result (core.result.Result nilas.certificate.Certified nilas.Abort)
  := do
  let s ← lift (Array.to_slice plain.CONTEXT)
  plain.check_under s set root credential

/-- [nilas_root::x509::ANCHOR]
    Source: 'nilas-root/src/x509.rs' -/
@[global_simps, irreducible]
def _root_.nilas_root.x509.ANCHOR : Array Std.U8 17#usize :=
  Array.make 17#usize [
    110#u8, 105#u8, 108#u8, 97#u8, 115#u8, 45#u8, 114#u8, 111#u8, 111#u8,
    116#u8, 47#u8, 97#u8, 110#u8, 99#u8, 104#u8, 111#u8, 114#u8
    ]

/-- [nilas_root::x509::SUBJECT_KEY_ID]
    Source: 'nilas-root/src/x509.rs' -/
@[global_simps, irreducible] def _root_.nilas_root.x509.SUBJECT_KEY_ID : Std.U8 := 14#u8

/-- [nilas_root::x509::{nilas_root::x509::Anchor}::new]:
    Source: 'nilas-root/src/x509.rs' -/
def _root_.nilas_root.x509.Anchor.new
  (set : mldsa.params.Set) (key : Slice Std.U8) :
  Result (core.result.Result x509.Anchor nilas.Abort)
  := do
  let i := Slice.len key
  let i1 ← mldsa.params.Set.pk_len set
  if i != i1
  then ok (core.result.Result.Err nilas.Abort.Malformed)
  else
    let s ← lift (Array.to_slice x509.ANCHOR)
    let digest ← nilas.hash.g s key 56#usize
    let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 key
    let s1 ← lift (Array.to_slice (Std.Array.empty Std.U8))
    let s2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
        digest { start := 40#usize, «end» := 56#usize }
    let v1 ← x509.name s1 s2
    ok (core.result.Result.Ok { set, key := v, «name» := v1, digest })

/-- [nilas_root::x509::certificate]:
    Source: 'nilas-root/src/x509.rs' -/
def _root_.nilas_root.x509.certificate
  (root : x509.Anchor) (string : Slice Std.U8) (signature : Slice Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let out ← alloc.slice.Slice.to_vec core.clone.CloneU8 string
  let v ← x509.algorithm root.set
  let s := alloc.vec.Vec.deref v
  let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
  let v1 ← x509.bits signature
  let s1 := alloc.vec.Vec.deref v1
  let out2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s1
  let s2 := alloc.vec.Vec.deref out2
  x509.tlv x509.SEQUENCE s2

/-- [nilas_root::x509::{nilas_root::x509::Anchor}::certificate]:
    Source: 'nilas-root/src/x509.rs' -/
def _root_.nilas_root.x509.Anchor.certificate
  (self : x509.Anchor) : Result (alloc.vec.Vec Std.U8) := do
  let s ←
    lift (Array.to_slice
      (Array.make 6#usize [
        x509.BOOLEAN, 1#u8, 255#u8, x509.INTEGER, 1#u8, 0#u8
        ]))
  let v ← x509.tlv x509.SEQUENCE s
  let s1 := alloc.vec.Vec.deref v
  let more ← x509.extension x509.BASIC_CONSTRAINTS true s1
  let s2 ←
    lift (Array.to_slice
      (Array.make 4#usize [ x509.BIT_STRING, 2#u8, 2#u8, 4#u8 ]))
  let v1 ← x509.extension x509.KEY_USAGE true s2
  let s3 := alloc.vec.Vec.deref v1
  let more1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 more s3
  let s4 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)
      self.digest { «end» := 20#usize }
  let v2 ← x509.tlv x509.OCTET_STRING s4
  let s5 := alloc.vec.Vec.deref v2
  let v3 ← x509.extension x509.SUBJECT_KEY_ID false s5
  let s6 := alloc.vec.Vec.deref v3
  let more2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 more1 s6
  let v4 ← x509.algorithm self.set
  let s7 := alloc.vec.Vec.deref v4
  let s8 := alloc.vec.Vec.deref self.key
  let v5 ← x509.bits s8
  let s9 := alloc.vec.Vec.deref v5
  let key ← x509.pair s7 s9
  let v6 ← x509.time 0#u64
  let s10 := alloc.vec.Vec.deref v6
  let v7 ← x509.time x509.LAST
  let s11 := alloc.vec.Vec.deref v7
  let dates ← x509.pair s10 s11
  let s12 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
      self.digest { start := 20#usize, «end» := 40#usize }
  let s13 := alloc.vec.Vec.deref dates
  let s14 := alloc.vec.Vec.deref self.name
  let s15 := alloc.vec.Vec.deref key
  let s16 := alloc.vec.Vec.deref more2
  let v8 ← x509.to_be_signed self s12 s13 s14 s15 s16
  let s17 := alloc.vec.Vec.deref v8
  let s18 ← lift (Array.to_slice (Std.Array.empty Std.U8))
  x509.certificate self s17 s18

/-- [nilas_root::x509::flurry_string]:
    Source: 'nilas-root/src/x509.rs' -/
def _root_.nilas_root.x509.flurry_string
  (root : x509.Anchor) (key : nilas.certificate.Certified) :
  Result (core.result.Result (alloc.vec.Vec Std.U8) nilas.Abort)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 6#usize [ 102#u8, 108#u8, 117#u8, 114#u8, 114#u8, 121#u8 ]))
  x509.string_in s root key

/-- [nilas_root::x509::range_keys_string]:
    Source: 'nilas-root/src/x509.rs' -/
def _root_.nilas_root.x509.range_keys_string
  (root : x509.Anchor) (key : nilas.certificate.Certified) :
  Result (core.result.Result (alloc.vec.Vec Std.U8) nilas.Abort)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 10#usize [
        114#u8, 97#u8, 110#u8, 103#u8, 101#u8, 45#u8, 107#u8, 101#u8, 121#u8,
        115#u8
        ]))
  x509.string_in s root key

end nilas_root
