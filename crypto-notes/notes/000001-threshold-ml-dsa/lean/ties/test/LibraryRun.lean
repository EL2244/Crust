import Aeneas
/-! lake env lean --run test/LibraryRun.lean FILE: runs models of Aeneas's library on the lines that library_cases.rs prints, and
compares each result. These are the calls that translations make and that no case of model-test makes. The case named wrong
is the control: the model of Vec::insert (issue 1288 of Aeneas), which no translation calls, must be seen to differ. -/
section
open Aeneas Aeneas.Std Result

def u (ty : UScalarTy) (n : Nat) : UScalar ty := ⟨BitVec.ofNat _ n⟩
def i (ty : IScalarTy) (n : Nat) : IScalar ty := ⟨BitVec.ofNat _ n⟩
def su {ty : UScalarTy} (x : UScalar ty) : String := toString x.val
def si {ty : IScalarTy} (x : IScalar ty) : String := toString x.val
def ou {ty : UScalarTy} (x : Option (UScalar ty)) : List String := [x.elim "none" su]
def oi {ty : IScalarTy} (x : Option (IScalar ty)) : List String := [x.elim "none" si]
def ub {ty : UScalarTy} (x : UScalar ty × Bool) : List String := [su x.1, toString x.2]
def so : Ordering → String | .lt => "-1" | .eq => "0" | .gt => "1"
def list (a b : Nat) : Slice U8 :=
  .from ((List.range (b % 6)).map fun k => u .U8 (a / 256 ^ k)) (by rw [List.length_map, List.length_range]; scalar_tac)
def each (l : List (Result String)) : Result (List String) := l.mapM id
def eq {T : Type} (e : core.cmp.PartialEq T T) (x y : T) : Result (List String) :=
  each [toString <$> e.eq x y, toString <$> e.ne x y]
def ord {T : Type} (o : core.cmp.Ord T) (s : T → String) (x y z : T) : Result (List String) := do
  let p := o.partialOrdInst
  let lo ← o.min y z
  let hi ← o.max y z
  each [so <$> o.cmp x y, (·.elim "none" so) <$> p.partial_cmp x y, toString <$> p.lt x y, toString <$> p.le x y,
    toString <$> p.gt x y, toString <$> p.ge x y, s <$> o.max x y, s <$> o.min x y, s <$> o.clamp x lo hi]
/-- The first n items of an iterator. -/
def first {I T : Type} (next : I → Result (Option T × I)) (s : T → String) : Nat → I → Result (List String)
  | 0, _ => ok []
  | n + 1, it => do
    let (o, it) ← next it
    match o with
    | none => ok []
    | some x => (s x :: ·) <$> first next s n it
/-- The range from a to b, last item first. -/
def back {T : Type} (st : core.iter.range.Step T) (s : T → String) (a b : T) : Result (List String) := do
  let ends := core.ops.range.Range.Insts.DoubleEndedIterator st
  let r ← core.iter.traits.iterator.Iterator.rev.trait_default (core.iter.traits.iterator.IteratorRange st) ends ⟨a, b⟩
  first (core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next ends) s 20 r

def answer (label : String) (a b c : Nat) : Result (List String) :=
  match label with
  | "checked_add_i64" => ok (oi (I64.checked_add (i .I64 a) (i .I64 b)))
  | "checked_mul_i64" => ok (oi (I64.checked_mul (i .I64 a) (i .I64 b)))
  | "checked_add_u32" => ok (ou (U32.checked_add (u .U32 a) (u .U32 b)))
  | "checked_add_usize" => ok (ou (Usize.checked_add (u .Usize a) (u .Usize b)))
  | "checked_mul_usize" => ok (ou (Usize.checked_mul (u .Usize a) (u .Usize b)))
  | "wrapping_add_isize" => ok [si (Isize.wrapping_add (i .Isize a) (i .Isize b))]
  | "wrapping_add_u8" => ok [su (U8.wrapping_add (u .U8 a) (u .U8 b))]
  | "wrapping_add_usize" => ok [su (Usize.wrapping_add (u .Usize a) (u .Usize b))]
  | "wrapping_add_i8" => ok [si (core.num.I8.wrapping_add (i .I8 a) (i .I8 b))]
  | "wrapping_sub_i8" => ok [si (core.num.I8.wrapping_sub (i .I8 a) (i .I8 b))]
  | "wrapping_shl_i32" => ok [si (core.num.I32.wrapping_shl (i .I32 a) (u .U32 b))]
  | "shared_add_usize" => do let x ← SharedUsize.Insts.CoreOpsArithAddUsizeUsize.add (u .Usize a) (u .Usize b); ok [su x]
  | "overflowing_add_u128" => ok (ub (core.num.U128.overflowing_add (u .U128 a) (u .U128 b)))
  | "overflowing_sub_u128" => ok (ub (core.num.U128.overflowing_sub (u .U128 a) (u .U128 b)))
  | "overflowing_add_u64" => ok (ub (core.num.U64.overflowing_add (u .U64 a) (u .U64 b)))
  | "overflowing_sub_u64" => ok (ub (core.num.U64.overflowing_sub (u .U64 a) (u .U64 b)))
  | "saturating_sub_u32" => ok [su (core.num.U32.saturating_sub (u .U32 a) (u .U32 b))]
  | "saturating_add_usize" => ok [su (core.num.Usize.saturating_add (u .Usize a) (u .Usize b))]
  | "leading_zeros_i128" => ok [su (core.num.I128.leading_zeros (i .I128 a))]
  | "leading_zeros_usize" => ok [su (core.num.Usize.leading_zeros (u .Usize a))]
  | "is_power_of_two" => do let x ← core.num.Usize.is_power_of_two (u .Usize a); ok [toString x]
  | "is_multiple_of_u16" => do let x ← core.num.U16.is_multiple_of (u .U16 a) (u .U16 (b % 65536 % 9)); ok [toString x]
  | "is_multiple_of_u32" => do let x ← core.num.U32.is_multiple_of (u .U32 a) (u .U32 (b % 2 ^ 32 % 9)); ok [toString x]
  | "to_be_bytes_u16" => ok ((core.num.U16.to_be_bytes (u .U16 a)).val.map su)
  | "to_be_bytes_u32" => ok ((core.num.U32.to_be_bytes (u .U32 a)).val.map su)
  | "from_be_bytes_u32" => ok [su (core.num.U32.from_be_bytes (core.num.U32.to_le_bytes (u .U32 a)))]
  | "from_be_bytes_u64" => ok [su (core.num.U64.from_be_bytes (core.num.U64.to_le_bytes (u .U64 a)))]
  | "to_be_bytes_u128" => ok ((core.num.U128.to_be_bytes (u .U128 a)).val.map su)
  | "from_be_bytes_u128" => ok [su (core.num.U128.from_be_bytes (core.num.U128.to_le_bytes (u .U128 a)))]
  | "from_be_bytes_u16" => ok [su (core.num.U16.from_be_bytes (core.num.U16.to_le_bytes (u .U16 a)))]
  | "clamp_usize" => do let x ← core.cmp.impls.OrdUsize.clamp (u .Usize a) (u .Usize b) (u .Usize c); ok [su x]
  | "cmp_isize" => ok [so (core.cmp.impls.OrdIsize.cmp (i .Isize a) (i .Isize b))]
  | "cmp_u32" => ok [so (core.cmp.impls.OrdU32.cmp (u .U32 a) (u .U32 b))]
  | "cmp_u8" => ok [so (core.cmp.impls.OrdU8.cmp (u .U8 a) (u .U8 b))]
  | "ord_i128" => ord core.cmp.OrdI128 si (i .I128 a) (i .I128 b) (i .I128 c)
  | "ord_i64" => ord core.cmp.OrdI64 si (i .I64 a) (i .I64 b) (i .I64 c)
  | "ord_i16" => ord core.cmp.OrdI16 si (i .I16 a) (i .I16 b) (i .I16 c)
  | "ord_u16" => ord core.cmp.OrdU16 su (u .U16 a) (u .U16 b) (u .U16 c)
  | "eq_i32" => eq core.cmp.PartialEqI32 (i .I32 a) (i .I32 b)
  | "eq_i64" => eq core.cmp.PartialEqI64 (i .I64 a) (i .I64 b)
  | "eq_u128" => eq core.cmp.PartialEqU128 (u .U128 a) (u .U128 b)
  | "eq_u16" => eq core.cmp.PartialEqU16 (u .U16 a) (u .U16 b)
  | "eq_usize" => eq core.cmp.PartialEqUsize (u .Usize a) (u .Usize b)
  | "from_records" => each [si <$> core.convert.FromI64I16.from (i .I16 a),
      su <$> core.convert.FromU64U16.from (u .U16 a),
      su <$> core.convert.FromU64U32.from (u .U32 a),
      su <$> core.convert.FromU64U8.from (u .U8 a),
      su <$> core.convert.FromUsizeU16.from (u .U16 a),
      su <$> core.convert.FromUsizeU8.from (u .U8 a),
      su <$> (core.convert.IntoFrom core.convert.FromU64U32).into (u .U32 b)]
  | "from_calls" => ok [si (core.convert.num.FromI128Bool.from (a % 2 == 1)), si (core.convert.num.FromI128I32.from (i .I32 a)), si (core.convert.num.FromI128I64.from (i .I64 a)), si (core.convert.num.FromI16Bool.from (b % 2 == 1)), si (core.convert.num.FromI32I16.from (i .I16 a)), si (core.convert.num.FromI64I32.from (i .I32 a)), su (core.convert.num.FromU128U16.from (u .U16 a))]
  | "signed_shl_not" => do let s ← i .I32 b % 70#i32; let x ← i .I64 a <<< s; ok [si x, si (~~~ i .I32 a)]
  | "range_i64" => first (core.iter.traits.iterator.IteratorRange core.iter.range.StepI64).next si 4 ⟨i .I64 a, i .I64 b⟩
  | "range_i128" => first (core.iter.traits.iterator.IteratorRange core.iter.range.StepI128).next si 4 ⟨i .I128 a, i .I128 b⟩
  | "rev_usize" => back core.iter.range.StepUsize su (u .Usize (a % 2 ^ 64 % 7)) (u .Usize (b % 2 ^ 64 % 9))
  | "rev_i32" => back core.iter.range.StepI32 si 0#i32 (i .I32 (b % 9))
  | "enumerate" => do
      let it := core.iter.traits.iterator.IteratorSliceIter U8
      let s ← core.slice.Slice.iter (list a b)
      let e ← core.iter.traits.iterator.Iterator.enumerate.trait_default it s
      (·.flatMap (·.splitOn ",")) <$> first (core.iter.traits.iterator.IteratorEnumerate it).next (fun x => su x.1 ++ "," ++ su x.2) 9 e
  | "fill" => do let s ← core.slice.Slice.fill core.clone.CloneU8 (list a b) (u .U8 c); ok (s.val.map su)
  | "index_mut" => do let (x, put) ← Slice.index_mut_usize (list a b) (u .Usize (c % 2 ^ 64 % 7)); ok ((put 77#u8).val.map su ++ [su x])
  | "swap_unwrap" => do let (x, y) := core.mem.swap (u .U8 a) (u .U8 b); let z ← core.option.Option.unwrap (if c % 2 == 1 then some x else none); ok [su x, su y, su z]
  | "vec_from_array" => do let v ← alloc.vec.FromVecArray.from (core.num.U32.to_le_bytes (u .U32 a)); ok (v.val.map su)
  | "wrong_insert" => do let v ← alloc.vec.Vec.insert (.from (list a b).val (list a b).property) 0#usize 77#u8; ok (v.val.map su)
  | _ => ok ["no such case"]
def shown (r : Result (List String)) : List String :=
  match r.match with | .ok v => v | .vis .. => ["panic"] | .div => ["div"]
end

def main (args : List String) : IO UInt32 := do
  let mut rows : List (String × Nat × Nat) := []
  for l in ← IO.FS.lines (args.headD "") do
    let w := (l.splitOn " ").filter (· ≠ "")
    let n (k : Nat) := (w.getD k "").toNat!
    let got := shown (answer (w.headD "") (n 1) (n 2) (n 3))
    if rows.head?.map (·.1) ≠ w.head? then rows := (w.headD "", 0, 0) :: rows
    rows := rows.modifyHead fun r => if got = w.drop 5 then (r.1, r.2.1 + 1, r.2.2) else (r.1, r.2.1, r.2.2 + 1)
  for r in rows.reverse do IO.println s!"{r.1} agree {r.2.1} differ {r.2.2}"
  let good := rows ≠ [] ∧ rows.all fun r => r.1.startsWith "wrong" == decide (0 < r.2.2)
  IO.println (if good then "pass" else "fail")
  return if good then 0 else 1
