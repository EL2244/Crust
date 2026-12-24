/-! A fast stand-in for the part of the Aeneas library that the core uses, so that whole protocol runs fit in minutes.
It tests the translation, not the library models; tools/models tests those. -/
namespace Aeneas.Std

inductive Error | assertionFailure | integerOverflow | divisionByZero | arrayOutOfBounds | maximumSizeExceeded | panic | undef
inductive Result (α : Type) | ok (a : α) | fail (e : Error)
instance : Inhabited (Result α) := ⟨.fail .panic⟩
@[always_inline] instance : Monad Result where
  pure := .ok
  bind x f := match x with | .ok a => f a | .fail e => .fail e
open Result Error
@[always_inline, inline] def lift (x : α) : Result α := ok x
@[always_inline, inline] def massert (p : Prop) [Decidable p] : Result Unit := if p then ok () else fail assertionFailure
@[always_inline, inline] def uncurry (f : α → β → γ) (p : α × β) : γ := f p.1 p.2
inductive ControlFlow (α β : Type) | cont (v : α) | done (v : β)
@[specialize] partial def loop (body : α → Result (ControlFlow α β)) (x : α) : Result β :=
  match body x with | ok (.cont x) => loop body x | ok (.done x) => ok x | fail e => fail e

inductive UScalarTy | Usize | U8 | U16 | U32 | U64
inductive IScalarTy | Isize | I8 | I16 | I32 | I64
@[always_inline, inline] def UScalarTy.bits : UScalarTy → UInt64 | .U8 => 8 | .U16 => 16 | .U32 => 32 | _ => 64
@[always_inline, inline] def IScalarTy.bits : IScalarTy → UInt64 | .I8 => 8 | .I16 => 16 | .I32 => 32 | _ => 64
@[always_inline, inline] def UScalarTy.max : UScalarTy → UInt64
  | .U8 => 0xff | .U16 => 0xffff | .U32 => 0xffffffff | _ => 0xffffffffffffffff
structure UScalar (ty : UScalarTy) where v : UInt64 deriving DecidableEq
structure IScalar (ty : IScalarTy) where v : Int64 deriving DecidableEq
structure U128 where v : Nat deriving DecidableEq
structure I128 where v : Int deriving DecidableEq
abbrev Usize := UScalar .Usize
abbrev U8 := UScalar .U8
abbrev U16 := UScalar .U16
abbrev U32 := UScalar .U32
abbrev U64 := UScalar .U64
abbrev Isize := IScalar .Isize
abbrev I8 := IScalar .I8
abbrev I16 := IScalar .I16
abbrev I32 := IScalar .I32
abbrev I64 := IScalar .I64
macro:max x:term:max noWs "#uscalar" : term => `(UScalar.mk $x)
macro:max x:term:max noWs "#u8" : term => `((UScalar.mk $x : U8))
macro:max x:term:max noWs "#u16" : term => `((UScalar.mk $x : U16))
macro:max x:term:max noWs "#u32" : term => `((UScalar.mk $x : U32))
macro:max x:term:max noWs "#u64" : term => `((UScalar.mk $x : U64))
macro:max x:term:max noWs "#usize" : term => `((UScalar.mk $x : Usize))
macro:max x:term:max noWs "#i8" : term => `((IScalar.mk $x : I8))
macro:max x:term:max noWs "#i16" : term => `((IScalar.mk $x : I16))
macro:max x:term:max noWs "#i32" : term => `((IScalar.mk $x : I32))
macro:max x:term:max noWs "#i64" : term => `((IScalar.mk $x : I64))
macro:max x:term:max noWs "#isize" : term => `((IScalar.mk $x : Isize))
macro:max x:term:max noWs "#u128" : term => `(U128.mk $x)
macro:max x:term:max noWs "#i128" : term => `(I128.mk $x)

/-- The low 64 bits (sign extended), and the exact value. -/
class Num (α : Type) where
  low : α → UInt64
  int : α → Int
  wide : Bool
@[always_inline] instance : Num (UScalar t) := ⟨(·.v), (·.v.toNat), false⟩
@[always_inline] instance : Num (IScalar t) := ⟨(·.v.toUInt64), (·.v.toInt), false⟩
@[always_inline] instance : Num U128 := ⟨(.ofNat ·.v), (·.v), true⟩
@[always_inline] instance : Num I128 := ⟨fun x => .ofNat (x.v % 2 ^ 64).toNat, (·.v), true⟩
@[always_inline, inline] def toU (t : UScalarTy) [Num α] (x : α) : UScalar t := ⟨Num.low x &&& t.max⟩
@[always_inline, inline] def wrapI (t : IScalarTy) (x : UInt64) : IScalar t :=
  ⟨(x <<< (64 - t.bits)).toInt64 >>> (64 - t.bits).toInt64⟩
@[always_inline, inline] def toI (t : IScalarTy) [Num α] (x : α) : IScalar t := wrapI t (Num.low x)
@[inline] def toU128 [Num α] (x : α) : U128 := ⟨(Num.int x % 2 ^ 128).toNat⟩
@[inline] def toI128 [Num α] (x : α) : I128 := ⟨(Num.int x).bmod (2 ^ 128)⟩
@[always_inline, inline] def UScalar.cast_fromBool (t : UScalarTy) (b : Bool) : UScalar t := ⟨if b then 1 else 0⟩
@[always_inline, inline] def IScalar.cast_fromBool (t : IScalarTy) (b : Bool) : IScalar t := ⟨if b then 1 else 0⟩
/-- A shift amount; 128 if it is negative or too large for any type. -/
@[always_inline, inline] def amt [Num α] (x : α) : UInt64 :=
  let s := Num.low x; if s < 128 && (!Num.wide α || Num.int x == s.toNat) then s else 128

@[always_inline, inline] def chkU (t : UScalarTy) (good : Bool) (r : UInt64) : Result (UScalar t) :=
  if good && r ≤ t.max then ok ⟨r⟩ else fail integerOverflow
@[always_inline, inline] def chkI (t : IScalarTy) (good : Bool) (r : Int64) : Result (IScalar t) :=
  if good && (wrapI t r.toUInt64).v == r then ok ⟨r⟩ else fail integerOverflow
@[inline] def chk128 (r : Nat) : Result U128 := if r < 2 ^ 128 then ok ⟨r⟩ else fail integerOverflow
@[inline] def chkI128 (r : Int) : Result I128 := if -2 ^ 127 ≤ r ∧ r < 2 ^ 127 then ok ⟨r⟩ else fail integerOverflow
class HNeg (α : Type) (β : outParam Type) where hNeg : α → β
prefix:75 "-." => HNeg.hNeg
section
variable {t : UScalarTy} {s : IScalarTy}
@[always_inline] instance : HAdd (UScalar t) (UScalar t) (Result (UScalar t)) := ⟨fun a b => let r := a.v + b.v; chkU t (r ≥ a.v) r⟩
@[always_inline] instance : HSub (UScalar t) (UScalar t) (Result (UScalar t)) := ⟨fun a b => chkU t (a.v ≥ b.v) (a.v - b.v)⟩
@[always_inline] instance : HMul (UScalar t) (UScalar t) (Result (UScalar t)) :=
  ⟨fun a b => chkU t ((a.v ||| b.v) >>> 32 == 0 || a.v == 0 || b.v ≤ 0xffffffffffffffff / a.v) (a.v * b.v)⟩
@[always_inline] instance : HDiv (UScalar t) (UScalar t) (Result (UScalar t)) := ⟨fun a b => chkU t (b.v != 0) (a.v / b.v)⟩
@[always_inline] instance : HMod (UScalar t) (UScalar t) (Result (UScalar t)) := ⟨fun a b => chkU t (b.v != 0) (a.v % b.v)⟩
@[always_inline] instance [Num β] : HShiftLeft (UScalar t) β (Result (UScalar t)) :=
  ⟨fun a b => chkU t (amt b < t.bits) ((a.v <<< amt b) &&& t.max)⟩
@[always_inline] instance [Num β] : HShiftRight (UScalar t) β (Result (UScalar t)) := ⟨fun a b => chkU t (amt b < t.bits) (a.v >>> amt b)⟩
@[always_inline] instance : HAnd (UScalar t) (UScalar t) (UScalar t) := ⟨fun a b => ⟨a.v &&& b.v⟩⟩
@[always_inline] instance : HOr (UScalar t) (UScalar t) (UScalar t) := ⟨fun a b => ⟨a.v ||| b.v⟩⟩
@[always_inline] instance : HXor (UScalar t) (UScalar t) (UScalar t) := ⟨fun a b => ⟨a.v ^^^ b.v⟩⟩
@[always_inline] instance : Complement (UScalar t) := ⟨fun a => ⟨a.v ^^^ t.max⟩⟩
@[always_inline] instance : HAdd (IScalar s) (IScalar s) (Result (IScalar s)) :=
  ⟨fun a b => let r := a.v + b.v; chkI s (((a.v ^^^ r) &&& (b.v ^^^ r)) ≥ 0) r⟩
@[always_inline] instance : HSub (IScalar s) (IScalar s) (Result (IScalar s)) :=
  ⟨fun a b => let r := a.v - b.v; chkI s (((a.v ^^^ b.v) &&& (a.v ^^^ r)) ≥ 0) r⟩
@[always_inline] instance : HMul (IScalar s) (IScalar s) (Result (IScalar s)) :=
  ⟨fun a b => let r := a.v * b.v; chkI s (r.toInt == a.v.toInt * b.v.toInt) r⟩
@[always_inline] instance : HDiv (IScalar s) (IScalar s) (Result (IScalar s)) :=
  ⟨fun a b => chkI s (b.v != 0 && (a.v != Int64.minValue || b.v != -1)) (a.v / b.v)⟩
@[always_inline] instance : HNeg (IScalar s) (Result (IScalar s)) := ⟨fun a => chkI s (a.v != Int64.minValue) (-a.v)⟩
@[always_inline] instance [Num β] : HShiftLeft (IScalar s) β (Result (IScalar s)) :=
  ⟨fun a b => chkI s (amt b < s.bits) (wrapI s (a.v.toUInt64 <<< amt b)).v⟩
@[always_inline] instance [Num β] : HShiftRight (IScalar s) β (Result (IScalar s)) :=
  ⟨fun a b => chkI s (amt b < s.bits) (a.v >>> (amt b).toInt64)⟩
@[always_inline] instance : HAnd (IScalar s) (IScalar s) (IScalar s) := ⟨fun a b => ⟨a.v &&& b.v⟩⟩
@[always_inline] instance : HOr (IScalar s) (IScalar s) (IScalar s) := ⟨fun a b => ⟨a.v ||| b.v⟩⟩
@[always_inline] instance : HXor (IScalar s) (IScalar s) (IScalar s) := ⟨fun a b => ⟨a.v ^^^ b.v⟩⟩
@[always_inline] instance : Complement (IScalar s) := ⟨fun a => ⟨~~~a.v⟩⟩
end
instance : HAdd U128 U128 (Result U128) := ⟨fun a b => chk128 (a.v + b.v)⟩
instance : HSub U128 U128 (Result U128) := ⟨fun a b => if b.v ≤ a.v then ok ⟨a.v - b.v⟩ else fail integerOverflow⟩
instance : HMul U128 U128 (Result U128) := ⟨fun a b => chk128 (a.v * b.v)⟩
instance : HDiv U128 U128 (Result U128) := ⟨fun a b => if b.v = 0 then fail divisionByZero else ok ⟨a.v / b.v⟩⟩
instance : HMod U128 U128 (Result U128) := ⟨fun a b => if b.v = 0 then fail divisionByZero else ok ⟨a.v % b.v⟩⟩
instance [Num β] : HShiftLeft U128 β (Result U128) :=
  ⟨fun a b => if amt b < 128 then ok ⟨(a.v <<< (amt b).toNat) % 2 ^ 128⟩ else fail integerOverflow⟩
instance [Num β] : HShiftRight U128 β (Result U128) :=
  ⟨fun a b => if amt b < 128 then ok ⟨a.v >>> (amt b).toNat⟩ else fail integerOverflow⟩
instance : HAnd U128 U128 U128 := ⟨fun a b => ⟨a.v &&& b.v⟩⟩
instance : HOr U128 U128 U128 := ⟨fun a b => ⟨a.v ||| b.v⟩⟩
instance : HXor U128 U128 U128 := ⟨fun a b => ⟨a.v ^^^ b.v⟩⟩
instance : Complement U128 := ⟨fun a => ⟨2 ^ 128 - 1 - a.v⟩⟩
instance : HAdd I128 I128 (Result I128) := ⟨fun a b => chkI128 (a.v + b.v)⟩
instance : HSub I128 I128 (Result I128) := ⟨fun a b => chkI128 (a.v - b.v)⟩
instance : HMul I128 I128 (Result I128) := ⟨fun a b => chkI128 (a.v * b.v)⟩
instance : HNeg I128 (Result I128) := ⟨fun a => chkI128 (-a.v)⟩
instance [Num β] : HShiftRight I128 β (Result I128) :=
  ⟨fun a b => if amt b < 128 then ok ⟨a.v >>> (amt b).toNat⟩ else fail integerOverflow⟩
@[always_inline] instance {t} : LT (UScalar t) := ⟨fun a b => a.v < b.v⟩
@[always_inline] instance {t} : LE (UScalar t) := ⟨fun a b => a.v ≤ b.v⟩
@[always_inline] instance {t} (a b : UScalar t) : Decidable (a < b) := inferInstanceAs (Decidable (a.v < b.v))
@[always_inline] instance {t} (a b : UScalar t) : Decidable (a ≤ b) := inferInstanceAs (Decidable (a.v ≤ b.v))
@[always_inline] instance {t} : LT (IScalar t) := ⟨fun a b => a.v < b.v⟩
@[always_inline] instance {t} : LE (IScalar t) := ⟨fun a b => a.v ≤ b.v⟩
@[always_inline] instance {t} (a b : IScalar t) : Decidable (a < b) := inferInstanceAs (Decidable (a.v < b.v))
@[always_inline] instance {t} (a b : IScalar t) : Decidable (a ≤ b) := inferInstanceAs (Decidable (a.v ≤ b.v))
@[always_inline] instance  : LT (U128) := ⟨fun a b => a.v < b.v⟩
@[always_inline] instance  : LE (U128) := ⟨fun a b => a.v ≤ b.v⟩
@[always_inline] instance  (a b : U128) : Decidable (a < b) := inferInstanceAs (Decidable (a.v < b.v))
@[always_inline] instance  (a b : U128) : Decidable (a ≤ b) := inferInstanceAs (Decidable (a.v ≤ b.v))
@[always_inline] instance  : LT (I128) := ⟨fun a b => a.v < b.v⟩
@[always_inline] instance  : LE (I128) := ⟨fun a b => a.v ≤ b.v⟩
@[always_inline] instance  (a b : I128) : Decidable (a < b) := inferInstanceAs (Decidable (a.v < b.v))
@[always_inline] instance  (a b : I128) : Decidable (a ≤ b) := inferInstanceAs (Decidable (a.v ≤ b.v))
@[always_inline, inline] def core.num.U8.wrapping_add (a b : U8) : U8 := ⟨(a.v + b.v) &&& UScalarTy.max .U8⟩
@[always_inline, inline] def core.num.U8.wrapping_sub (a b : U8) : U8 := ⟨(a.v - b.v) &&& UScalarTy.max .U8⟩
@[always_inline, inline] def core.num.U8.wrapping_mul (a b : U8) : U8 := ⟨(a.v * b.v) &&& UScalarTy.max .U8⟩
def core.num.U8.MAX : U8 := ⟨UScalarTy.max .U8⟩
@[always_inline, inline] def core.num.U16.wrapping_add (a b : U16) : U16 := ⟨(a.v + b.v) &&& UScalarTy.max .U16⟩
@[always_inline, inline] def core.num.U16.wrapping_sub (a b : U16) : U16 := ⟨(a.v - b.v) &&& UScalarTy.max .U16⟩
@[always_inline, inline] def core.num.U16.wrapping_mul (a b : U16) : U16 := ⟨(a.v * b.v) &&& UScalarTy.max .U16⟩
def core.num.U16.MAX : U16 := ⟨UScalarTy.max .U16⟩
@[always_inline, inline] def core.num.U32.wrapping_add (a b : U32) : U32 := ⟨(a.v + b.v) &&& UScalarTy.max .U32⟩
@[always_inline, inline] def core.num.U32.wrapping_sub (a b : U32) : U32 := ⟨(a.v - b.v) &&& UScalarTy.max .U32⟩
@[always_inline, inline] def core.num.U32.wrapping_mul (a b : U32) : U32 := ⟨(a.v * b.v) &&& UScalarTy.max .U32⟩
def core.num.U32.MAX : U32 := ⟨UScalarTy.max .U32⟩
@[always_inline, inline] def core.num.U64.wrapping_add (a b : U64) : U64 := ⟨(a.v + b.v) &&& UScalarTy.max .U64⟩
@[always_inline, inline] def core.num.U64.wrapping_sub (a b : U64) : U64 := ⟨(a.v - b.v) &&& UScalarTy.max .U64⟩
@[always_inline, inline] def core.num.U64.wrapping_mul (a b : U64) : U64 := ⟨(a.v * b.v) &&& UScalarTy.max .U64⟩
def core.num.U64.MAX : U64 := ⟨UScalarTy.max .U64⟩
@[always_inline, inline] def core.num.Usize.wrapping_add (a b : Usize) : Usize := ⟨(a.v + b.v) &&& UScalarTy.max .Usize⟩
@[always_inline, inline] def core.num.Usize.wrapping_sub (a b : Usize) : Usize := ⟨(a.v - b.v) &&& UScalarTy.max .Usize⟩
@[always_inline, inline] def core.num.Usize.wrapping_mul (a b : Usize) : Usize := ⟨(a.v * b.v) &&& UScalarTy.max .Usize⟩
def core.num.Usize.MAX : Usize := ⟨UScalarTy.max .Usize⟩
@[always_inline, inline] def core.num.I32.wrapping_add (a b : I32) : I32 := wrapI _ (a.v + b.v).toUInt64
@[always_inline, inline] def core.num.I32.wrapping_sub (a b : I32) : I32 := wrapI _ (a.v - b.v).toUInt64
@[always_inline, inline] def core.num.I32.wrapping_mul (a b : I32) : I32 := wrapI _ (a.v * b.v).toUInt64
@[always_inline, inline] def core.num.I64.wrapping_add (a b : I64) : I64 := wrapI _ (a.v + b.v).toUInt64
@[always_inline, inline] def core.num.I64.wrapping_sub (a b : I64) : I64 := wrapI _ (a.v - b.v).toUInt64
@[always_inline, inline] def core.num.I64.wrapping_mul (a b : I64) : I64 := wrapI _ (a.v * b.v).toUInt64
def core.num.U128.wrapping_add (a b : U128) : U128 := ⟨(a.v + b.v) % 2 ^ 128⟩
def core.num.U128.wrapping_sub (a b : U128) : U128 := ⟨(a.v + 2 ^ 128 - b.v) % 2 ^ 128⟩
def core.num.U128.wrapping_mul (a b : U128) : U128 := ⟨(a.v * b.v) % 2 ^ 128⟩
@[always_inline, inline] def core.num.U64.rotate_left (a : U64) (s : U32) : U64 := ⟨(a.v <<< s.v) ||| (a.v >>> (64 - s.v % 64))⟩
@[always_inline, inline] def core.num.U64.rotate_right (a : U64) (s : U32) : U64 := ⟨(a.v >>> s.v) ||| (a.v <<< (64 - s.v % 64))⟩

structure core.clone.Clone (Self : Type) where
  clone : Self → Result Self
  clone_from : Self → Self → Result Self := fun _ => clone
structure core.marker.Copy (Self : Type) where cloneInst : core.clone.Clone Self
structure core.marker.StructuralPartialEq (Self : Type)
structure core.cmp.PartialEq (Self Rhs : Type) where
  eq : Self → Rhs → Result Bool
  ne : Self → Rhs → Result Bool := fun a b => do ok (not (← eq a b))
structure core.cmp.Eq (Self : Type) where
  partialEqInst : core.cmp.PartialEq Self Self
  assert_fields_are_eq (_ : Self) : Result Unit := ok ()
def BuiltinClone (Self : Type) : core.clone.Clone Self := { clone := ok }
def core.clone.CloneU8 := BuiltinClone U8
def core.marker.CopyU8 : core.marker.Copy U8 := ⟨BuiltinClone _⟩
def core.clone.CloneU16 := BuiltinClone U16
def core.marker.CopyU16 : core.marker.Copy U16 := ⟨BuiltinClone _⟩
def core.clone.CloneU32 := BuiltinClone U32
def core.marker.CopyU32 : core.marker.Copy U32 := ⟨BuiltinClone _⟩
def core.clone.CloneU64 := BuiltinClone U64
def core.marker.CopyU64 : core.marker.Copy U64 := ⟨BuiltinClone _⟩
def core.clone.CloneU128 := BuiltinClone U128
def core.marker.CopyU128 : core.marker.Copy U128 := ⟨BuiltinClone _⟩
def core.clone.CloneUsize := BuiltinClone Usize
def core.marker.CopyUsize : core.marker.Copy Usize := ⟨BuiltinClone _⟩
def core.clone.CloneI8 := BuiltinClone I8
def core.marker.CopyI8 : core.marker.Copy I8 := ⟨BuiltinClone _⟩
def core.clone.CloneI16 := BuiltinClone I16
def core.marker.CopyI16 : core.marker.Copy I16 := ⟨BuiltinClone _⟩
def core.clone.CloneI32 := BuiltinClone I32
def core.marker.CopyI32 : core.marker.Copy I32 := ⟨BuiltinClone _⟩
def core.clone.CloneI64 := BuiltinClone I64
def core.marker.CopyI64 : core.marker.Copy I64 := ⟨BuiltinClone _⟩
def core.clone.CloneI128 := BuiltinClone I128
def core.marker.CopyI128 : core.marker.Copy I128 := ⟨BuiltinClone _⟩
def core.clone.CloneBool := BuiltinClone Bool
inductive core.result.Result (T E : Type) | Ok : T → core.result.Result T E | Err : E → core.result.Result T E
def core.result.Result.is_ok : core.result.Result T E → Std.Result Bool | .Ok _ => ok true | .Err _ => ok false
def core.fmt.Error := Unit
def core.fmt.Formatter := Unit
structure core.fmt.Debug (T : Type) where
  fmt : T → core.fmt.Formatter → Result (core.result.Result Unit core.fmt.Error × core.fmt.Formatter)
structure core.fmt.Display (T : Type) where
  fmt : T → core.fmt.Formatter → Result (core.result.Result Unit core.fmt.Error × core.fmt.Formatter)
structure core.error.Error (T : Type) where
  fmtDebugInst : core.fmt.Debug T
  fmtDisplayInst : core.fmt.Display T
def core.fmt.Formatter.write_str (f : core.fmt.Formatter) (_ : String) :
  Result (core.result.Result Unit core.fmt.Error × core.fmt.Formatter) := ok (.Ok (), f)

structure Slice (α : Type) where a : _root_.Array α
structure Array (α : Type) (n : Usize) where a : _root_.Array α
structure alloc.vec.Vec (α : Type) where a : _root_.Array α
@[always_inline, inline] def get (a : _root_.Array α) (i : Usize) : Result α :=
  if h : i.v.toNat < a.size then ok a[i.v.toNat] else fail arrayOutOfBounds
@[always_inline, inline] def put (a : _root_.Array α) (i : Usize) (x : α) : Result (_root_.Array α) :=
  if h : i.v.toNat < a.size then ok (a.set i.v.toNat x) else fail arrayOutOfBounds
@[always_inline, inline] unsafe def takeImpl (a : _root_.Array α) (i : Usize) : Result (α × (α → _root_.Array α)) :=
  if h : i.v.toNat < a.size then
    let (x, a) := a.swapAt i.v.toNat (unsafeCast ())
    ok (x, fun y => a.setIfInBounds i.v.toNat y)
  else fail arrayOutOfBounds
/-- Moves the element out, so that it can be changed in place. -/
@[implemented_by takeImpl] def take (a : _root_.Array α) (i : Usize) : Result (α × (α → _root_.Array α)) := fail panic
@[inline] def sub (a : _root_.Array α) (i j : Nat) : Result (Slice α) :=
  if i ≤ j ∧ j ≤ a.size then ok ⟨if i = 0 ∧ j = a.size then a else a.extract i j⟩ else fail panic
@[inline] def subMut (a : _root_.Array α) (i j : Nat) : Result (Slice α × (Slice α → Slice α)) :=
  if i = 0 ∧ j = a.size then ok (⟨a⟩, id)
  else if i ≤ j ∧ j ≤ a.size then
    ok (⟨a.extract i j⟩, fun s => ⟨s.a.size.fold (fun k _ a => a.setIfInBounds (i + k) s.a[k]) a⟩)
  else fail panic
@[always_inline, inline] def len (a : _root_.Array α) : Usize := ⟨.ofNat a.size⟩
@[always_inline, inline] def Slice.index_usize  (v : Slice α) (i : Usize) : Result α := get v.a i
@[always_inline, inline] def Slice.update  (v : Slice α) (i : Usize) (x : α) : Result (Slice α) := do ok ⟨← put v.a i x⟩
@[always_inline, inline] def Slice.index_mut_usize  (v : Slice α) (i : Usize) : Result (α × (α → Slice α)) := do
  let (x, b) ← take v.a i
  ok (x, fun y => ⟨b y⟩)
@[always_inline, inline] def Array.index_usize {n} (v : Array α n) (i : Usize) : Result α := get v.a i
@[always_inline, inline] def Array.update {n} (v : Array α n) (i : Usize) (x : α) : Result (Array α n) := do ok ⟨← put v.a i x⟩
@[always_inline, inline] def Array.index_mut_usize {n} (v : Array α n) (i : Usize) : Result (α × (α → Array α n)) := do
  let (x, b) ← take v.a i
  ok (x, fun y => ⟨b y⟩)
@[always_inline, inline] def Slice.len (v : Slice α) : Usize := Std.len v.a
@[always_inline, inline] def Array.make (n : Usize) (l : List α) : Array α n := ⟨l.toArray⟩
def Array.empty (α : Type) : Array α 0#usize := ⟨#[]⟩
@[inline] def Array.repeat (n : Usize) (x : α) : Array α n := ⟨.replicate n.v.toNat x⟩
@[always_inline, inline] def Array.to_slice {n} (v : Array α n) : Slice α := ⟨v.a⟩
@[always_inline, inline] def Array.to_slice_mut {n} (v : Array α n) : Slice α × (Slice α → Array α n) := (⟨v.a⟩, fun s => ⟨s.a⟩)
def core.clone.impls.CloneU8.clone (x : U8) : U8 := x
def core.array.CloneArray.clone {n} (_ : core.clone.Clone α) (a : Array α n) : Result (Array α n) := ok a
def core.clone.CloneArray (n : Usize) (_ : core.clone.Clone α) := BuiltinClone (Array α n)
def core.clone.CloneallocvecVec (_ : core.clone.Clone α) := BuiltinClone (alloc.vec.Vec α)
def Array.Insts.CoreMarkerCopy (n : Usize) (_ : core.marker.Copy α) : core.marker.Copy (Array α n) := ⟨BuiltinClone _⟩

structure core.ops.range.Range (Idx : Type) where (start «end» : Idx)
structure core.ops.range.RangeTo (Idx : Type) where «end» : Idx
structure core.ops.range.RangeFrom (Idx : Type) where start : Idx
@[reducible] def core.ops.range.RangeFull := Unit
structure core.slice.index.SliceIndex (Self T Output : Type) where
  index : Self → T → Result Output
  index_mut : Self → T → Result (Output × (Output → T))
open core.ops.range core.slice.index
@[always_inline, inline] def core.slice.index.SliceIndexUsizeSlice (T : Type) : SliceIndex Usize (Slice T) T :=
  ⟨fun i s => s.index_usize i, fun i s => s.index_mut_usize i⟩
@[always_inline, inline] def core.slice.index.SliceIndexRangeUsizeSlice (T : Type) : SliceIndex (Range Usize) (Slice T) (Slice T) :=
  ⟨fun r s => sub s.a r.start.v.toNat r.end.v.toNat, fun r s => subMut s.a r.start.v.toNat r.end.v.toNat⟩
@[always_inline, inline] def core.slice.index.SliceIndexRangeToUsizeSlice (T : Type) : SliceIndex (RangeTo Usize) (Slice T) (Slice T) :=
  ⟨fun r s => sub s.a 0 r.end.v.toNat, fun r s => subMut s.a 0 r.end.v.toNat⟩
@[always_inline, inline] def core.slice.index.SliceIndexRangeFromUsizeSlice (T : Type) : SliceIndex (RangeFrom Usize) (Slice T) (Slice T) :=
  ⟨fun r s => sub s.a r.start.v.toNat s.a.size, fun r s => subMut s.a r.start.v.toNat s.a.size⟩
@[always_inline, inline] def core.slice.index.SliceIndexRangeFullSlice (T : Type) : SliceIndex RangeFull (Slice T) (Slice T) :=
  ⟨fun _ s => ok s, fun _ s => ok (s, id)⟩
@[always_inline, inline] def core.slice.index.Slice.index (c : SliceIndex I (Slice T) O) (s : Slice T) (i : I) := c.index i s
@[always_inline, inline] def core.slice.index.Slice.index_mut (c : SliceIndex I (Slice T) O) (s : Slice T) (i : I) := c.index_mut i s
@[always_inline, inline] def core.ops.index.IndexSlice (c : SliceIndex I (Slice T) O) := c
@[always_inline, inline] def core.ops.index.IndexMutSlice (c : SliceIndex I (Slice T) O) := c
@[always_inline, inline] def core.array.Array.index {n} (c : SliceIndex I (Slice T) O) (a : Array T n) (i : I) := c.index i ⟨a.a⟩
@[always_inline, inline] def core.array.Array.index_mut {n} (c : SliceIndex I (Slice T) O) (a : Array T n) (i : I) :
    Result (O × (O → Array T n)) := do
  let (x, b) ← c.index_mut i ⟨a.a⟩
  ok (x, fun y => ⟨(b y).a⟩)
def core.slice.Slice.split_at (s : Slice T) (n : Usize) : Result (Slice T × Slice T) := do
  ok (← sub s.a 0 n.v.toNat, ← sub s.a n.v.toNat s.a.size)
@[inline] def core.slice.Slice.split_at_mut (s : Slice T) (n : Usize) : Result ((Slice T × Slice T) × (Slice T × Slice T → Slice T)) := do
  ok (← core.slice.Slice.split_at s n, fun (a, b) => ⟨a.a ++ b.a⟩)
def core.slice.Slice.copy_from_slice (_ : core.marker.Copy T) (s src : Slice T) : Result (Slice T) :=
  if s.a.size = src.a.size then ok src else fail panic

def core.slice.Slice.fill (_ : core.clone.Clone T) (s : Slice T) (x : T) : Result (Slice T) := ok ⟨.replicate s.a.size x⟩
def core.slice.Slice.is_empty (s : Slice T) : Result Bool := ok s.a.isEmpty
def core.slice.Slice.reverse (s : Slice T) : Slice T := ⟨s.a.reverse⟩
def core.slice.Slice.swap (s : Slice T) (a b : Usize) : Result (Slice T) := do
  let x ← s.index_usize a
  let y ← s.index_usize b
  (← s.update a y).update b x
structure core.cmp.Ord (T : Type) where lt : T → T → Bool
structure core.iter.range.Step (T : Type) where
  lt : T → T → Bool
  succ : T → T
@[always_inline, inline] def core.cmp.OrdU8 : core.cmp.Ord U8 := ⟨(· < ·)⟩
@[always_inline, inline] def core.iter.range.StepU8 : core.iter.range.Step U8 := ⟨(· < ·), fun x => ⟨x.v + 1⟩⟩
@[always_inline, inline] def core.cmp.OrdU16 : core.cmp.Ord U16 := ⟨(· < ·)⟩
@[always_inline, inline] def core.iter.range.StepU16 : core.iter.range.Step U16 := ⟨(· < ·), fun x => ⟨x.v + 1⟩⟩
@[always_inline, inline] def core.cmp.OrdU32 : core.cmp.Ord U32 := ⟨(· < ·)⟩
@[always_inline, inline] def core.iter.range.StepU32 : core.iter.range.Step U32 := ⟨(· < ·), fun x => ⟨x.v + 1⟩⟩
@[always_inline, inline] def core.cmp.OrdU64 : core.cmp.Ord U64 := ⟨(· < ·)⟩
@[always_inline, inline] def core.iter.range.StepU64 : core.iter.range.Step U64 := ⟨(· < ·), fun x => ⟨x.v + 1⟩⟩
@[always_inline, inline] def core.cmp.OrdUsize : core.cmp.Ord Usize := ⟨(· < ·)⟩
@[always_inline, inline] def core.iter.range.StepUsize : core.iter.range.Step Usize := ⟨(· < ·), fun x => ⟨x.v + 1⟩⟩
@[always_inline, inline] def core.cmp.OrdI32 : core.cmp.Ord I32 := ⟨(· < ·)⟩
@[always_inline, inline] def core.iter.range.StepI32 : core.iter.range.Step I32 := ⟨(· < ·), fun x => ⟨x.v + 1⟩⟩
@[always_inline, inline] def core.cmp.OrdI64 : core.cmp.Ord I64 := ⟨(· < ·)⟩
@[always_inline, inline] def core.iter.range.StepI64 : core.iter.range.Step I64 := ⟨(· < ·), fun x => ⟨x.v + 1⟩⟩
def core.cmp.OrdU128 : core.cmp.Ord U128 := ⟨(· < ·)⟩
@[inline] def core.cmp.min (c : core.cmp.Ord T) (x y : T) : Result T := ok (if c.lt y x then y else x)
@[inline] def core.cmp.max (c : core.cmp.Ord T) (x y : T) : Result T := ok (if c.lt y x then x else y)
@[inline] def core.cmp.Ord.min.trait_default (c : core.cmp.Ord T) (x y : T) : Result T := core.cmp.min c x y
@[inline] def core.cmp.Ord.max.trait_default (c : core.cmp.Ord T) (x y : T) : Result T := core.cmp.max c x y
@[always_inline, inline] def core.iter.range.IteratorRange.next (c : core.iter.range.Step T) (r : Range T) : Result (Option T × Range T) :=
  ok (if c.lt r.start r.end then (some r.start, { r with start := c.succ r.start }) else (none, r))
def core.option.Option.is_some (x : Option T) : Bool := x.isSome
def core.option.Option.is_none (x : Option T) : Bool := x.isNone
def core.option.Option.unwrap (x : Option T) : Result T := match x with | some v => ok v | none => fail panic
def core.mem.swap (a b : T) : T × T := (b, a)
def core.mem.replace (a b : T) : T × T := (a, b)

namespace alloc.vec
@[inline] def Vec.new (α : Type) : Vec α := ⟨#[]⟩
@[inline] def Vec.with_capacity (α : Type) (_ : Usize) : Vec α := ⟨#[]⟩
@[always_inline, inline] def Vec.len (v : Vec α) : Usize := Std.len v.a
@[always_inline, inline] def Vec.push (v : Vec α) (x : α) : Result (Vec α) := ok ⟨v.a.push x⟩
@[always_inline, inline] def Vec.deref (v : Vec α) : Slice α := ⟨v.a⟩
@[always_inline, inline] def Vec.deref_mut (v : Vec α) : Slice α × (Slice α → Vec α) := (⟨v.a⟩, fun s => ⟨s.a⟩)
@[always_inline, inline] def Vec.index (c : SliceIndex I (Slice T) O) (v : Vec T) (i : I) := c.index i ⟨v.a⟩
@[always_inline, inline] def Vec.index_mut (c : SliceIndex I (Slice T) O) (v : Vec T) (i : I) : Result (O × (O → Vec T)) := do
  let (x, b) ← c.index_mut i ⟨v.a⟩
  ok (x, fun y => ⟨(b y).a⟩)
def Vec.extend_from_slice (_ : core.clone.Clone T) (v : Vec T) (s : Slice T) : Result (Vec T) := ok ⟨v.a ++ s.a⟩
def Vec.resize (_ : core.clone.Clone T) (v : Vec T) (n : Usize) (x : T) : Result (Vec T) :=
  ok ⟨v.a.extract 0 n.v.toNat ++ .replicate (n.v.toNat - v.a.size) x⟩
def from_elem (_ : core.clone.Clone T) (x : T) (n : Usize) : Result (Vec T) := ok ⟨.replicate n.v.toNat x⟩
def CloneVec.clone (_ : core.clone.Clone T) (v : Vec T) : Result (Vec T) := ok v
end alloc.vec
@[inline] def core.num.U32.rotate_right (a : U32) (s : U32) : U32 := ⟨((a.v >>> (s.v % 32)) ||| (a.v <<< (32 - s.v % 32))) &&& 0xffffffff⟩
instance : Inhabited (UScalar t) := ⟨⟨0⟩⟩
@[inline] def Array.val {n} (v : Array α n) : List α := v.a.toList
@[inline] def Array.set {n} (v : Array α n) (i : Usize) (x : α) : Array α n := ⟨v.a.setIfInBounds i.v.toNat x⟩
def core.num.U128.MAX : U128 := ⟨2 ^ 128 - 1⟩
abbrev U64.wrapping_sub := core.num.U64.wrapping_sub
inductive core.convert.Infallible
structure core.convert.From (Self T : Type) where «from» : T → Result Self
def core.convert.FromSame (T : Type) : core.convert.From T T := ⟨ok⟩
inductive core.ops.control_flow.ControlFlow (B C : Type) | Continue (c : C) | Break (b : B)
@[inline] def core.result.Result.Insts.CoreOpsTry.branch :
    core.result.Result T E → Std.Result (core.ops.control_flow.ControlFlow (core.result.Result core.convert.Infallible E) T)
  | .Ok v => ok (.Continue v)
  | .Err e => ok (.Break (.Err e))
def core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual (T : Type) (c : core.convert.From F E) :
    core.result.Result core.convert.Infallible E → Std.Result (core.result.Result T F)
  | .Err e => do ok (.Err (← c.from e))
def Dyn.mk (T : Type) (_ : core.fmt.Debug T) (_ : T) : Unit := ()
def core.fmt.DebugShared (c : core.fmt.Debug T) := c
def core.fmt.DebugU32 : core.fmt.Debug U32 := ⟨fun _ f => ok (.Ok (), f)⟩
def core.fmt.DebugU64 : core.fmt.Debug U64 := ⟨fun _ f => ok (.Ok (), f)⟩
def core.fmt.Formatter.debug_tuple_field1_finish (f : core.fmt.Formatter) (s : String) (_ : Unit) := f.write_str s
def core.fmt.Formatter.debug_struct_field2_finish (f : core.fmt.Formatter) (s _a : String) (_ : Unit) (_b : String) (_ : Unit) := f.write_str s
def core.fmt.Formatter.debug_struct_field3_finish (f : core.fmt.Formatter) (s _a : String) (_ : Unit) (_b : String) (_ : Unit)
  (_c : String) (_ : Unit) := f.write_str s
def core.cmp.impls.PartialEqU64.eq (a b : U64) : Bool := a.v == b.v
def core.num.U32.to_be_bytes (a : U32) : Array U8 4#usize := ⟨#[(24 : UInt64), 16, 8, 0].map fun s => toU _ (⟨a.v >>> s⟩ : U32)⟩
def core.num.U32.from_be_bytes (a : Array U8 4#usize) : U32 := ⟨a.a.foldl (fun r b => r <<< 8 ||| b.v) 0⟩
def core.num.U64.from_le_bytes (a : Array U8 8#usize) : U64 := ⟨a.a.foldr (fun b r => r <<< 8 ||| b.v) 0⟩
def core.num.U64.to_le_bytes (a : U64) : Array U8 8#usize := ⟨#[(0 : UInt64), 8, 16, 24, 32, 40, 48, 56].map fun s => toU _ (⟨a.v >>> s⟩ : U64)⟩
def core.num.U64.saturating_add (a b : U64) : U64 := if a.v + b.v < a.v then core.num.U64.MAX else ⟨a.v + b.v⟩
def core.num.U64.saturating_sub (a b : U64) : U64 := if a.v < b.v then ⟨0⟩ else ⟨a.v - b.v⟩
def core.num.Usize.saturating_sub (a b : Usize) : Usize := if a.v < b.v then ⟨0⟩ else ⟨a.v - b.v⟩
def U64.checked_mul (a b : U64) : Option U64 := match a * b with | ok r => some r | _ => none
def alloc.slice.Slice.to_vec (_ : core.clone.Clone T) (s : Slice T) : Result (alloc.vec.Vec T) := ok ⟨s.a⟩
def core.num.U64.to_be_bytes (a : U64) : Array U8 8#usize := ⟨#[(56 : UInt64), 48, 40, 32, 24, 16, 8, 0].map fun s => toU _ (⟨a.v >>> s⟩ : U64)⟩
def core.num.U16.to_be_bytes (a : U16) : Array U8 2#usize := ⟨#[(8 : UInt64), 0].map fun s => toU _ (⟨a.v >>> s⟩ : U16)⟩
def core.num.U8.saturating_add (a b : U8) : U8 := ⟨min (a.v + b.v) 255⟩
abbrev U64.wrapping_mul := core.num.U64.wrapping_mul
def core.fmt.DebugU8 : core.fmt.Debug U8 := ⟨fun _ f => ok (.Ok (), f)⟩
def core.fmt.DebugU16 : core.fmt.Debug U16 := ⟨fun _ f => ok (.Ok (), f)⟩
def core.fmt.DebugUsize : core.fmt.Debug Usize := ⟨fun _ f => ok (.Ok (), f)⟩
def core.fmt.DebugBool : core.fmt.Debug Bool := ⟨fun _ f => ok (.Ok (), f)⟩
def core.fmt.DebugVec (_ : core.fmt.Debug T) : core.fmt.Debug (alloc.vec.Vec T) := ⟨fun _ f => ok (.Ok (), f)⟩
def core.fmt.Formatter.debug_struct_field4_finish (f : core.fmt.Formatter) (s _a : String) (_ : Unit) (_b : String) (_ : Unit)
  (_c : String) (_ : Unit) (_d : String) (_ : Unit) := f.write_str s
def core.fmt.Formatter.debug_struct_fields_finish (f : core.fmt.Formatter) (s : String) (_ : Slice String) (_ : Slice Unit) := f.write_str s
def core.clone.impls.CloneU64.clone (x : U64) := x
def core.clone.impls.CloneU16.clone (x : U16) := x
def core.cmp.impls.PartialEqU8.eq (a b : U8) : Bool := a = b

end Aeneas.Std
