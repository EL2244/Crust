import Rust.Std.Funs
import Rust.Std.Extra.NonZero
import Rust.Std.Extra.SortUnstable
import Rust.Std.Extra.SpareRoom
/-! # Models that crates keep beside their translations

Rust/Std has no model of these calls. Each is written here as some crate has it, so that a case reaches it, and
test/kept.py holds the texts of all crates against these. No crate has OnceLock::from, which fills a cell for a case. -/
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false

def core.num.I128.abs (x : I128) : Result I128 := if x.val < 0 then -. x else ok x
def core.num.I128.unsigned_abs (x : I128) : Result U128 := ok ⟨BitVec.ofNat 128 x.val.natAbs⟩
def I64.Insts.CoreConvertFromU8.from (x : U8) : Result I64 := ok (UScalar.hcast .I64 x)
def I64.Insts.CoreConvertFromU16.from (x : U16) : Result I64 := ok (IScalar.ofInt x.val (by scalar_tac))
def core.num.U16.reverse_bits (x : U16) : Result U16 := ok ⟨x.bv.reverse⟩
def core.num.U64.reverse_bits (x : U64) : Result U64 := ok ⟨x.bv.reverse⟩
def core.num.Usize.reverse_bits (x : Usize) : Result Usize := ok ⟨x.bv.reverse⟩
def core.num.Usize.pow (x : Usize) (n : U32) : Result Usize := UScalar.tryMk .Usize (x.val ^ n.val)
def core.num.U128.pow (x : U128) (n : U32) : Result U128 := UScalar.tryMk .U128 (x.val ^ n.val)
def core.num.U16.wrapping_neg (x : U16) : Result U16 := ok ⟨-x.bv⟩
def core.num.I32.wrapping_abs (x : I32) : Result I32 := ok ⟨x.bv.abs⟩
def core.num.I64.isqrt (x : I64) : Result I64 := if x.val < 0 then fail .panic else ok ⟨BitVec.ofNat 64 (Nat.sqrt x.val.toNat)⟩
def core.num.I64.trailing_zeros (x : I64) : Result U32 := ok ⟨.ofNat 32 ((List.range 64).findIdx (x.bv.getLsbD ·))⟩
def Pair.Insts.ZeroizeZeroize.zeroize {A B : Type} (a : zeroize.Zeroize A) (b : zeroize.Zeroize B) (p : A × B) : Result (A × B) := do
  let x ← a.zeroize p.1
  let y ← b.zeroize p.2
  ok (x, y)
def TupleABCD.Insts.ZeroizeZeroize.zeroize {A B C D : Type} (a : zeroize.Zeroize A) (b : zeroize.Zeroize B) (c : zeroize.Zeroize C)
    (d : zeroize.Zeroize D) (p : A × B × C × D) : Result (A × B × C × D) := do
  let w ← a.zeroize p.1
  let x ← b.zeroize p.2.1
  let y ← c.zeroize p.2.2.1
  let z ← d.zeroize p.2.2.2
  ok (w, x, y, z)
def TupleVUT.Insts.CoreDefaultDefault.default {V U T : Type} (v : core.default.Default V) (u : core.default.Default U)
    (t : core.default.Default T) : Result (V × U × T) := do
  let a ← v.default
  let b ← u.default
  let c ← t.default
  ok (a, b, c)
def alloc.vec.Vec.reserve_exact {T : Type} (_ : Type) (v : alloc.vec.Vec T) (_ : Usize) : Result (alloc.vec.Vec T) := ok v
def alloc.vec.Vec.spare_capacity_mut {T : Type} (_ : Type) (v : alloc.vec.Vec T) :
    Result (Rust.SpareRoom T × (Rust.SpareRoom T → alloc.vec.Vec T)) :=
  ok (⟨⟩, fun _ => v)
def SliceMaybeUninit.Insts.ZeroizeZeroize.zeroize {Z : Type} (s : Rust.SpareRoom Z) : Result (Rust.SpareRoom Z) := ok s
def Array.Insts.CoreConvertTryFromVecVec.try_from {T : Type} (_ : Type) (N : Usize) (v : alloc.vec.Vec T) :
    Result (core.result.Result (Std.Array T N) (alloc.vec.Vec T)) :=
  if h : v.val.length = N.val then ok (.Ok (Std.Array.from v.val h)) else ok (.Err v)
def core.num.nonzero.NonZeroU64NonZeroU64Inner.MIN :
    Result (core.num.nonzero.NonZero U64 core.num.niche_types.NonZeroU64Inner) := ok ⟨1#u64, by decide⟩
def alloc.sync.Arc.Insts.CoreConvertFromBox.from {T : Type} (_ : Type) (x : T) : Result (alloc.sync.Arc T) := ok ⟨x⟩
def core.slice.Slice.select_nth_unstable {T : Type} (inst : core.cmp.Ord T) (s : Slice T) (n : Usize) :
    Result ((Slice T × T × Slice T) × (Slice T × T × Slice T → Slice T)) := do
  let t ← core.slice.Slice.sort_unstable inst s
  match t.val[n.val]? with
  | none =>
    fail .panic
  | some x =>
    ok ((.from (t.val.take n.val) ((List.length_take_le' ..).trans t.property), x,
      .from (t.val.drop (n.val + 1)) (by rw [List.length_drop]; exact (Nat.sub_le ..).trans t.property)),
      fun y => if h : (y.1.val ++ y.2.1 :: y.2.2.val).length ≤ Usize.max then .from _ h else t)
structure std.sync.once_lock.OnceLock (T : Type) where
  held : Option T
def std.sync.once_lock.OnceLock.new (T : Type) : Result (std.sync.once_lock.OnceLock T) := ok ⟨none⟩
def std.sync.once_lock.OnceLock.Insts.CoreConvertFrom.from {T : Type} (x : T) : Result (std.sync.once_lock.OnceLock T) := ok ⟨some x⟩
def std.sync.once_lock.OnceLock.get_or_init {T F : Type} (inst : core.ops.function.FnOnce F Unit T)
    (cell : std.sync.once_lock.OnceLock T) (f : F) : Result T :=
  match cell.held with
  | some x => ok x
  | none =>
    inst.call_once f ()
def alloc.boxed.Box.new_uninit (T : Type) : Result (core.mem.maybe_uninit.MaybeUninit T) := ok ⟨⟩
def alloc.boxed.BoxMaybeUninit.write {T : Type} (_ : Type) (_ : core.mem.maybe_uninit.MaybeUninit T) (x : T) : Result T := ok x

namespace model_test
def core.num.I64.to_le_bytes (x : I64) : Array U8 8#usize := core.num.U64.to_le_bytes (IScalar.hcast .U64 x)
def core.num.I128.to_le_bytes (x : I128) : Array U8 16#usize := core.num.U128.to_le_bytes (IScalar.hcast .U128 x)
end model_test
