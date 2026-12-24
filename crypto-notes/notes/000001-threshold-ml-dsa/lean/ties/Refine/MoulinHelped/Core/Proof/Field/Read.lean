import Refine.MoulinHelped.Core.Statement.Readings.Fields
import Rust.Std.DefaultsSpec
import Rust.Std.SpecFuns
open Common
noncomputable section
namespace Refine.Helped
open Rust moulin_core
open Aeneas Aeneas.Std

theorem fpOf_inj {x y : U64} (hx : FpOk x) (hy : FpOk y) (h : fpOf x = fpOf y) : x = y := by
  have := (ZMod.natCast_eq_natCast_iff' x.val y.val Moulin.P).1 h
  rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at this
  exact UScalar.eq_of_val_eq this
theorem fqOf_inj {x y : U32} (hx : FqOk x) (hy : FqOk y) (h : fqOf x = fqOf y) : x = y := by
  have := (ZMod.natCast_eq_natCast_iff' x.val y.val q).1 h
  rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at this
  exact UScalar.eq_of_val_eq this
end Refine.Helped
