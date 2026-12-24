import NistP.Small.X86.InvertParts
import NistP.Small.X86.InvertCerts
import NistP.Kernel.All
import NistP.Spec.P384
import NistP.Spec.P521
/-! # INVERT in machine_x86_64.S -/
namespace NistP.Small.X86.Invert
variable [Routines]
open Isa Isa.Core Isa.X86 Isa.Sym NistP.Word Isa.Word NistP.Inversion NistP.Small.Inv NistP.Arith
set_option exponentiation.threshold 700
set_option maxRecDepth 8000
variable {t : Table}

theorem two_ne {C : Curve} (h : 2 < C.n := by decide +kernel) : (2 : C.S) ≠ 0 := fun e => by
  have := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 C.n).1 (by exact_mod_cast e)); omega
theorem sub_eval (a b c : W) : Op.sub.eval a b c = a - b - (0#64 &&& 1) := by simp [Op.eval]
theorem sbb_eval (a b c : W) : Op.sbb.eval a b c = a - b - (c &&& 1) := rfl

/-! ## P-384 -/

def table384 : Table := invTable inv384 35 params384.p params384.n (2 ^ 383)
theorem table384_ok : tableOk table384 := by decide +kernel

theorem parts_p384 : Parts 13 params384.p (meaning table384) 9 13 11 :=
  parts (ex := inv384.exact) (mo := inv384.modP) (fi := inv384.endP) (re := inv384.reduceP) table384_ok (by decide +kernel) (by kernel_decide) exact384 enter_p384 mod_p384 dom_p384 zero_p384 end_p384 endZero_p384
    (m := [4294967295#64, 18446744069414584320#64, 18446744073709551614#64, 18446744073709551615#64, 18446744073709551615#64, 18446744073709551615#64, 0#64, 0#64, 0#64]) (by decide +kernel) fun y l => by
      obtain ⟨a, b, c, d, e, f, g, h, i, rfl⟩ := nine l
      spell inv384.reduceP [a, b, c, d, e, f, g, h, i]
      simp only [borrows, subs, List.zipWith, sub_eval, sbb_eval, show (0 : W) = 0#64 from rfl]

theorem parts_n384 : Parts 13 params384.n (meaning table384) 10 14 12 :=
  parts (ex := inv384.exact) (mo := inv384.modN) (fi := inv384.endN) (re := inv384.reduceN) table384_ok (by decide +kernel) (by kernel_decide) exact384 enter_n384 mod_n384 dom_n384 zero_n384 end_n384 endZero_n384
    (m := [17072048233947408755#64, 6348401684107011962#64, 14367412456785391071#64, 18446744073709551615#64, 18446744073709551615#64, 18446744073709551615#64, 0#64, 0#64, 0#64]) (by decide +kernel) fun y l => by
      obtain ⟨a, b, c, d, e, f, g, h, i, rfl⟩ := nine l
      spell inv384.reduceN [a, b, c, d, e, f, g, h, i]
      simp only [borrows, subs, List.zipWith, sub_eval, sbb_eval, show (0 : W) = 0#64 from rfl]

/-- STATUS: if the checks pass, INVERT for P-384 is a unit that means its lanes, on secrets with all passes and on public data with the exit. -/
theorem ready384 {env p k x} {X : Format P384.p} (hl : Loaded env p) (hk : passesOk p table384 params384 k) (h : invertOk p table384 params384 35 k x) :
    x.ready.Ok X (ideal P384 (2 ^ 384)) env p :=
  ready (C := P384) (s := 2 ^ 383) (bits := 384) hl table384_ok parts_p384 parts_n384 (by decide +kernel) (by decide +kernel) (by rw [eq_div_iff (two_ne), Nat.cast_pow, Nat.cast_two, ← pow_succ])
    (by decide +kernel) hk h

/-! ## P-521 -/

def table521 : Table := invTable inv521 46 params521.p params521.n (2 ^ 575)
theorem table521_ok : tableOk table521 := by decide +kernel

theorem parts_p521 : Parts 17 params521.p (meaning table521) 9 13 11 :=
  parts (ex := inv521.exact) (mo := inv521.modP) (fi := inv521.endP) (re := inv521.reduceP) table521_ok (by decide +kernel) (by kernel_decide) exact521 enter_p521 mod_p521 dom_p521 zero_p521 end_p521 endZero_p521
    (m := [18446744073709551615#64, 18446744073709551615#64, 18446744073709551615#64, 18446744073709551615#64, 18446744073709551615#64, 18446744073709551615#64, 18446744073709551615#64, 18446744073709551615#64, 511#64]) (by decide +kernel) fun y l => by
      obtain ⟨a, b, c, d, e, f, g, h, i, rfl⟩ := nine l
      spell inv521.reduceP [a, b, c, d, e, f, g, h, i]
      simp only [borrows, subs, List.zipWith, sub_eval, sbb_eval, show (0 : W) = 0#64 from rfl]

theorem parts_n521 : Parts 17 params521.n (meaning table521) 10 14 12 :=
  parts (ex := inv521.exact) (mo := inv521.modN) (fi := inv521.endN) (re := inv521.reduceN) table521_ok (by decide +kernel) (by kernel_decide) exact521 enter_n521 mod_n521 dom_n521 zero_n521 end_n521 endZero_n521
    (m := [13506215149420700681#64, 4302566813442262958#64, 9208736750959699408#64, 5874531763869423211#64, 18446744073709551610#64, 18446744073709551615#64, 18446744073709551615#64, 18446744073709551615#64, 511#64]) (by decide +kernel) fun y l => by
      obtain ⟨a, b, c, d, e, f, g, h, i, rfl⟩ := nine l
      spell inv521.reduceN [a, b, c, d, e, f, g, h, i]
      simp only [borrows, subs, List.zipWith, sub_eval, sbb_eval, show (0 : W) = 0#64 from rfl]

/-- STATUS: if the checks pass, INVERT for P-521 is a unit that means its lanes, on secrets with all passes and on public data with the exit. -/
theorem ready521 {env p k x} {X : Format P521.p} (hl : Loaded env p) (hk : passesOk p table521 params521 k) (h : invertOk p table521 params521 46 k x) :
    x.ready.Ok X (ideal P521 (2 ^ 576)) env p :=
  ready (C := P521) (s := 2 ^ 575) (bits := 521) hl table521_ok parts_p521 parts_n521 (by decide +kernel) (by decide +kernel) (by rw [eq_div_iff (two_ne), Nat.cast_pow, Nat.cast_two, ← pow_succ])
    (by decide +kernel) hk h

end NistP.Small.X86.Invert
