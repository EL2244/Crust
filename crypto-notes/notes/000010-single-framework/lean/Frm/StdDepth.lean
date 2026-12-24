import Frm.StdDef
import Frm.InvDef
namespace Frm
variable {Pt Pb In Sl X O HX HY Ky Pk Sp : Type}

/-- The bound on steps in trace does not cut a program of depth d short: any two bounds that reach d give the same trace. -/
theorem Std.trace_enough {Γ : Prg Pt Pb In Sl X O HX HY} {a p m} {d : Nat} (h : ∀ vs, d ≤ vs.length → Γ.next a p m vs = .ret none) (v) :
    ∀ i j vs, d ≤ i + vs.length → d ≤ j + vs.length → Std.trace Γ a p m v i vs = Std.trace Γ a p m v j vs
  | 0, 0, _, _, _ => rfl
  | 0, j + 1, vs, hi, _ => by simp only [Std.trace, h vs (by omega), Std.hbind]
  | i + 1, 0, vs, _, hj => by simp only [Std.trace, h vs (by omega), Std.hbind]
  | i + 1, j + 1, vs, hi, hj => by
    simp only [Std.trace]; congr 1; funext o
    cases o with
    | none => rfl
    | some φ => exact trace_enough h v i j _ (by simp; omega) (by simp; omega)

/-- The same for the values that a scheme of the inversion class opens. -/
theorem Inv.go_enough (C : Inv.Cls Ky Pk Sp In X O HX HY) (k e m h) :
    ∀ i j vs, C.d ≤ i + vs.length → C.d ≤ j + vs.length → C.go k e m h i vs = C.go k e m h j vs
  | 0, 0, _, _, _ => rfl
  | 0, j + 1, vs, hi, _ => by simp only [Inv.Cls.go, C.stop _ _ _ _ vs (by omega)]
  | i + 1, 0, vs, _, hj => by simp only [Inv.Cls.go, C.stop _ _ _ _ vs (by omega)]
  | i + 1, j + 1, vs, hi, hj => by
    simp only [Inv.Cls.go]
    split
    · rw [go_enough C k e m h i j _ (by simp; omega) (by simp; omega)]
    · rfl

end Frm
