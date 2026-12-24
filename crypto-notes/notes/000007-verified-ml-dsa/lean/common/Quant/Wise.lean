import Quant.Q.Bridge
import Target.Deg
/-! An algorithm with q queries sees a table only through its values at 2q points (Zhandry, ePrint 2012/076). -/
namespace MlDsa.Quant
open Skel Skel.Q Skel.Dist Classical Target
variable {X Y α : Type} {R : Reg X Y}

/-- The laws D and D' of tables give the same chance to each assignment of values to at most k points. -/
def Wise (k : Nat) (D D' : Dist (X → Y)) : Prop :=
  ∀ l : List (X × Y), l.length ≤ k → D.Pr (fun h => l.all fun e => h e.1 = e.2) = D'.Pr fun h => l.all fun e => h e.1 = e.2

theorem deg_ev {uY : List Y} (hY : Full uY) (g : α → Rat) {T : QP R X Y α} {n d : Nat} (hT : T.Budget (fun _ => 1) 1 n)
    {Ψ : (X → Y) → R.V} (hΨ : ∀ b, Deg d fun h => Ψ h b) : Deg (2 * d + 2 * n) fun h => ev h g T (Ψ h) := by
  induction T generalizing n d Ψ with
  | ret x =>
    refine (((Deg.lsum R.uB fun b _ => (hΨ b).mul (hΨ b)).smul (g x)).more (by omega)).congr fun h => ?_
    exact Rat.mul_comm ..
  | ask x k ih =>
    have : 1 ≤ n := hT.1
    exact (Deg.read hY x (φ := fun y h => ev h g (k y) (Ψ h)) fun y => ih y (n := n - 1) (hT.2 y) hΨ).more (by omega)
  | coin D k ih => exact Deg.E D fun b hb => ih b (hT b hb) hΨ
  | meas I k ih =>
    exact Deg.lsum I.l fun o _ => ih o (hT o) (Ψ := fun h => R.app (I.M o) (Ψ h)) fun b => Deg.lsum R.uB fun c _ => (hΨ c).smul _
  | qry u k ih =>
    have : 1 ≤ n := hT.1
    refine (ih hT.2 (d := d + 1) (Ψ := fun h => R.orc (over u h) (Ψ h)) fun b => ?_).more (by omega)
    exact Deg.read hY (R.pt b) (φ := fun y h => Ψ h (R.act ((look u (R.pt b)).getD y) b)) fun y => hΨ _
theorem Wise.deg {k d : Nat} {D D' : Dist (X → Y)} (w : Wise k D D') {f : (X → Y) → Rat} (hf : Deg d f) (l : List (X × Y))
    (hl : l.length + d ≤ k) : D.E (fun h => ind (l.all fun e => h e.1 = e.2) * f h) = D'.E fun h => ind (l.all fun e => h e.1 = e.2) * f h := by
  induction hf generalizing l with
  | const d c => rw [E_mul_right, E_mul_right]; exact congrArg (· * c) (w l (by omega))
  | add _ _ a b => simp only [Rat.mul_add, E_add, a l hl, b l hl]
  | @pin d f x s _ a =>
    have e : ∀ h : X → Y, ind (l.all fun e => h e.1 = e.2) * (if h x = s then f h else 0) =
        ind (((x, s) :: l).all fun e => h e.1 = e.2) * f h := fun h => by
      by_cases c : h x = s <;> simp [c]
    simp only [e]
    exact a _ (by rw [List.length_cons]; omega)
end MlDsa.Quant
