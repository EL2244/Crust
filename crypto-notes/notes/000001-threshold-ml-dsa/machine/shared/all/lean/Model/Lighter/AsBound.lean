import Model.Lighter.AsB3
import Model.Lighter.AsB5
/-! Bounds for one pattern on one grid. -/
set_option linter.unusedSectionVars false
namespace Lighter.As
open Lean.Grind Sig Sig.Exp Sig.Nonce Sm Rej Rej.Asm Classical
open Sig.RealForm (sqrt sqrt_spec sqrt_le)
open Sig.Real (ofRat)
open Sig.Noise (mul_le_left mul_le_right mul_nonneg' mul_pos')
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo prodTo expPow vecE sumVec sumSub Rej.EA
set_option exponentiation.threshold 500
variable {R : Row} {C : Num} {ν : Sh} {p : Nat → ℝ} {A A' : Acc} {N : Nat} {v : Vs} {b : Pat}
variable (hC : RF C) (hl : ∀ i l, 1 ≤ ofRat (C.l i l)) {P1 : R.Poly1 C} {P2 : R.Poly2 C} (hP : Parts N P1 P2 ν b) (hN : NearAt R N C ν p A' v b)
include hC hl hP
theorem bad_mass (l : Bool) : R.EA N (fun k => in2 R N ν b k * (1 - gg N P1 P2 ν b l k)) ≤ ofRat (C.be l) := bad_mass' hC hP l
include hN
theorem Q_bad : R.EA N (fun k => in2 R N ν b k * (1 - gg N P1 P2 ν b true k) * R.L0 N b (R.pt N k)) ≤ 11 / 10 * ofRat (C.be true) + 4 * e0 := by
  have := Q_bad' hC hl hP hN; have := hC.e1.2.1; grind
theorem P_bad : R.EA N (fun k => in2 R N ν b k * (1 - gg N P1 P2 ν b true k) * Lup R N ν p (ofRat C.eps) A' v b (R.pt N k))
    ≤ 11 / 10 * ofRat (C.be true) + 4 * e0 := by
  have := P_bad' hC hl hP hN; have := hC.e1.2.1; grind
/-- On the good set of the level l. -/
theorem u_sup (l : Bool) (k : XI) (h : gg N P1 P2 ν b l k = 1) : 1 - ofRat (C.th l) - ofRat Num.e1 ≤ R.L0 N b (R.pt N k) ∧
    R.L0 N b (R.pt N k) ≤ 1 + ofRat (C.th l) + ofRat Num.e1 ∧
    ab (Lup R N ν p (ofRat C.eps) A' v b (R.pt N k) - R.L0 N b (R.pt N k)) ≤ ofRat (C.B l) * R.L0 N b (R.pt N k) := u_sup' hC hP hN l k h
theorem u_sq : R.EA N (fun k => in2 R N ν b k * gg N P1 P2 ν b false k *
    ((Lup R N ν p (ofRat C.eps) A' v b (R.pt N k) - R.L0 N b (R.pt N k)) * (Lup R N ν p (ofRat C.eps) A' v b (R.pt N k) - R.L0 N b (R.pt N k))))
    ≤ ofRat (C.g (cnt b)) * ofRat (C.g (cnt b)) := u_sq' hC hP hN
end Lighter.As
