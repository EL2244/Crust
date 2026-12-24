import Target.Swap
import Target.End
/-! Laws for term. -/
namespace MlDsa.Target
open Skel Skel.Q Skel.Dist Classical Quant
open Problems (Y succSTM)
variable {T : Turn} {U : QRed → Solver} {F : Rat} {q : Nat}
theorem Tight.term (h : Tight F T) {B : Red} (b : ∀ sb M t, (B.solve sb M t).Budget (fun _ => 1) q) :
    succSTM B.solve ≤ Target.term T F zeta q B ∧ Calls T q B := ⟨(h B.solve q b).1, b, (h B.solve q b).2⟩
theorem TightQ.term (h : TightQ F U) {B : QRed} (a : ∀ M t, (B.dist M t).Budget (fun _ => 1) 1 q)
    (b : ∀ sb M t, (B.solve sb M t).Budget (fun _ => 1) 1 q) : succSTM B.den.solve ≤ termQ U F zeta q B ∧ CallsQ U q B :=
  ⟨(h B q b).1, a, b, (h B q b).2⟩
end MlDsa.Target
