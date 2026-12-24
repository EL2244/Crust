import Quant.Real.Cplx
import Quant.Stmt
/-! Complex algorithms that write no entries over the oracles have rational approximations that write none either. -/
namespace MlDsa.Quant
open Skel Skel.Q Skel.QL
open Problems (Y)
open Sig.Real (ofRat)

/-- No entries are written over the oracles. -/
def PlainC {X Q A α : Type} {R : Reg X Y} : CP R Q A α → Prop
  | .ret _ => True
  | .ask _ k => ∀ a, PlainC (k a)
  | .coin _ k => ∀ b, PlainC (k b)
  | .meas _ k => ∀ o, PlainC (k o)
  | .qry u k => u = [] ∧ PlainC k
theorem plain_approx {X Q A α : Type} {R : Reg X Y} {T : CP R Q A α} (h : PlainC T) (t : Rat) : Plain (approx T.real t) := by
  induction T generalizing t with
  | ret x => trivial
  | ask q k ih => exact fun a => ih a (h a) t
  | coin d k ih => exact fun b => ih b (h b) t
  | meas I k ih => exact fun o => ih o (h o) _
  | qry u k ih => exact ⟨h.1, ih h.2 t⟩

end MlDsa.Quant
