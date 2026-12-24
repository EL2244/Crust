import Model.QM.PoolDef
import Model.PW.PoolT
namespace Skel.Q
open Skel Skel.Prog

section
variable {J S C K X Y α : Type} [DecidableEq J] [DecidableEq S] [DecidableEq K] [DecidableEq X] {R : Reg X Y} (P : TPool J S C K X) (uY : List Y)
noncomputable def realT (T : QP R (X ⊕ TQ J S K) (Y ⊕ TA C Y) α) : QP R X Y α :=
  .coin P.keys fun κ => (T.via (P.real κ) (fun _ => []) []).map Prod.fst
noncomputable def idealT (T : QP R (X ⊕ TQ J S K) (Y ⊕ TA C Y) α) : QP R X Y α := (T.via (P.ideal uY) (fun _ => []) []).map Prod.fst
end
/-- q calls in superposition, a classical calls of the oracle and t tests. -/
def StmtPoolTQ : Prop := ∀ (J S C K X Y : Type) [DecidableEq J] [DecidableEq S] [DecidableEq K] [DecidableEq X] (R : Reg X Y)
    (P : TPool J S C K X) (uY : List Y) (ε ε' m e : Rat), Full uY → P.Good ε ε' m → 0 < e →
  ∀ (T : QP R (X ⊕ TQ J S K) (Y ⊕ TA C Y) Bool) (q a t : Nat), T.Budget (fun _ => 0) 1 q → T.Budget isAsk 0 a → T.Budget isTry 0 t →
    val uY [] (realT P T) ≤ (1 + e) ^ q * (val uY [] (idealT P uY T) + (((1 + e⁻¹) * (4 * q) + a) * ε + t * ε')) + m

end Skel.Q
