import Model.QM.FS
import Model.PF2.Pool
namespace Skel.Q
open Skel Skel.Prog

section
variable {I K X Y α : Type} [DecidableEq I] [DecidableEq K] [DecidableEq X] {R : Reg X Y} (P : Pool I K X) (uY : List Y)
noncomputable def poolReal (T : QP R (X ⊕ PQ I K) (Y ⊕ PA K Y) α) : QP R X Y α :=
  .coin P.keys fun κ => (T.via P.real (fun _ => []) κ).map Prod.fst
/-- Calls in superposition see the written points. -/
noncomputable def poolIdeal (T : QP R (X ⊕ PQ I K) (Y ⊕ PA K Y) α) : QP R X Y α := (T.via (P.ideal uY) (·.ov) {}).map Prod.fst
end
/-- q calls in superposition, a classical calls of the oracle and t tests. -/
def StmtPoolQ : Prop := ∀ (I K X Y : Type) [DecidableEq I] [DecidableEq K] [DecidableEq X] (R : Reg X Y) (P : Pool I K X) (uY : List Y) (ε ε' m e : Rat), Full uY → P.Good ε ε' m → 0 < e →
  ∀ (T : QP R (X ⊕ PQ I K) (Y ⊕ PA K Y) Bool) (q a t : Nat), T.Budget (fun _ => 0) 1 q → T.Budget isOracle 0 a → T.Budget isTest 0 t →
  ∀ τ : Table X Y, val uY τ (poolReal P T) ≤
    (1 + e) ^ q * (val uY τ (poolIdeal P uY T) + (((1 + e⁻¹) * (4 * q) + a) * ε + t * ε')) + (τ.length * ε + m)

end Skel.Q
