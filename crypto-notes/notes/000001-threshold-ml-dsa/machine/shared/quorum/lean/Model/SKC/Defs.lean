import Model.SKC.DefL
import Model.SR.SimR
namespace E2E.SKC
open Lean.Grind MM Fields Classical Skel E2E E2E.RO E2E.SR

variable {K : Kem1}
def Sync (x : SB K) (tb : Table TP Big) : Prop := ∀ p : TP, look x.1.ro (.pub (.tie p.1 p.2.1 p.2.2)) = look tb p
def Lift {α : Type} (T : M K α) (n : Nat) : Prop :=
  ∃ T' : SB K → Prog (SQ K ⊕ TP) (SA K ⊕ Big) (α × SB K), (∀ x, Prog.Budget isR (T' x) n) ∧
    ∀ (σ : Type) (st : Step σ (SQ K) (SA K)) (x : SB K) (s : σ) (tb : Table TP Big) (f : (α × SB K) × σ → Rat)
      (g : (α × SB K) × σ × Table TP Big → Rat), Sync x tb → (∀ a y t tb', Sync y tb' → f ((a, y), t) ≤ g ((a, y), t, tb')) →
      (∀ r, 0 ≤ g r) → ((T x).run st s).E f ≤ ((T' x).run (ext (univ Big) st) (s, tb)).E g
def StmtLift (K : Kem1) : Prop := ∀ (cd : Codec) (U : Setup) (cap : Caps) (E : Env) (np nk cm : Nat) (named : Bool) (σ : Sh K)
  (q : RCmd K), Lift (sctrl cd U cap E np nk cm named σ q) (q.isRo + 86 * q.isMsg)

end E2E.SKC
