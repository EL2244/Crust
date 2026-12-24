import Model.AS.DefL
import Model.AR.SimX
/-! The calls of tie, moved out of the store of the simulator. -/
namespace E2E.AS
open Lean.Grind MM Fields Classical Skel E2E E2E.RO E2E.AR E2E.AX
open E2E.SKC (TP isR ext)
variable {K : Kem1}

def Sync (x : SB K) (tb : Table TP Big) : Prop := ∀ p : TP, look x.1.ro (.pub (.tie p.1 p.2.1 p.2.2)) = look tb p
def Lift {α : Type} (T : M K α) (n : Nat) : Prop :=
  ∃ T' : SB K → Prog (SQ K ⊕ TP) (SA K ⊕ Big) (α × SB K), (∀ x, Prog.Budget isR (T' x) n) ∧
    ∀ (σ : Type) (st : Step σ (SQ K) (SA K)) (x : SB K) (s : σ) (tb : Table TP Big) (f : (α × SB K) × σ → Rat)
      (g : (α × SB K) × σ × Table TP Big → Rat), Sync x tb → (∀ a y t tb', Sync y tb' → f ((a, y), t) ≤ g ((a, y), t, tb')) →
      (∀ r, 0 ≤ g r) → ((T x).run st s).E f ≤ ((T' x).run (ext (univ Big) st) (s, tb)).E g
/-- The same for a program with adaptive corruption that starts on the store x; fx reads the store at its end. -/
def LiftX {α : Type} (T : PX K α) (x : SB K) (fx : α → SB K) (n : Nat) : Prop :=
  ∃ T' : Prog (SQA K ⊕ TP) (SAA K ⊕ Big) α, Prog.Budget isR T' n ∧
    ∀ (σ : Type) (st : Step σ (SQA K) (SAA K)) (s : σ) (tb : Table TP Big) (f : α × σ → Rat) (g : α × σ × Table TP Big → Rat),
      Sync x tb → (∀ a t tb', Sync (fx a) tb' → f (a, t) ≤ g (a, t, tb')) → (∀ r, 0 ≤ g r) →
      (T.run st s).E f ≤ (T'.run (ext (univ Big) st) (s, tb)).E g
def StmtLift (K : Kem1) : Prop := ∀ (cd : Codec) (cap : Caps) (E : Env) (np nk cm : Nat) (named : Bool) (z : ZS K) (q : RCmdA K),
  LiftX (sstepA cd cap E np nk cm named z q) z.x (·.2.x) (q.cost RCmd.isRo 0 + 86 * q.cost RCmd.isMsg 1)

end E2E.AS
