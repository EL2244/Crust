import Sylvanite.Spec.Math.Quantum.KeyGen
/-!
Experiments on strings, typed queries and the symbols of the key, and their restriction to experiments on typed
queries.
-/
set_option linter.unusedSectionVars false
open ENNReal
namespace Sylvanite.Seeding
open Sylvanite.Comp hiding pure
open Privacy Suite Quantum Final
variable {S : Suite} {Z : Seeding S} {Bq A : Type} [DecidableEq (Bq ⊕ Z.Q)] [∀ q, Fintype (Z.BR Bq A q)]
  [∀ q, Nonempty (Z.BR Bq A q)]
/-- Regroups the calls. -/
def regroup {Q G : Type} {R : Q → Type} {RG : G → Type} {M : Reg Q} :
    ∀ x : Op R M ⊕ (Q ⊕ G), Comp ((Op R M ⊕ Q) ⊕ G) (SumR (SumR OpR R) RG) (SumR OpR (SumR R RG) x)
  | .inl o => ask (Q := (Op R M ⊕ Q) ⊕ G) (R := SumR (SumR OpR R) RG) (.inl (.inl o))
  | .inr (.inl q) => ask (Q := (Op R M ⊕ Q) ⊕ G) (R := SumR (SumR OpR R) RG) (.inl (.inr q))
  | .inr (.inr g) => ask (Q := (Op R M ⊕ Q) ⊕ G) (R := SumR (SumR OpR R) RG) (.inr g)

def ungroup {Q G : Type} {R : Q → Type} {RG : G → Type} {M : Reg Q} :
    ∀ x : (Op R M ⊕ Q) ⊕ G, Prog R M (Q ⊕ G) (SumR R RG) (SumR (SumR OpR R) RG x)
  | .inl (.inl o) => ask (Q := Op R M ⊕ (Q ⊕ G)) (R := SumR OpR (SumR R RG)) (.inl o)
  | .inl (.inr q) => ask (Q := Op R M ⊕ (Q ⊕ G)) (R := SumR OpR (SumR R RG)) (.inr (.inl q))
  | .inr g => ask (Q := Op R M ⊕ (Q ⊕ G)) (R := SumR OpR (SumR R RG)) (.inr (.inr g))

variable (Z A) in
/-- An experiment on strings, typed queries and the symbols of the key. -/
abbrev TAfter (M : Reg (Bq ⊕ Z.Q)) := S.Pub →
  Prog (Z.BR Bq A) M ((Bq ⊕ Z.Q) ⊕ S.SymQ) (SumR (Z.BR Bq A) fun _ => S.P.F) Bool

variable {M : Reg (Bq ⊕ Z.Q)}

def TAfter.adv (B : Z.TAfter A M) : Z.KAdv A (fun _ : S.SymQ => S.P.F) M Bool :=
  fun k => (B k).subst regroup

/-- The experiment on typed queries. -/
noncomputable def TAfter.restrict (B : Z.TAfter A M) : S.After (Z.keyReg A M) :=
  fun k => (B.adv.typed k).subst ungroup

end Sylvanite.Seeding
