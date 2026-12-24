import Sylvanite.Spec.Lemmas.Math.Quantum.Raise
import Sylvanite.Spec.Math.Protocol.Bytes.Strings
import Sylvanite.Spec.Math.Protocol.Bytes.KidOmu
import Sylvanite.Spec.Math.Final.TransferVia
/-!
Games whose honest parties read typed values from strings, as games in which strings and typed
queries are independent oracles.
-/
set_option linter.unusedSectionVars false
open ENNReal
namespace Sylvanite.Quantum
open Sylvanite.Comp Final Privacy
variable {Q Q₀ Q₁ Q₂ G : Type} {R : Q → Type} {R₀ : Q₀ → Type} {R₁ : Q₁ → Type} {R₂ : Q₂ → Type}
  {RG : G → Type} {α : Type}
/-- The first oracle is the right part of a sum. -/
def Local.inr (S : Local R R₁ R₂) (R₀ : Q₀ → Type) : Local R (SumR R₀ R₁) R₂ where
  Φ H := S.Φ fun q => H (.inr q)
  link q := (S.link q).subst fun
    | .inl x => ask (Q := (Q₀ ⊕ Q₁) ⊕ Q₂) (R := SumR (SumR R₀ R₁) R₂) (.inl (.inr x))
    | .inr y => ask (Q := (Q₀ ⊕ Q₁) ⊕ Q₂) (R := SumR (SumR R₀ R₁) R₂) (.inr y)
  link_eval H H₂ q := (eval_subst_of (joinH (fun q => H (.inr q)) H₂) _ _
    (by rintro (x | y) <;> rfl) _).trans (S.link_eval _ _ q)
  link_cost q := Cost.subst (by rintro (x | y) <;> exact Cost.ask _) (S.link_cost q)
  src q := (S.src q).map .inr
  side := S.side
  dep q _ _ _ _ h h' := S.dep q _ _ _ _ (fun x e => h _ (by simp [e])) h'

variable [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]
  [DecidableEq Q₂] [∀ q, Fintype (R₂ q)] [∀ q, Nonempty (R₂ q)]

/-! ### Adversaries that also ask typed queries -/

variable [DecidableEq (Q ⊕ Q₁)] [∀ q, Fintype (SumR R R₁ q)] [∀ q, Nonempty (SumR R R₁ q)]
  (S : Local R (SumR R R₁) R₂) (ι : ∀ q : Q ⊕ Q₁, Comp Q R (SumR R R₁ q)) {M : Reg Q}

/-- Strings and operations are translated; typed queries and game calls pass. -/
noncomputable def viaStep : ∀ x : (Op R M ⊕ (Q ⊕ Q₁)) ⊕ G, Log Q₂ R₂ →
    (qrom (SumR R R₁) (S.reg M)).Adv G RG (SumR (SumR OpR (SumR R R₁)) RG x × Log Q₂ R₂)
  | .inl (.inl o), L => liftL (S.op o L)
  | .inl (.inr (.inl q)), L => liftL (S.step (M := M) (.inr q) L)
  | .inl (.inr (.inr q)), L => (·, L) <$> Model.alone (Model.hon (ask (R := SumR R R₁) (Sum.inr q)))
  | .inr g, L => (·, L) <$> Model.call g

/-- The adversary against independent oracles. -/
noncomputable def viaAdv (A : ((qrom R M).via ι).Adv G RG α) :
    (qrom (SumR R R₁) (S.reg M)).Adv G RG α := Prod.fst <$> Comp.sim (viaStep S) A []

end Sylvanite.Quantum
