import Sylvanite.Spec.Passwords.Budget
import Sylvanite.Spec.Passwords.Allowance
/-! A layer between the adversary and a game. -/
namespace Sylvanite
open Final

namespace Pw
/-- Answers the calls `G'` with a state of its own and the calls `G`. -/
structure Front (G : Type) (RG : G → Type) (G' : Type) (RG' : G' → Type) where
  ω : Type
  init : ω
  step : ∀ q : G', ω → Comp G RG (RG' q × ω)

variable {Leak G G' α : Type} {RG : G → Type} {RG' : G' → Type} {M : Model Bytes H} (F : Front G RG G' RG')

abbrev Adv.R (M : Model Bytes H) (Leak) {G} (RG : G → Type) := SumR (SumR M.RE H) (SumR RG fun _ : Unit => List Leak)

/-- The adversary with the layer built in. -/
def Front.adv (A : Adv M Leak G' RG' α) : Adv M Leak G RG α :=
  Prod.fst <$> A.sim (R' := Adv.R M Leak RG) (fun
    | .inl q, w => (·, w) <$> Comp.ask (R := Adv.R M Leak RG) (.inl q)
    | .inr (.inl q), w => (F.step q w).subst fun q => Comp.ask (R := Adv.R M Leak RG) (.inr (.inl q))
    | .inr (.inr u), w => (·, w) <$> Comp.ask (R := Adv.R M Leak RG) (.inr (.inr u))) F.init

/-- A call with the number of the client's ledger and the time. -/
abbrev Timed (G : Type) (u t₀ t₁ : ℕ) := G × Fin u × Set.Icc t₀ t₁

def Weights.timed (w : Weights G) (u t₀ t₁) : Weights (Timed G u t₀ t₁) :=
  { w with key := (w.key ·.1), theft := (w.theft ·.1), own := (w.own ·.1), call := (w.call ·.1) }
end Pw
end Sylvanite
