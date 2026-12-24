import Sylvanite.Spec.Final.Poprf
/-! Running an adversary of one model in another, by answering its own operations. -/
namespace Sylvanite.Final
open Model
variable {Q : Type} {R : Q → Type} {M M' : Model Q R} {G α Leak : Type} {RG : G → Type}

/-- Answers each operation of `M.E` by a program of `M'`. It keeps a state, which hash queries and
game calls neither read nor change. -/
structure Emul (M M' : Model Q R) where
  τ : Type
  init : τ
  step : ∀ e : M.E, τ → M'.Prog (M.RE e × τ)

namespace Emul
variable (X : Emul M M')

def onProg : ∀ q : M.E ⊕ Q, X.τ → M'.Prog (SumR M.RE R q × X.τ)
  | .inl e, t => X.step e t
  | .inr q, t => (·, t) <$> hon (Comp.ask q)

def onAdv : ∀ q : (M.E ⊕ Q) ⊕ G, X.τ → M'.Adv G RG (SumR (SumR M.RE R) RG q × X.τ)
  | .inl q, t => alone (X.onProg q t)
  | .inr q, t => (·, t) <$> call q

def prog (c : M.Prog α) : M'.Prog α := Prod.fst <$> c.sim X.onProg X.init

/-- The adversary with `X` built in. -/
def adv (A : M.Adv G RG α) : M'.Adv G RG α := Prod.fst <$> A.sim X.onAdv X.init

/-- Programs of weight at most `N` do not tell `M` from `M'` behind `X`, up to `ε`. -/
def Sound (w : M.E ⊕ Q → ℕ) (N : ℕ) (ε : ENNReal) : Prop :=
  ∀ (α : Type) (c : M.Prog α), c.Cost w N → Close ε (M.run c) (M'.run (X.prog c))

/-- An operation that counts for `n` hash queries is answered with at most `κ n`. -/
def Cheap (κ : ℕ) : Prop :=
  ∀ e t, (X.step e t).Cost (Sum.elim M'.cost fun _ => 1) (κ * M.cost e)

/-- The POPRF simulator `Y` for adversaries of `M'`, behind `X`: a simulator for adversaries of `M`. -/
def simulator {Q₀ R₀} {N : Model Q₀ R₀} (Y : Simulator M' N Leak) : Simulator M N Leak where
  σ := X.τ × Y.σ
  init := (X.init, Y.init)
  step
    | .inl q, s => (fun o => (o.1.1, o.1.2, o.2)) <$>
        (X.onProg q s.1).sim (fun q => Y.step (.inl q)) s.2
    | .inr q, s => (fun o => (o.1, s.1, o.2)) <$> Y.step (.inr q) s.2

end Emul

/-- Operations answered by programs over the hash oracle, as in `Model.extend`. `N` is any model
with these operations. -/
def Emul.ofHandler (N M' : Model Q R) {τ : Type} (h : ∀ e, τ → Comp Q R (N.RE e × τ)) (t₀ : τ) :
    Emul N M' := ⟨τ, t₀, fun e t => hon (h e t)⟩

end Sylvanite.Final
