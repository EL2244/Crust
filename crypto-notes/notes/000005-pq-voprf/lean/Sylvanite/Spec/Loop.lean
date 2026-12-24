import Sylvanite.Spec.Oracle
/-! Loops without a bound on their rounds. -/
namespace Sylvanite.Comp
variable {Q σ α : Type} {R : Q → Type}

/-- `a` is the result on some path. -/
protected def Gives : Comp Q R α → α → Prop
  | .pure b, a => b = a
  | .query _ k, a => ∃ r, (k r).Gives a
  | .sample _ k, a => ∃ b, (k b).Gives a

open Classical in
/-- Repeats `round` for as long as it gives a next state. The result is `none` if a round gives `none`, and at once
if some path does not end. -/
noncomputable def loop (round : σ → Comp Q R (Option (σ ⊕ α))) (s : σ) : Comp Q R (Option α) :=
  if ends : Acc (fun t s => (round s).Gives (some (.inl t))) s then
    ends.rec fun s _ again => round s >>= fun
      | some (.inl t) => if h : (round s).Gives (some (.inl t)) then again t h else .pure none
      | some (.inr a) => .pure (some a)
      | none => .pure none
  else .pure none

end Sylvanite.Comp
