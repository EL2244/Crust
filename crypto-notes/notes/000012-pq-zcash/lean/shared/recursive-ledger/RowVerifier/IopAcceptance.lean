import TowerProofs.IopCompilation
/-! Acceptance of an IOP (after its one commitment) on a list of messages and cells; O i s = column i opens to s. -/
namespace TowerProofs.SqueezeOracle
variable {Msg Cell S α : Type}
inductive Run (O : ℕ → S → Prop) : IOP Msg Cell S α → List (Msg ⊕ Cell) → α → Prop
  | ret {a} : Run O (.ret a) [] a
  | send {n k m l a} : Run O (k m) l a → Run O (.send n k) (.inl m :: l) a
  | coin {n k c l a} : Run O (k c) l a → Run O (.coin n k) (.inr c :: l) a
  | read {i k s l a} : O i s → Run O (k s) l a → Run O (.read 0 i k) l a
/-- message, empty nonce message e, cell -/
def tri (e : Msg) (l : List (Msg × Cell)) : List (Msg ⊕ Cell) := l.flatMap fun x => [.inl x.1, .inl e, .inr x.2]
end TowerProofs.SqueezeOracle
