import Moulin.Proof.Engine.TossTidyBase
import MoulinUnaided.Proof.Whole.Coins.RealFourIdle
import MoulinUnaided.Whole.Coins.Both
import MoulinUnaided.Whole.Pairwise.Prf
noncomputable section
namespace MoulinUnaided.Whole.Draws.Quit
open Classical Shared.Games Common Shared.Gauss
variable {ι I Q α : Type} {R : Q → Type} [Fintype ι] {Γ : Game I R α}
def Twofold (text : Marking ι Unit Γ → Prop) (o : Q → Bool) (P : (I → Prog Q R α) → Prop) (c : ℝ)
    (y : (I → Prog Q R α) → ℝ) : Prop :=
  ∃ m, text m ∧ ∀ (B B' ι' : Type) [Fintype B] [Nonempty B] [Fintype B'] [Nonempty B'] [Fintype ι'] K K' name,
    Fintype.card ι' ≤ 2 ^ 100 → ∃ m' : Marking ι' Unit (counted (m.hashed K (exact B)) (marked o)), Named name m' ∧
    let W : Hops Γ o := ⟨setting m B K, setting m' B' K'⟩
    ∃ F, W.Capped F ∧ Full W.T (marked o) F ∧ P (W.behind F) ∧
      c + 1.002 * (y (W.behind F) + Fintype.card W.S.ι * W.S.K * W.S.δ + Fintype.card W.T.ι * W.T.K * W.T.δ) < 2 * c
end MoulinUnaided.Whole.Draws.Quit
