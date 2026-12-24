import MoulinUnaided.Proof.Shared.QuIdle
import MoulinUnaided.Whole.Committee
noncomputable section
open Classical Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join MoulinUnaided.Whole.Draws MoulinUnaided.Whole.Draws.Quit
open Common (Game)
open Shared.Gauss (selfTarget)
open Moulin.Proof.Chain (toKey toSis mlwe)
namespace MoulinUnaided.Whole.Committees
variable {G : Setup}
def Lined (k : Kit G) : Prop := G.R ≤ 2 ^ 23 ∧ G.Rh ≤ 2 ^ 22 ∧ G.B ≤ 2 ^ 64 ∧ G.N ≤ 2 ^ 64 ∧ G.coins ≤ 2 ^ 30 ∧ k.nb ≤ 2 ^ 64
def Idle {I Q α : Type} {R : Q → Type} (Γ : Game I R α) (o : Q → Bool) (n : ℕ) (P : (I → Prog Q R α) → Prop)
    (y : (I → Prog Q R α) → ℝ) : Prop := Nonempty (Marking Empty Unit Γ) ∧ ∀ (ι : Type) [Fintype ι] (m : Marking ι Unit Γ),
  Fintype.card ι ≤ 2 ^ 100 → Twofold (· = m) o P ((n + 1) * (0.83 / 2 ^ 64)) y

end MoulinUnaided.Whole.Committees
