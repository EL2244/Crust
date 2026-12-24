import Ml87.ShortLived.Statement.Many
import Ml87.ShortLived.Proof.Late
-- A copy of `ShortLived.Proof.ManyLate` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # Continuations that agree on the leaves of a program

If two continuations are `Same` on each value that a program can return, then the program followed by one is `Same` as
the program followed by the other (`same_leaves`). -/
noncomputable section
namespace ShortLived.Many
open Common Common.Ladder Classical Function
variable (S : Signer)

/-! ## The lemma -/
variable {S}
theorem same_leaves {γ β : Type} {X : γ → Prop} {p : Prg γ} {f f' : γ → Prg β} (hp : Leaves X p)
    (e : ∀ y, X y → Same (f y) (f' y)) : Same (p >>= f) (p >>= f') :=
  (Same.of_eq (bind_congr_leaves (f' := fun y => if X y then f y else f' y) hp fun y h => (if_pos h).symm)).trans
    (Same.right _ fun y => by split_ifs with h; exacts [e y h, Same.refl _])
variable (a : Rho × Mat) (U : ℕ) {α β : Type}
end ShortLived.Many
