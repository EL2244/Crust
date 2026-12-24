import Ml87.Common.Ladder.Statement.Forgery
import Ml87.Common.Ladder.Proof.Law
import Ml87.Common.Ladder.Proof.Ring
-- A copy of `Common.Ladder.Proof.Verify` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # `recompute` and `challengeOf` as sequences of hash calls -/
noncomputable section
namespace Common.Ladder
open Classical Finset Function
open scoped ENNReal
variable {Q α β σ : Type} {R : Q → Type}

section Unfold
variable (hash : Bytes → Prog Q R Out) (k : PK) (m : Bytes) (s : Sig)
theorem recompute_eq : recompute hash k m s =
    digest hash k m >>= fun mu => hash s.ct >>= fun o => pure (mu, w1At k s o, sampleInBall o) := rfl
theorem challengeOf_eq (mu : Bytes) (w1) : challengeOf hash mu w1 =
    hash (mu ++ w1Encode w1) >>= fun o => hash (take 64 o) >>= fun o' => pure (take 64 o, sampleInBall o') := rfl
variable {hash} {o : Q → Bool} {c : ℕ} (hc : ∀ y, (hash y).Calls o c)
include hc
end Unfold

section Support
variable {h : (x : Q) → σ → PMF (R x × σ)}
end Support

variable {W : World}
section Random
variable {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z))
end Random
end Common.Ladder
