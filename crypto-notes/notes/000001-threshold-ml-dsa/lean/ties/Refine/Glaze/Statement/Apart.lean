import Refine.Glaze.Statement.Parts.Latent
import Refine.Glaze.Statement.Parts.Nonce
import Refine.Glaze.Statement.Parts.Score
/-! # The draws of one call read disjoint bytes -/
noncomputable section
namespace Refine.Glaze

/-- A draw reads forward, and depends only on the bytes from its first place to the place where it ends. -/
def Local {α : Type} (d : Flow → ℕ → Option (α × ℕ)) : Prop := ∀ f i x j, d f i = some (x, j) →
  i ≤ j ∧ ∀ f' : Flow, (∀ n, i ≤ n → n < j → f' n = f n) → d f' i = some (x, j)

/-- **The crate's samplers are local.** Pool1, Commit and Score start each draw at the place where the last one ended
(Pool.make, Drew, Pool.score). So fixed values, seeds, salts and secrets, the pad seed, latents and nonces, and dithers read
disjoint bytes of their streams. -/
def Apart : Prop := Local Sample.fix ∧ (∀ x s r, Local fun f i => some (Sample.latent x s r f i)) ∧
  (∀ l k t A cell g, Local (Nonce.build (l := l) (k := k) t A cell g)) ∧ ∀ θ, Local (Score.dithered θ)

end Refine.Glaze
