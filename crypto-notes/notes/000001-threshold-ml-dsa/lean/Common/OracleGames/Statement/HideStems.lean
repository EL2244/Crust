import Common.OracleGames.Statement.Rules
import Common.Prog
/-! # The rule Hide for sets that hold whole stems

A stem map β sends each point to a point that stands for its group, such as all calls of one stream under one key. Such
a map is idempotent. ResistsOn is Hide.Resists for the hosts whose set holds a point if and only if it holds the point's
stem, so it asks less of the player. The gain comes from a quantum query that reads many points of one stem at once. -/
noncomputable section
namespace Common.Hide
variable {Q X α : Type} {R : Q → Type} {Y : X → Type}
def ResistsOn (β : X → X) (D : Player R Y α) (μ x e : ℝ) : Prop := ∀ (Z : Type) (V : Z → Type) (C : Host R Y V) out,
  C.Ok → (∀ s p, C.hit s (β p) = C.hit s p) → Hidden C μ → Near (chance C true D out) (chance C false D out) x e
end Common.Hide
