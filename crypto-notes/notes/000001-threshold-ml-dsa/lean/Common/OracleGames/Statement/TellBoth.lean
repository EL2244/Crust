import Common.OracleGames.Statement.TellBase
import Common.Oracle
import Common.Prog
/-! # The rule Hide both ways

One-way to hiding bounds the difference of the roots of two chances in both directions, with the set hidden in one
world. Returns is the direction that ResistsOn leaves out. -/
noncomputable section
namespace Common
variable {Q X M α : Type} {R : Q → Type} {Y : X → Type}
/-- Each host whose set holds whole stems and is hidden at μ keeps the chance in world false near that in world true. -/
def Hide.Returns (β : X → X) (D : Hide.Player R Y α) (μ x e : ℝ) : Prop := ∀ (Z : Type) (V : Z → Type)
  (C : Hide.Host R Y V) out, C.Ok → (∀ s p, C.hit s (β p) = C.hit s p) → Hide.Hidden C μ →
  Near (Hide.chance C false D out) (Hide.chance C true D out) x e
namespace Tell
/-- The premise on asks of the claims with two worlds. -/
def Both (o : Q → Bool) (D : Player R α) (c m : ℝ) (β : Q → Q := id) : Prop :=
  Resists o D c m β ∧ ∀ μ, 0 ≤ μ → Hide.Returns (Prod.map id β) (Hide.playerLaw (asks o) D) μ (c * √μ) (m * μ)
/-- The bound on an event of chance γ once a set of share μ is hidden. -/
def sq (c m μ γ : ℝ) : ℝ := (c * √μ + √(m * μ + γ)) ^ 2
end Tell
end Common
