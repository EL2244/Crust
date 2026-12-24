import Common.Hops.Statement.Boxes
/-! # Gains with the rule on reprogramming one point a call

`Rules` adds to `Gains` the bound of the game `Reprogram`, in which the mean of the sum of the largest masses is what counts. -/
noncomputable section
namespace Common
open Classical
variable {I Q α : Type} {R : Q → Type}

structure Rules extends Gains where (set : (k n m : ℕ) → ℝ → ℝ)
def Rules.Bounds (v : Rules) (o : Q → Bool) (A : I → Prog Q R α) : Prop := v.toGains.Bounds o A ∧
  ∀ (k n m : ℕ) μ, 0 ≤ μ → Reprogram.Resists (Frame.mark o) (framed A) k n m μ (v.set k n m μ)
def Rules.under (v : Rules) (c : ℕ → ℕ) (n₀ : ℕ) : Rules := ⟨v.toGains.under c n₀, fun k n => v.set (c k) (n + k * n₀)⟩
def Rules.counted (q : ℕ) : Rules := ⟨Gains.counted q, fun k n _ μ => (k * q + n) * μ⟩
def Rules.quantum (q d h : ℕ) : Rules := ⟨Gains.quantum q d h, fun k n m μ => let s : ℝ := k * q + (n + k * h)
  min (√(m * s * μ) + s * μ / 2) (√(s * μ) + 2 * s * μ)⟩
/-- The rules pass through a layer. -/
def Hop.RulesPass : Prop := ∀ (I Q α I' Q' α' : Type) (R : Q → Type) (R' : Q' → Type) (L : Layer I R α I' R' α') o o' c,
  L.Profile o o' c → Nonempty L.σ → ∀ A (v : Rules) n₀, L.Own o (onBelow o') A n₀ → v.Bounds o A →
    (v.under c n₀).Bounds o' (L.run A)
/-- Classical programs with `q` calls and quantum adversaries meet the rules. -/
def Hop.RulesMeet : Prop := ∀ (I Q α : Type) (R : Q → Type) (o : Q → Bool),
  (∀ (A : I → Prog Q R α) q, (∀ i, Law.Calls o (A i) q) → (Rules.counted q).Bounds o A) ∧
  ∀ (A : Quantum.Attacker I Q R α) q d h, A.Caps o 1 q d h → (Rules.quantum q d h).Bounds o A.shadow
end Common
