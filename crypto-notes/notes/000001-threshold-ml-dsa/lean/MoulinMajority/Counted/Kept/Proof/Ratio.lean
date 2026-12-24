import MoulinMajority.Counted.Kept.ForgeryNumbers
import MoulinMajority.Counted.Kept.Proof.Form
import MoulinMajority.Counted.Proof.Forgery.AnsCode
open MoulinMajority.Counted.Forgery
set_option exponentiation.threshold 1100
set_option linter.unusedVariables false
namespace MoulinMajority.Counted.Kept.Numbers
variable {c : ℕ → ℕ} {j k e₀ e₁ e₂ e₃ e₄ e₅ e₆ e₇ e₈ e₉ e₁₀ e₁₁ e₁₂ e₁₃ e₁₄ : ℕ} {t e : List ℕ}
instance : Decidable (Row c j t e) := by unfold Row; infer_instance
instance : Decidable (Ans.Row c j e) := by unfold Ans.Row; infer_instance
instance : Decidable (Step c j k) := by unfold Step; infer_instance
theorem end_of (h : Row c j t [e₀, e₁, e₂, e₃, e₄, e₅, e₆, e₇, e₈, e₉, e₁₀, e₁₁, e₁₂, e₁₃, e₁₄])
    (f : ∀ w ≤ 1081 * (j - 2 + 1), (j = 1 → w = 257) → ∀ p, 20 * (e₀ + e₁ * w + e₂ * 32 + (e₃ + e₄ * 125) * 125 +
      (if 2 < j ∧ 9 < p then 2 else 1) * (e₅ * 148000 + e₆ * 148000 * ((w + e₇) / 1088)) +
      (if w ≤ e₈ then (e₉ + e₁₀ * 125) * 125 + e₁₁ * 148000 else 0) + (e₁₂ + e₁₃ * 125 + e₁₄ * 148000) * (p - 1)) ≤
      (k - 10) * 148000 * max 1 p) : End c j k := fun a ha w hw h1 ℓ hℓ p => by
  have := Nat.size_le.2 hℓ
  refine le_trans ?_ (f w hw h1 p)
  rw [h.ends]
  split_ifs <;> gcongr
variable {s₀ s₁ s₂ u₀ u₁ r₀ r₁ r₂ r₃ c₀ c₁ c₂ p₀ p₁ p₂ q : ℕ}
theorem whole_of (h : Ans.Row c j [s₀, s₁, s₂, u₀, u₁, r₀, r₁, r₂, r₃, c₀, c₁, c₂, p₀, p₁, p₂, q])
    (f : ∀ u v w ℓ, ℓ = 8 * (u + v + w) + (j - 2 + 1) → (j < 4 → u = 0) → (j < 3 → v = 0) → (j = 1 → w = 32) → ∀ p,
      20 * (u₀ + u₁ * ℓ + (if ℓ < q then 0 else (r₀ + r₁ * min ℓ r₂ + r₃ * 125) * 125) +
        (if 2 < j ∧ 9 < p then 2 else 1) * (c₀ * 148000 + c₁ * 148000 * ((ℓ + c₂) / 1088)) + (p₀ + p₁ * 125 + p₂ * 148000) * (p - 1)) ≤
      (k - 10) * 148000 * (u / 136 + v / 136 + w / 136 + max 1 p)) : Whole c j k := fun a ha u v w hu hv hw p => by
  refine le_trans ?_ (f u v w _ rfl hu hv hw p)
  rw [h.units]
  split_ifs <;> gcongr
theorem upkeep_lt {x : Caps} {m e n g : ℕ} (h : x.M ≤ 2 ^ m) (hg : g ≤ 2 ^ e)
    (f : (2 ^ e / 1088 + 6) * (c 4 + c 5 * (2 ^ m + 1) + 2 ^ m * c 6) < n) : (g / 1088 + 6) * upkeep x c < n :=
  lt_of_le_of_lt (by unfold upkeep room; gcongr) f
end MoulinMajority.Counted.Kept.Numbers
