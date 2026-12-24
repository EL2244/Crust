import Rime.Counted.Proof.Plan
open Cost
noncomputable section
namespace Rime.Counted.Join
open Rime Finset
def Above (c' c : ℕ → ℕ) : Prop := c' 3 ≤ c 3 ∧ (∀ i < 8, c' (46 + i) ≤ c (46 + i)) ∧ ∀ j < 2, ∀ n < 76,
  if 4 ≤ n ∧ (n - 4) % 12 = 0 then c (60 + 80 * j + n) ≤ c' (60 + 80 * j + n) else c' (60 + 80 * j + n) ≤ c (60 + 80 * j + n)
instance {c' c} : Decidable (Above c' c) := by unfold Above; infer_instance
variable {c' c : ℕ → ℕ} (h : Above c' c) {x : Caps}
include h
theorem Above.steps (y : Prices) {j : ℕ} (hj : j < 2) (ℓ : ℕ) : Counted.steps y c' j ℓ ≤ Counted.steps y c j ℓ := by
  have e (i) (l : i < 4) : c' (46 + i + 4 * j) ≤ c (46 + i + 4 * j) := by
    have := h.2.1 (i + 4 * j) (by omega); rwa [← Nat.add_assoc] at this
  have a := e 0 (by omega); have b := e 1 (by omega); have d := e 2 (by omega); have f := e 3 (by omega)
  unfold Counted.steps; gcongr
theorem Above.units {j : ℕ} (hj : j < 2) (a g w p : ℕ) : Counted.units c' a g j w p ≤ Counted.units c a g j w p := by
  have e (n) (l : n < 76) (u : ¬ (4 ≤ n ∧ (n - 4) % 12 = 0)) : c' (60 + 80 * j + n) ≤ c (60 + 80 * j + n) := by
    have := h.2.2 j hj n l; rwa [if_neg u] at this
  unfold Counted.units
  refine Nat.add_le_add ?_ (sum_le_sum fun t ht => ?_)
  · have := e 0 (by omega) (by omega); have := e 1 (by omega) (by omega); have := e 2 (by omega) (by omega); have := e 3 (by omega) (by omega)
    gcongr
  have ht := mem_range.1 ht
  have s := h.2.2 j hj (4 + 12 * t + 0) (by omega); rw [if_pos (by omega)] at s
  have f (n) (l : 0 < n ∧ n < 11) := e (4 + 12 * t + n) (by omega) (by omega)
  have := f 1 (by omega); have := f 2 (by omega); have := f 3 (by omega); have := f 4 (by omega); have := f 5 (by omega)
  have := f 6 (by omega); have := f 7 (by omega); have := f 8 (by omega); have := f 9 (by omega); have := f 10 (by omega)
  dsimp only
  split_ifs with u u'
  · exact le_rfl
  · exact Nat.zero_le _
  · omega
  · gcongr
theorem Above.ans {I' Q' α' : Type} [Data Q'] {R' : Q' → Type} [∀ z, Data (R' z)] {i s} {X : Chain x I' R' α'} [Merges x X.V] {lay at₀ view φ}
    (A : AnsCert x i s c' X lay at₀ view φ) : AnsCert x i s c X lay at₀ view φ := fun a b d => by
  obtain ⟨thin, k, h₁, h₂, h₃, h₄, h₅⟩ := A a b d
  refine ⟨thin, k, h₁, h₂.mono h.1, h₃, h₄, fun D y θ t v hv => ⟨fun z => ((h₅ D y θ t v hv).1 z).mono fun _ _ _ u =>
    ⟨u.1, u.2.trans (h.steps y (by rcases z with _ | _ <;> simp [kind]) _)⟩, fun j hj a' g w => ?_⟩⟩
  obtain ⟨u, l, m⟩ := (h₅ D y θ t v hv).2 j hj a' g w
  exact ⟨u, l, fun e => (m e).trans (h.units hj ..)⟩
end Rime.Counted.Join
