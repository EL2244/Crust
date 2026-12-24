import Refine.RimeOpen.Statement.Numbers
import Refine.RimeOpen.Proof.GameBound
import Rime.OpenForm.Witness.Idle
import Refine.RimeOpen.Witness.Stock
/-! # The premises of the bound with numbers hold at KMACXOF256 and ML-DSA-87, with a small right side -/
noncomputable section
namespace Rime.Tie.OpenTie.Code
open Common
/-- At 3 of 5 with two corrupt parties, five runs and 2^64 sessions, the premises and caps hold with the translated bodies of
KMACXOF256 and ML-DSA-87. For an idle adversary the right side at 2^128 hash calls and 2^92 messages is at most 2^-116. -/
def Premised : Prop := ∀ φ : Fns, ∃ ℓ ∈ lines, ℓ.t = 3 ∧ ℓ.n = 5 ∧ ∃ (κ : Caps (rowOf ℓ).n) (X : Tables φ.stock κ → rime.Ext), ∃ U i,
  κ.C.card = 2 ∧ (∀ g, Computes (X := keyed (X g)) φ.stock g.oracles) ∧
  Outer.Premises (W := φ.stock.world κ) U i (wire φ.stock κ) ⟨0, 5, 1, 2 ^ 69 - 1, 2 ^ 68, 2 ^ 64⟩ ∧ Outer.Capped (φ.stock.world κ) ∧
  ∀ win f, Outer.fewestTerms (w := wire φ.stock κ) win U i (toModel fun _ => pure f) (Outer.unit ℓ (2 ^ 128) (2 * 2 ^ 92)) ≤ 1 / 2 ^ 116
attribute [local irreducible] Rime.Tie.Fns.stock
set_option maxRecDepth 20000 in
theorem premised : Premised := fun φ => by
  obtain ⟨⟨t, n, a, b, c, d, e, f⟩, hℓ, ht, hn⟩ : ∃ ℓ ∈ lines, ℓ.t = 3 ∧ ℓ.n = 5 := by decide
  obtain rfl : t = 3 := ht
  obtain rfl : n = 5 := hn
  let κ : Caps (rowOf ⟨3, 5, a, b, c, d, e, f⟩).n := ⟨({0, 1} : Finset (Fin 5)), (2 : Fin 5), 1, 5, 2 ^ 70, 2 ^ 68, 2 ^ 64⟩
  choose X hX using fun g : Tables φ.stock κ => (Witness.stocked φ _ κ g.oracles).1
  have w := wired (φ := φ.stock) (κ := κ)
  refine ⟨_, hℓ, rfl, rfl, κ, X, ⟨({0, 1} : Finset (Fin 5)), rfl⟩, (2 : Fin 5), rfl, hX,
    ⟨show (2 : Fin 5) ∉ ({0, 1} : Finset (Fin 5)) by decide, Finset.Subset.refl _,
      by show (List.finRange 5).find? (· ∉ ({0, 1} : Finset (Fin 5))) = some 2; decide, Rime.Tie.Witness.stock_sound φ,
      ⟨⟨w.1.1, w.1.2, w.1.3⟩, w.1.4, w.1.5, w.2.1⟩, rfl, by simp [Outer.Covers, κ]⟩,
    by constructor <;> simp [κ], fun win f => ?_⟩
  rw [show 2 * 2 ^ 92 = 2 ^ 93 by norm_num]
  exact (Outer.Idle.sides (A := toModel fun _ => pure f) _ _ ⟨fun _ => trivial⟩ (show 3 < 5 by decide) le_rfl win (x := 103) (by norm_num [κ])).1.trans (by norm_num)
end Rime.Tie.OpenTie.Code
