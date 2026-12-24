import Refine.RimeOpen.Statement.Bound
import Refine.RimeOpen.Witness.Stock
/-! # The premises of the bound hold at KMACXOF256 and ML-DSA-87 -/
noncomputable section
namespace Rime.Tie.OpenTie.Code
open Classical Common Finset
/-- At each line, with the bodies of F and ML-DSA-87 and T - 1 corrupt parties, the premises of Bounded hold for 2^24 runs, one
run of the party h, 2^69 offers, 2^68 commitments and 2^64 sessions. -/
def Met : Prop := ∀ (φ : Fns), ∀ ℓ ∈ lines, ∃ (κ : Caps (rowOf ℓ).n) (code : Tables φ.stock κ → rime.Ext),
  (∀ g, ∃ X, code g = keyed X) ∧ (∀ g, Computes (X := code g) φ.stock g.oracles) ∧ #κ.C = ℓ.t - 1 ∧
  ∃ (U : PieceSet (G φ.stock κ)) (i : Fin ℓ.n) (y : Bound.Choice), Bound.Fit U i ∧ y.Ok ∧
    Outer.Covers (φ.stock.world κ) ⟨0, 2 ^ 24, 1, 2 ^ 69, 2 ^ 68, 2 ^ 64⟩
theorem shape : ∀ ℓ ∈ lines, ∃ (C : Finset (Fin ℓ.n)) (h : Fin ℓ.n), #C = ℓ.t - 1 ∧ h ∉ C ∧ (List.finRange ℓ.n).find? (· ∉ C) = some h := by
  simp only [lines, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide
attribute [local irreducible] Rime.Tie.Fns.stock
set_option maxRecDepth 20000 in
theorem met : Met := fun φ ℓ hℓ => by
  obtain ⟨C, h, c, hh, f⟩ := shape ℓ hℓ
  let κ : Caps (rowOf ℓ).n := ⟨C, h, 1, 2 ^ 24, 2 ^ 71, 2 ^ 68, 2 ^ 64⟩
  choose X hX using fun g : Tables φ.stock κ => (Witness.stocked φ ℓ κ g.oracles).1
  exact ⟨κ, fun g => keyed (X g), fun g => ⟨_, rfl⟩, hX, c, ⟨C, c⟩, h, ⟨1024, 2 ^ 18, 480⟩, ⟨hh, Subset.refl _, f, by simp [κ],
    fun x c m r s e => Rime.Tie.Witness.stock_sound φ x c m r s e⟩, by norm_num [Bound.Choice.Ok], by simp [Outer.Covers, κ]⟩
end Rime.Tie.OpenTie.Code
