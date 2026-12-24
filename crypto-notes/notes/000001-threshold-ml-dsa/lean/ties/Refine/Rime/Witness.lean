import Refine.Rime.Statement.Calls
import Refine.Rime.Witness.Outside
/-! # The laws on outside calls can be met -/
noncomputable section
namespace Rime.Tie.Witness
variable [Form]
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime Rime.Encoding Rime.Masked
open Common hiding fixed

/-- Each choice of functions and streams is computed by some instance of the outside calls. -/
def Met : Prop := ∀ (φ : Fns) {ρ : Row} (κ : Caps ρ.n) (O : Oracles φ κ), ∃ X : rime.Ext, Computes (X := X) φ O
theorem met : Met := fun φ _ _ O => ⟨outside φ O, outside_computes φ O⟩
theorem some_slice (b : Bytes) (h : b.length < 2 ^ 16) : ∃ s : Slice U8, bytes s.val = b := by
  have := usize_big
  obtain ⟨s, -, hs⟩ := spec_imp_exists (buffer_spec b (by omega))
  exact ⟨s, hs⟩
theorem gives {α β : Type} {r : Res α} {o : Option β} {w P y} (h : Matches r o w P) (e : o = some y) : Gives r (P · y) := by
  subst e; exact h
end Rime.Tie.Witness
