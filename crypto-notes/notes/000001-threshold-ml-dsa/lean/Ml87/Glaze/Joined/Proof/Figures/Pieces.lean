import Ml87.Glaze.Joined.Proof.Figures.Program
-- A copy of `Glaze.Joined.Proof.Figures.Pieces` at the constants of ML-DSA-87.
/-! # The check of a row in pieces, so that each run of the kernel stays small -/
namespace Glaze.Game.Joined.Qty
open Glaze.Game.Qty

/-- The sizes at 61 points from `s` on agree with the list. -/
def Part (l : List ℕ) (a s : ℕ) (sizes : List ℕ) : Prop := (forceL (scaled l) fun l => (List.range' s 61).map fun j => sizeAt l a (4 * j)) = (sizes.drop s).take 61
instance (l : List ℕ) (a s : ℕ) (sizes : List ℕ) : Decidable (Part l a s sizes) := inferInstanceAs (Decidable (_ = _))
theorem sizes_of {l : List ℕ} {a : ℕ} {sizes : List ℕ} (len : sizes.length = 244) (p₀ : Part l a 0 sizes) (p₁ : Part l a 61 sizes)
    (p₂ : Part l a 122 sizes) (p₃ : Part l a 183 sizes) : (List.range 244).map (fun j => sizeAt (scaled l) a (4 * j)) = sizes := by
  simp only [Part, forceL_eq] at p₀ p₁ p₂ p₃
  rw [show List.range 244 = List.range' 0 61 ++ (List.range' 61 61 ++ (List.range' 122 61 ++ List.range' 183 61)) by decide +kernel,
    List.map_append, List.map_append, List.map_append, p₀, p₁, p₂, p₃, List.take_of_length_le (l := sizes.drop 183) (by simp [len]),
    show 183 = 122 + 61 from rfl, ← List.drop_drop, List.take_append_drop, show 122 = 61 + 61 from rfl, ← List.drop_drop,
    List.take_append_drop, List.drop_zero, List.take_append_drop]
/-- All checks of the row with the number `n`. -/
structure Passed (n : ℕ) (X : Choice) (t₀ t₁ t₂ sizes : List ℕ) (v v' : Fin 3 → ℕ) : Prop where
  valid : X.up.valid = true ∧ X.down.valid = true
  tables : X.up.coefs 0 21 = t₀ ∧ X.up.coefs 21 21 = t₁ ∧ X.up.coefs 42 21 = t₂ ∧ t₀.length = 270 ∧ t₁.length = 270 ∧ t₂.length = 270
  parts : X.down.part 0 X.a₁ X.a₃ (v 0) (v' 0) = true ∧ X.down.part 21 X.a₁ X.a₃ (v 1) (v' 1) = true ∧ X.down.part 42 X.a₁ X.a₃ (v 2) (v' 2) = true
  sized : (List.range 244).map (fun j => sizeAt (scaled (add₃ t₀ t₁ t₂)) X.a (4 * j)) = sizes
  row : ∀ L ∈ lines, L.number = n → rowWith L X (scaled (add₃ t₀ t₁ t₂)) sizes (mkRat (v 0 + v 1 + v 2 + 15 : ℕ) (3 ^ 16)) (mkRat (v' 0 + v' 1 + v' 2 + 15 : ℕ) (3 ^ 16)) = true

end Glaze.Game.Joined.Qty
