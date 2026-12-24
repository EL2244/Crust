import RangeKeys.Statement.HashedShapesPlain
import RangeKeys.Proof.HashedPlain
import RangeKeys.Proof.HashedShapesTop
/-! # The bounds with shapes at the plain encodings -/
noncomputable section
namespace RangeKeys.Hashed.Plain
open Common ShortLived RangeKeys.Lists Classical Finset Function

theorem kinds_fit (G : Setting) (row : Row) (hr : G.OnRow row) (r : ℕ) : ((kinds row r).dealing G).Fit := fun a => by
  refine Eq.trans ?_ (Sampler.fits G row hr r a)
  congr 1
  funext b
  show (if _ then _ else _ : Sampler.Blocks → Pair) b = if _ then _ else _
  split <;> rfl
theorem shapedAtRows_of (l : Lazy.Draws) (a : HashedShapes.AtRows) : ShapedAtRows := by
  intro G w s row hr size most repeats pre hU B 𝒜 k n m t hA hk ht ht' ℬ
  have f := fit s size most pre
  have e := (l _ B _ s.cut _ w f ℬ).2 n m ((HashedShapes.reduces _ _ _ 𝒜).2.1 n m hA) row.widths
  obtain ⟨u, v⟩ := a _ B _ s.cut _ w f (kinds_fit (setting G) row hr repeats) row hr hU 𝒜 k n m t hA hk ht ht'
  rw [(e ..).1, one_mul, ← add_assoc (forged _)] at u
  rw [(e ..).2, one_mul, ← add_assoc (forged _)] at v
  exact ⟨u, v⟩
theorem shapedAtRowsQuantum_of (l : Lazy.Draws) (a : HashedShapes.AtRowsQuantum) : ShapedAtRowsQuantum := by
  intro G w s row hr size most repeats pre hU B 𝒜 k d h n m t caps hA ht hd ht' ℬ
  have f := fit s size most pre
  have e := (l _ B _ s.cut _ w f ℬ).2 n m ((HashedShapes.reduces _ _ _ 𝒜.shadow).2.1 n m hA) row.widths
  obtain ⟨u, v⟩ := a _ B _ s.cut _ w f (kinds_fit (setting G) row hr repeats) row hr hU 𝒜 k d h n m t caps hA ht hd ht'
  rw [(e ..).1, ← add_assoc (forged _)] at u
  rw [(e ..).2, ← add_assoc (forged _)] at v
  exact ⟨u, v⟩
end RangeKeys.Hashed.Plain
