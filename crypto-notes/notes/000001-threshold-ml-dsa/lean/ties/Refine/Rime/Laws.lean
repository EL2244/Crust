import Refine.Rime.Statement.Outside
/-! # The three outside calls of shaped nonces need no law -/
noncomputable section
namespace Rime.Tie.Laws
open Aeneas Aeneas.Std Result Rust rime

/-- The calls `X`, with any three calls in the place of those of shaped nonces. -/
@[reducible] def reshaped (X Y : rime.Ext) : rime.Ext :=
  { X with
    shaped_math_key_check := Y.shaped_math_key_check, shaped_math_short_table := Y.shaped_math_short_table
    shaped_constants := Y.shaped_constants }

/-- `Computes` holds whatever these calls do, so each claim under it holds also where they panic. -/
theorem free (Y X : rime.Ext) (φ : Fns) {ρ κ} (O : Oracles φ (ρ := ρ) κ) (h : Computes (X := X) φ O) :
    Computes (X := reshaped X Y) φ O :=
  let ⟨a, b, c, d, e, f, g, i, j, k, l⟩ := h; @Computes.mk (reshaped X Y) _ _ _ _ a b c d e f g i j k l

/-- The two translated functions that hold these calls do not reach them outside the suites of shaped nonces. -/
theorem unreached (X Y : rime.Ext) :
    (∀ row a x, params.Suite.shaped row.suite = ok false → @piece.short (reshaped X Y) row a x = @piece.short X row a x) ∧
    ∀ s d b r, @session.Signer.recover X s d b = ok r → (∀ x, r = .Ok x → params.Suite.shaped x.g.row.suite = ok false) →
      ∃ e, @shaped.ShapedSigner.recover X s d b = ok (.Err e) := by
  refine ⟨fun row a x h => ?_, fun s d b r e h => ?_⟩
  · unfold piece.short; simp only [h, bind_tc_ok, Bool.false_eq_true, if_false]
  · unfold shaped.ShapedSigner.recover
    rw [e]
    rcases r with x | c
    · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, h x rfl, Bool.false_eq_true, if_false]; exact ⟨_, rfl⟩
    · exact ⟨c, by simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]⟩
end Rime.Tie.Laws
