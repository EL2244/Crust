import Rime.Counted.Proof.Library.Absorb.Base
noncomputable section
set_option linter.unusedVariables false
set_option synthInstance.checkSynthOrder false
namespace Cost.Circuit
open Shared.Games Shared.GamesRime Common Cost.Val Cost.Circuit.Ab
variable {L : Lent} {a g : ℕ} {A B P Q U X Y S : Ab} {b c f f' : Code} {i k m n n' w s : ℕ}

theorem gt_laid {u : Shape} {F : Need → ℕ × Need} (hu : B.Has u) (h : ∀ d, m + 1 + (F d).1 ≤ n) :
    ∃ x, laid u m F = some x ∧ B.Has x.out ∧ ∀ d, x.pre + (x.back d).1 ≤ n := ⟨_, rfl, hu, fun d => by
  have := h d
  dsimp only; split <;> omega⟩
section
variable {t : Shape} {z x y : Laid}
theorem lay_else (hz : lay L a g b t = some z) (e : z.out = .known (num 0)) (hy : lay L a g f' t = some y) :
    lay L a g (.ite b f f') t = laid y.out (z.pre + y.pre) y.back := by
  simp only [lay, hz, hy, e, Option.bind_eq_bind, Option.bind_some]
theorem lay_then (hz : lay L a g b t = some z) (c : ∀ w p q, z.out ≠ .cell w p q) (e : z.out.value ≠ some (num 0))
    (hx : lay L a g f t = some x) : lay L a g (.ite b f f') t = laid x.out (z.pre + x.pre) x.back := by
  simp only [lay, hz, hx, Option.bind_eq_bind, Option.bind_some]
  split
  · exact absurd ‹_› (c _ _ _)
  · rename_i q; rw [q] at e; exact absurd rfl e
  · rename_i q; rw [q] at e; exact absurd rfl e
  · rfl
theorem lay_both {p q : Shape} (hz : lay L a g b t = some z) (e : z.out = .cell w p q) (hx : lay L a g f t = some x)
    (hy : lay L a g f' t = some y) : lay L a g (.ite b f f') t = laid (x.out.join y.out)
      (z.pre + x.pre + y.pre + (x.out.join y.out).text + min x.out.text y.out.text) fun d =>
        ((z.back (.part (w + 1) .none .none)).1 + (x.back ((x.out.join y.out).trim d)).1 + (y.back ((x.out.join y.out).trim d)).1 + w + 1 +
          (x.out.join y.out).reads d, (z.back (.part (w + 1) .none .none)).2.union
            ((x.back ((x.out.join y.out).trim d)).2.union (y.back ((x.out.join y.out).trim d)).2)) := by
  simp only [lay, hz, hx, hy, e, Option.bind_eq_bind, Option.bind_some]
end
end Cost.Circuit
