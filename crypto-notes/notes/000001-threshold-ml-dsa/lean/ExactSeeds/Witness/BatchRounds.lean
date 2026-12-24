import ExactSeeds.Statement.Rounds
/-! # Witnesses for the steps of a batch -/
noncomputable section
namespace ExactSeeds.Witness
open Classical Common Function ExactSeeds.Batch ExactSeeds.Protocol

variable {N : ℕ} {G : Program N} {Δ : Dealing G} {Q₀ Q σ : Type} {R₀ : Q₀ → Type} {R : Q → Type}

/-- In a batch that has begun and not gone on, a true entry of a new family is taken and shows what has opened by then. A false
tie, or a false public value, has the effect of a spoil. Once all families are entered, the true values let the batch go on. -/
theorem stepsPlay (A : Mat) (back : Back Δ R₀ R σ) (d : Desk Δ) (s : σ) (b : ℕ) (z : Note Δ) (hd : d.gone b = false)
    (hz : d.note b = some z) :
    (∀ F y given, ¬ z.Has F → (F = .round → z.Has .nonce) →
      let z' : Note Δ := { z with named := update z.named F (some y) }
      let o := (back.opened z' s).upTo z'.Has
      steps A back (.inr (.enter b F y given)) (d, s) =
        if given = z.seen ∧ Δ.Tie z.r z.pieces F y (if F = .round then z.seen.diff else 0) then
          pure (.inr o, { d with note := update d.note z.b (some { z' with seen := o }) }, s)
        else steps A back (.inr (.outer (.spoil b))) (d, s)) ∧
    (∀ given ≠ z.seen, steps A back (.inr (.finish b given)) (d, s) = steps A back (.inr (.outer (.spoil b))) (d, s)) ∧
    ((∀ F, z.Has F) → ∀ s', back.base (.inr (.go z.b (z, z.seen) (Δ.known z.pieces).named)) s = pure (.done, s') →
      steps A back (.inr (.finish b z.seen)) (d, s) = pure (.inl .done, { d with gone := update d.gone z.b true }, s')) := by
  refine ⟨fun F y given h h' => ?_, fun given h => ?_, fun h s' e => ?_⟩
  · have : ¬ (z.Has F ∨ F = .round ∧ ¬ z.Has .nonce) := fun c => c.elim h fun c => c.2 (h' c.1)
    simp only [steps, hd, hz, Option.elim_some, Bool.false_eq_true, if_false, if_neg this]
  · simp only [steps, hd, hz, Option.elim_some, Bool.false_eq_true, if_false, if_pos h]
  · simp only [steps, hd, hz, Option.elim_some, Bool.false_eq_true, if_false, ne_eq, not_true, if_pos h, e]
    rfl
end ExactSeeds.Witness
