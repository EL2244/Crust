import Glaze.Game.Quantum.At228.Proof.Argument.Plan
import Common.Tools.Same
import Glaze.Game.Proof.Argument.Run
/-! # Programs on the table of digests, under fixed oracles for the challenges -/
namespace Glaze.Game.At228.Argument
export Glaze.Game.Argument (fixed_serve)
end Glaze.Game.At228.Argument
noncomputable section
namespace Glaze.Game.At228.Argument
open Common hiding Vec
open Function Classical
open scoped ENNReal
variable {Γ : Setting} {α β σ Q Z : Type} {R : Q → Type} {V : Z → Type}

variable (g : (z : Ora₃ Γ) → z.Ans) (k : Book Γ)
/-- The distribution of result and table. -/
def run (p : Pen Γ α) (k : Book Γ) : PMF (α × Book Γ) := fixed g (book p k)
theorem run_eq (p : Pen Γ α) : run g p k = lawWith (fun x s => fixed g (booking x s)) p k := fixed_serve ..
theorem run_same {p p' : Pen Γ α} (e : p.Same p') : run g p k = run g p' k := by rw [run_eq, run_eq, e]
theorem run_pure (a : α) : run g (pure a) k = .pure (a, k) := rfl
theorem run_seq (p : Pen Γ α) (f : α → Pen Γ β) : run g (p >>= f) k = (run g p k).bind fun r => run g (f r.1) r.2 := by
  simp only [run_eq, lawWith_seq]
theorem run_map (f : α → β) (p : Pen Γ α) : run g (f <$> p) k = (run g p k).map fun r => (f r.1, r.2) := by
  simp only [run_eq, lawWith_map]
theorem run_draw (l : PMF α) (f : α → Pen Γ β) : run g (sample l >>= f) k = l.bind fun a => run g (f a) k := rfl
theorem reading_seq (p : Code₃ Γ α) (f : α → Code₃ Γ β) : reading (p >>= f) = reading p >>= fun a => reading (f a) := via_bind ..
theorem reading_pure (a : α) : reading (pure a : Code₃ Γ α) = pure a := rfl
theorem reading_sample (l : PMF α) : reading (sample l : Code₃ Γ α) = sample l := rfl
theorem run_challenge {z : Ora₃ Γ} (h : IsChallenge z) (f : z.Ans → Pen Γ β) : run g (reading (ora₃ z) >>= f) k = run g (f (g z)) k := by
  have : run g (reading (ora₃ z)) k = .pure (g z, k) := by
    rw [run_eq, reading, ora₃, via_call, lawWith_call, booking, if_pos h]; rfl
  rw [run_seq, this, PMF.pure_bind]
/-- The table after a write. -/
def wrote (k : Book Γ) (z : Ora₃ Γ) (v : z.Ans) : Book Γ := ⟨update k.table z (some v),
  k.overLeaf ∨ (¬ k.overTop ∧ ¬ z matches .tree .. ∧ k.table z ≠ none), k.overTop ∨ (z matches .tree .. ∧ k.table z ≠ none)⟩
theorem run_write (z : Ora₃ Γ) (v : z.Ans) (f : Unit → Pen Γ β) : run g (writing z v >>= f) k = run g (f ()) (wrote k z v) := by
  have : run g (writing z v) k = .pure ((), wrote k z v) := by rw [run_eq, writing, lawWith_call]; cases z <;> rfl
  rw [run_seq, this, PMF.pure_bind]

end Glaze.Game.At228.Argument
