import Ml87.Glaze.Centred.Game.Proof.Argument.Plan
import Ml87.Glaze.Common.Tools.Same
-- A copy of `Glaze.Centred.Game.Proof.Argument.Run` at the constants of ML-DSA-87.
/-! # Programs on the table of digests, under fixed oracles for the challenges -/
noncomputable section
namespace Glaze.Game.Argument
open Common hiding Vec
open Function Classical
open scoped ENNReal
variable {Γ : Setting} {α β σ Q Z : Type} {R : Q → Type} {V : Z → Type}

theorem fixed_seq (g : (z : Z) → V z) (p : Prog Z V α) (f : α → Prog Z V β) : fixed g (p >>= f) = (fixed g p).bind fun a => fixed g (f a) := by
  induction p with
  | ret a => exact (PMF.pure_bind a fun a => fixed g (f a)).symm
  | draw l k ih => exact (congrArg l.bind (funext ih)).trans (PMF.bind_bind ..).symm
  | ask x k ih => exact ih _
theorem fixed_map (g : (z : Z) → V z) (f : α → β) (p : Prog Z V α) : fixed g (f <$> p) = (fixed g p).map f := fixed_seq g p _
theorem fixed_sample (g : (z : Z) → V z) (l : PMF α) : fixed g (sample l : Prog Z V α) = l := PMF.bind_pure l
theorem fixed_pure (g : (z : Z) → V z) (a : α) : fixed g (pure a : Prog Z V α) = .pure a := rfl
theorem fixed_serve (g : (z : Z) → V z) (h : (x : Q) → σ → Prog Z V (R x × σ)) (p : Prog Q R α) (s : σ) :
    fixed g (p.serve h s) = lawWith (fun x s => fixed g (h x s)) p s := by
  induction p generalizing s with
  | ret a => rfl
  | draw l k ih => exact congrArg l.bind (funext fun b => ih b s)
  | ask x k ih => exact (fixed_seq g (h x s) _).trans (congrArg _ (funext fun r => ih r.1 r.2))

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

end Glaze.Game.Argument
