import Glaze.Game.Quantum.At228.Proof.Argument.Plan
import Common.Tools.OracleTable
import Glaze.Game.Proof.Argument.Pens
/-! # Programs over the book -/
noncomputable section
namespace Glaze.Game.At228.Argument
open Common hiding Vec
open Function Classical
open scoped ENNReal
variable {Γ : Setting} {α β : Type}

/-! ## The book over the oracles that give challenges -/
abbrev oracle (Γ : Setting) := ro (Ora₃.law (Γ := Γ))
/-- The host of programs that read and write, on the book and the table of challenges. -/
def pen (Γ : Setting) := under (oracle Γ) (booking (Γ := Γ))
theorem lawWith_book (p : Pen Γ α) (k : Book Γ) (T : Table₃ Γ) :
    lawWith (oracle Γ) (book p k) T = (lawWith (pen Γ) p (k, T)).map fun r => ((r.1, r.2.1), r.2.2) :=
  ext_mean fun φ => by rw [mean_map]; exact mean_lawWith_serve ..
theorem pen_challenge {z : Ora₃ Γ} (c : IsChallenge z) (k : Book Γ) (T : Table₃ Γ) :
    pen Γ (.inl z) (k, T) = (oracle Γ z T).map fun r => (r.1, k, r.2) := by
  simp only [pen, under, booking, if_pos c, lawWith_map, ora₃, lawWith_call, PMF.map_comp]; rfl
theorem pen_digest {z : Ora₃ Γ} (c : ¬ IsChallenge z) (k : Book Γ) (T : Table₃ Γ) :
    pen Γ (.inl z) (k, T) = (oracle Γ z k.table).map fun r => (r.1, { k with table := r.2 }, T) := by
  simp only [pen, under, booking, if_neg c]
  rcases e : k.table z with _ | v
  · rw [oracle, ro_none _ e]; simp only [Option.elim_none, lawWith_map, lawWith_sample, PMF.map_comp]; rfl
  · rw [oracle, ro_some _ e]; simp only [Option.elim_some, lawWith_pure, PMF.pure_map]
/-- The book after a write. -/
def Book.put (k : Book Γ) (y : Σ z : Ora₃ Γ, z.Ans) : Book Γ :=
  ⟨update k.table y.1 (some y.2), k.overLeaf ∨ (¬ k.overTop ∧ ¬ y.1 matches .tree .. ∧ k.table y.1 ≠ none),
    k.overTop ∨ (y.1 matches .tree .. ∧ k.table y.1 ≠ none)⟩
theorem pen_write (z : Ora₃ Γ) (v : z.Ans) (k : Book Γ) (T : Table₃ Γ) :
    lawWith (pen Γ) (writing z v) (k, T) = .pure ((), k.put ⟨z, v⟩, T) := by
  simp only [writing, lawWith_call, pen, under, booking, lawWith_pure, PMF.pure_map]; rfl
theorem lawWith_reading {σ : Type} (h : (y : Ora₃ Γ ⊕ Σ z : Ora₃ Γ, z.Ans) → σ → PMF (Two Ora₃.Ans (fun _ => Unit) y × σ)) (p : Code₃ Γ α) (s : σ) :
    lawWith h (reading p) s = lawWith (fun z => h (.inl z)) p s := by
  rw [reading, lawWith_via]; congr 1; funext z t; exact lawWith_call h (.inl z) t

end Glaze.Game.At228.Argument
