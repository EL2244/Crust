import Ml87.Glaze.Centred.Game.Proof.Argument.Boards
import Ml87.Glaze.Centred.Game.Proof.Argument.Run
import Ml87.Glaze.Joined.Proof.Argument.Plan
-- A copy of `Glaze.Joined.Proof.Argument.Pens` at the constants of ML-DSA-87.
/-! # Programs over the table, with random or fixed oracles for the challenges -/
noncomputable section
namespace Glaze.Game.Joined.Argument
open Common hiding Vec
open Common.Threshold Polynomial Function Classical
open Finset hiding image
open scoped ENNReal
open Glaze.Game.Argument (Tied fixed_seq fixed_map fixed_serve)
open Glaze.Game.Argument.Salted (tied_ro)
variable {Γ : Setting} {α β : Type}

abbrev oracle (Γ : Setting) := ro (Ora₃.law (Γ := Γ))
/-- The host of programs that read and write, on the table and the table of challenges. -/
def pen (Γ : Setting) := under (oracle Γ) (booking (Γ := Γ))
theorem lawWith_book (p : Pen Γ α) (k T : Table₃ Γ) :
    lawWith (oracle Γ) (book p k) T = (lawWith (pen Γ) p (k, T)).map fun r => ((r.1, r.2.1), r.2.2) :=
  ext_mean fun φ => by rw [mean_map]; exact mean_lawWith_serve ..
theorem pen_challenge {z : Ora₃ Γ} (c : IsChallenge z) (k T : Table₃ Γ) : pen Γ (.inl z) (k, T) = (oracle Γ z T).map fun r => (r.1, k, r.2) := by
  simp only [pen, under, booking, if_pos c, lawWith_map, ora₃, lawWith_call, PMF.map_comp]; rfl
theorem pen_digest {z : Ora₃ Γ} (c : ¬ IsChallenge z) (k T : Table₃ Γ) : pen Γ (.inl z) (k, T) = (oracle Γ z k).map fun r => (r.1, r.2, T) := by
  simp only [pen, under, booking, if_neg c]
  rcases e : k z with _ | v
  · rw [oracle, ro_none _ e]; simp only [Option.elim_none, lawWith_map, lawWith_sample, PMF.map_comp]; rfl
  · rw [oracle, ro_some _ e]; simp only [Option.elim_some, lawWith_pure, PMF.pure_map]
theorem pen_write (z : Ora₃ Γ) (v : z.Ans) (k T : Table₃ Γ) : lawWith (pen Γ) (writing z v) (k, T) = .pure ((), update k z (some v), T) := by
  simp only [writing, lawWith_call, pen, under, booking, lawWith_pure, PMF.pure_map]
theorem lawWith_reading {σ : Type} (h : (y : Ora₃ Γ ⊕ Σ z : Ora₃ Γ, z.Ans) → σ → PMF (Two Ora₃.Ans (fun _ => Unit) y × σ)) (p : Code₃ Γ α) (s : σ) :
    lawWith h (reading p) s = lawWith (fun z => h (.inl z)) p s := by
  rw [reading, lawWith_via]; congr 1; funext z t; exact lawWith_call h (.inl z) t
/-- A program that reads challenges alone leaves the table as it is. -/
theorem pen_only {p : Code₃ Γ α} (hp : p.Calls (fun z => decide ¬ IsChallenge z) 0) (k U : Table₃ Γ) :
    lawWith (pen Γ) (reading p) (k, U) = (lawWith (oracle Γ) p U).map fun r => (r.1, k, r.2) := by
  rw [lawWith_reading]
  induction p generalizing U with
  | ret a => simp only [lawWith, PMF.pure_map]
  | draw l f ih => simp only [lawWith, PMF.map_bind, fun b => ih b (hp b)]
  | ask z f ih =>
    have c : IsChallenge z := by have := hp.1; by_contra c; simp [c] at this
    simp only [lawWith, pen_challenge c, PMF.bind_map, PMF.map_bind, comp_def]
    exact congrArg _ (funext fun r => ih r.1 (by simpa using hp.2 r.1) r.2)
theorem reading_seq (p : Code₃ Γ α) (f : α → Code₃ Γ β) : reading (p >>= f) = reading p >>= fun a => reading (f a) := via_bind ..
theorem reading_pure (a : α) : reading (pure a : Code₃ Γ α) = pure a := rfl
theorem reading_sample (l : PMF α) : reading (sample l : Code₃ Γ α) = sample l := rfl
theorem book_bind (p : Pen Γ α) (f : α → Pen Γ β) (k : Table₃ Γ) : book (p >>= f) k = book p k >>= fun r => book (f r.1) r.2 := serve_seq ..
theorem book_map (f : α → β) (p : Pen Γ α) (k : Table₃ Γ) : book (f <$> p) k = (fun r => (f r.1, r.2)) <$> book p k := serve_map ..
theorem book_read (z : Ora₃ Γ) (k : Table₃ Γ) : book (reading (ora₃ z)) k = booking (.inl z) k := by
  simp only [book, reading, ora₃, via_call]; exact serve_call booking (.inl z) k
theorem book_challenge {z : Ora₃ Γ} (c : IsChallenge z) (k : Table₃ Γ) : book (reading (ora₃ z)) k = (·, k) <$> ora₃ z := by
  rw [book_read, booking, if_pos c]

/-! ## Fixed challenges -/
variable (g : (z : Ora₃ Γ) → z.Ans) (k : Table₃ Γ)
/-- The distribution of result and table. -/
def run (p : Pen Γ α) (k : Table₃ Γ) : PMF (α × Table₃ Γ) := fixed g (book p k)
theorem run_eq (p : Pen Γ α) : run g p k = lawWith (fun x s => fixed g (booking x s)) p k := fixed_serve ..
theorem run_same {p p' : Pen Γ α} (e : p.Same p') : run g p k = run g p' k := by rw [run_eq, run_eq, e]
theorem run_pure (a : α) : run g (pure a) k = .pure (a, k) := rfl
theorem run_seq (p : Pen Γ α) (f : α → Pen Γ β) : run g (p >>= f) k = (run g p k).bind fun r => run g (f r.1) r.2 := by
  simp only [run_eq, lawWith_seq]
theorem run_map (f : α → β) (p : Pen Γ α) : run g (f <$> p) k = (run g p k).map fun r => (f r.1, r.2) := by
  simp only [run_eq, lawWith_map]
theorem run_draw (l : PMF α) (f : α → Pen Γ β) : run g (sample l >>= f) k = l.bind fun a => run g (f a) k := rfl
theorem run_challenge {z : Ora₃ Γ} (h : IsChallenge z) (f : z.Ans → Pen Γ β) : run g (reading (ora₃ z) >>= f) k = run g (f (g z)) k := by
  have : run g (reading (ora₃ z)) k = .pure (g z, k) := by
    rw [run_eq, reading, ora₃, via_call, lawWith_call, booking, if_pos h]; rfl
  rw [run_seq, this, PMF.pure_bind]
theorem run_write (z : Ora₃ Γ) (v : z.Ans) (f : Unit → Pen Γ β) : run g (writing z v >>= f) k = run g (f ()) (update k z (some v)) := by
  have : run g (writing z v) k = .pure ((), update k z (some v)) := by rw [run_eq, writing, lawWith_call]; rfl
  rw [run_seq, this, PMF.pure_bind]

end Glaze.Game.Joined.Argument
