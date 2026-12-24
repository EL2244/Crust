import Glaze.Game.Quantum.At228.Proof.Argument.Lab
import Glaze.Game.Quantum.At228.Proof.Argument.Pens
import Glaze.Game.Proof.Argument.MirrorsAkin
/-! # The host of single draws without its notes, and programs over it as programs over the book -/
namespace Glaze.Game.At228.Argument
export Glaze.Game.Argument (each_draws each_unif)
end Glaze.Game.At228.Argument
namespace Glaze.Game.At228.Argument.Mirror
export Glaze.Game.Argument.Mirror (Akin)
end Glaze.Game.At228.Argument.Mirror
namespace Glaze.Game.At228.Argument.Mirror.Akin
export Glaze.Game.Argument.Mirror.Akin (drop refl)
end Glaze.Game.At228.Argument.Mirror.Akin
noncomputable section
namespace Glaze.Game.At228.Argument
open Common hiding Vec
open Common.Threshold Polynomial Function Classical
open Finset hiding image
variable {Γ : Setting} {α β : Type}

/-- The tables of a state. -/
def Lab.tables (s : Lab Γ) : Book Γ × Table₃ Γ := (s.book, s.chal)
namespace Mirror
/-- Answers the six kinds of calls on the book, and passes reads of challenges on. -/
def plain : (x : Low Γ) → Book Γ → Code₃ Γ (x.Ans × Book Γ)
  | .read z, k => book (reading (early z)) k
  | .write z v, k => pure ((), k.write z v)
  | .fresh, k => (·, k) <$> sample (Common.unif Dig)
  | .top l r, k => (fun x => (x, k.write (.tree l r) x)) <$> sample (Common.unif Dig)
  | .look r B, k => (·, k) <$> k.table.extract r B
  | .toil t q v, k => (·, k) <$> labour t q v

theorem prim_tables (z : Ora₃ Γ) (s : Lab Γ) : (prim z s).map (fun r => (r.1, r.2.tables)) = pen Γ (.inl z) s.tables := by
  by_cases c : IsChallenge z
  · rw [Lab.tables, pen_challenge c, prim, Lab.full, if_pos c]
    rcases e : s.chal z with _ | v
    · rw [oracle, ro_none _ e]; simp only [Option.elim_none, PMF.map_comp, comp_def, Lab.put, if_pos c, Lab.tables]
    · rw [oracle, ro_some _ e]; simp only [Option.elim_some, PMF.pure_map, Lab.tables]
  · rw [Lab.tables, pen_digest c, prim, Lab.full, if_neg c]
    rcases e : s.book.table z with _ | v
    · rw [oracle, ro_none _ e]; simp only [Option.elim_none, PMF.map_comp, comp_def, Lab.put, if_neg c, Lab.tables]
    · rw [oracle, ro_some _ e]; simp only [Option.elim_some, PMF.pure_map, Lab.tables]
theorem lab_tables (x : Low Γ) (s : Lab Γ) : (lab x s).map (fun r => (r.1, r.2.tables)) = under (oracle Γ) plain x s.tables := by
  cases x with
  | read z =>
    rw [lab, lawWith_abs Lab.tables prim_tables, under, plain, lawWith_book, lawWith_reading, PMF.map_comp]
    exact (PMF.map_id _).symm
  | write z v => simp only [lab, under, plain, lawWith_pure, PMF.pure_map, Lab.tables]
  | _ => simp only [lab, under, plain, lawWith_map, lawWith_sample, PMF.map_comp, comp_def, Lab.tables]

/-! ## Programs over the book -/
theorem book_bind (p : Pen Γ α) (f : α → Pen Γ β) (k : Book Γ) : book (p >>= f) k = book p k >>= fun r => book (f r.1) r.2 := serve_seq ..
theorem book_map (f : α → β) (p : Pen Γ α) (k : Book Γ) : book (f <$> p) k = (fun r => (f r.1, r.2)) <$> book p k := serve_map ..
theorem reading_bind (p : Code₃ Γ α) (f : α → Code₃ Γ β) : reading (p >>= f) = reading p >>= fun a => reading (f a) := via_bind ..
theorem book_read (z : Ora₃ Γ) (k : Book Γ) : book (reading (ora₃ z)) k = booking (.inl z) k := by
  simp only [book, reading, ora₃, via_call]; exact serve_call booking (.inl z) k
theorem book_challenge {z : Ora₃ Γ} (c : IsChallenge z) (k : Book Γ) : book (reading (ora₃ z)) k = (·, k) <$> ora₃ z := by
  rw [book_read, booking, if_pos c]
theorem book_skip {z : Ora₃ Γ} (c : IsChallenge z) (p : Code₃ Γ α) (k : Book Γ) :
    Akin Ora₃.law (book (reading (ora₃ z >>= fun _ => p)) k) (book (reading p) k) := by
  rw [reading_bind, book_bind, book_challenge c, bind_map_left]; exact Akin.drop z (book (reading p) k)
theorem book_early (z : Ora₃ Γ) (k : Book Γ) : Akin Ora₃.law (book (reading (early z)) k) (book (reading (ora₃ z)) k) := by
  cases z with
  | block b root t => exact book_skip (z := .degree b root) trivial _ k
  | mix t => exact book_skip (z := tested t) trivial _ k
  | points t q => exact (book_skip (z := tested t) trivial _ k).trans (book_skip (z := .mix t) trivial _ k)
  | finish t q v n =>
    exact (book_skip (z := tested t) trivial _ k).trans ((book_skip (z := .mix t) trivial _ k).trans (book_skip (z := .points t q) trivial _ k))
  | _ => exact Akin.refl _
/-- The program reads challenges alone. -/
def Outer (p : Code₃ Γ α) : Prop := ∀ k, book (reading p) k = (·, k) <$> p
theorem Outer.bind {p : Code₃ Γ α} {f : α → Code₃ Γ β} (e : Outer p) (e' : ∀ a, Outer (f a)) : Outer (p >>= f) := fun k => by
  rw [reading_bind, book_bind, e, bind_map_left, map_bind]; exact congrArg _ (funext fun a => e' a k)
theorem Outer.sample (l : PMF α) : Outer (Γ := Γ) (sample l) := fun _ => rfl
theorem outer_work (t : Start Γ) (q v tries n) : Outer (work t q v tries n) := by
  induction tries generalizing n with
  | zero => exact fun _ => rfl
  | succ tries ih =>
    refine Outer.bind (book_challenge (z := .finish t q v n) trivial) fun w => ?_
    split_ifs
    exacts [fun _ => rfl, ih _]
theorem outer_labour (t : Start Γ) (q v) : Outer (labour t q v) := by
  unfold labour
  generalize 2 ^ 20 = tries
  exact (Outer.sample _).bind fun _ => (Outer.sample _).bind fun _ => (outer_work t q _ tries _).bind fun _ _ => rfl

/-- The program over single draws acts as the program over the book. -/
def Acts (p : Work Γ α) (p' : Pen Γ α) : Prop := ∀ k, Akin Ora₃.law (p.serve plain k) (book p' k)
namespace Acts
theorem pure (a : α) : Acts (Γ := Γ) (pure a) (pure a) := fun _ => Akin.refl _
theorem bind {p : Work Γ α} {p' : Pen Γ α} {f : α → Work Γ β} {f' : α → Pen Γ β} (e : Acts p p') (e' : ∀ a, Acts (f a) (f' a)) :
    Acts (p >>= f) (p' >>= f') := fun k => by
  rw [serve_seq, book_bind]; exact (e k).bind fun r => e' r.1 r.2
theorem map {p : Work Γ α} {p' : Pen Γ α} (e : Acts p p') (f : α → β) : Acts (f <$> p) (f <$> p') := bind e fun _ => pure _
theorem same {p : Work Γ α} {p' p'' : Pen Γ α} (e : Acts p p') (e' : p'.Same p'') : Acts p p'' := fun k =>
  (e k).trans (.of_same (e'.serve booking k))
theorem sample (l : PMF α) : Acts (Γ := Γ) (sample l) (sample l) := fun _ => Akin.refl _
theorem each {n : ℕ} {f : Fin n → Work Γ α} {f' : Fin n → Pen Γ α} (e : ∀ j, Acts (f j) (f' j)) : Acts (each n f) (each n f') := by
  induction n with
  | zero => exact pure _
  | succ n ih => exact bind (e 0) fun _ => bind (ih fun j => e j.succ) fun _ => pure _
theorem read (z : Ora₃ Γ) : Acts (low (.read z)) (reading (ora₃ z)) := fun k => by
  rw [low, serve_call]; exact book_early z k
theorem reads (p : Code₃ Γ α) : Acts (reads p) (reading p) := by
  induction p using Prog.induction_do with
  | hp a => exact pure a
  | hs β l f ih => exact bind (sample l) ih
  | hc z f ih => rw [reading_bind]; exact bind (read z) ih
theorem write (z : Ora₃ Γ) (v : z.Ans) : Acts (low (.write z v)) (writing z v) := fun _ => Akin.refl _
theorem fresh (n : ℕ) : Acts (Γ := Γ) (Common.each n fun _ => low .fresh) (Common.sample (Common.unif (Fin n → Dig))) := by
  refine same (each (f' := fun _ => Common.sample (Common.unif Dig) >>= Pure.pure) fun _ _ => Akin.refl _) ?_
  refine (each_draws _ fun _ => Pure.pure).trans (.of_eq ?_)
  simp only [each_pure, each_unif, bind_pure]
theorem top (l r : Dig) :
    Acts (Γ := Γ) (low (.top l r)) (Common.sample (Common.unif Dig) >>= fun x => writing (.tree l r) x >>= fun _ => Pure.pure x) :=
  fun _ => Akin.refl _
theorem toil (t : Start Γ) (q v) : Acts (low (.toil t q v)) (reading (labour t q v)) := fun k => by
  rw [low, serve_call, plain, outer_labour]; exact Akin.refl _
end Acts
end Mirror

end Glaze.Game.At228.Argument
