import LargeTables.Proof.Wire.SwapRel
import MoulinCores.Proof.Wire.Locks.Tools

/-! # The two hosts agree until a test in the log holds -/
noncomputable section
namespace LargeTables.Wire.Swap
open Common Common.KeyOnly Finset Function Classical
open MoulinTables.Wire.Locks (Both until_both)
open MoulinCores (Blur)
open MoulinCores.Wire.Locks (blur_test)
open scoped ENNReal
variable {p : Profile} {R : Rings p} (C C' : Finset p.Party) {T K : Cells R} {z : Hash R}

/-- The reads of the keys of a spot. -/
def keyReads : Spot p → OnCells R Unit
  | .wrap v j => (fun _ => ()) <$> keyCell ⟨.wrap, v, 0, j⟩ | .lock v i j => (fun _ => ()) <$> keyCell ⟨.lock, v, i, j⟩
  | .body v i j => (fun _ => ()) <$> onTables (chain v i j)
/-- The hosts, where both read all keys that a call holds, and the second also all that the first reads. -/
def firstE : (x : Op R) → Side R → OnCells R (x.Val × Side R)
  | .hash z, S => allTrue (guesses z) >>= fun _ => first C C' (.hash z) S
  | x, S => first C C' x S
def secondE : (x : Op R) → Side R → OnCells R (x.Val × Side R)
  | .own y, S => keyReads y >>= fun _ => second C C' (.own y) S
  | .hash z, S => allTrue (guesses z) >>= fun _ => second C C' (.hash z) S
  | .probe ok q, S => q.check C C' >>= fun _ => second C C' (.probe ok q) S
  | x, S => second C C' x S
theorem blur_first (x : Op R) (S : Side R) : Blur Cell.law (firstE C C' x S) (first C C' x S) := by
  cases x with
  | hash z => exact Blur.drop _ _
  | _ => exact Blur.refl _
theorem blur_second (x : Op R) (S : Side R) : Blur Cell.law (secondE C C' x S) (second C C' x S) := by
  cases x with
  | own y | hash z | probe ok q => exact Blur.drop _ _
  | _ => exact Blur.refl _

theorem pure_key (c : KeyAt p) : Pure (Base (R := R)) (keyCell c) := Pure.call trivial
theorem pure_all (l : List (KeyAt p × R.K)) : Pure Base (allTrue l) := by
  induction l with
  | nil => trivial
  | cons g l ih => exact (pure_key _).bind fun _ => ih.bind fun _ => trivial
/-- Plain code that calls no Hash. -/
def Unhashed : Empty ⊕ Table R → Prop | .inr (.hash _) => False | _ => True
theorem pure_tables {α : Type} {q : Plain R α} (h : Pure Unhashed q) : Pure Base (onTables q) :=
  h.via fun | .inr (.hash _), h => h.elim | .inr (.pads _), _ | .inr (.key ..), _ | .inr (.mac ..), _ => Pure.call trivial
theorem pure_chain (v : View p) (i : ℕ) (j : p.Party) : Pure Base (onTables (R := R) (chain v i j)) :=
  pure_tables (Pure.bind (Pure.call trivial) fun _ => Pure.bind (Pure.mapM _ fun _ => Pure.call trivial) fun _ => trivial)
theorem pure_check (q : Probe R) : Pure Base (q.check C C') := by
  cases q with
  | key c k => exact (pure_key c).map _
  | keeper g v π J chals =>
    refine Pure.bind (Pure.each fun i => ?_) fun _ => pure_tables (Pure.bind (Pure.each fun l => ?_) fun _ => trivial)
    · split_ifs; exacts [Pure.call trivial, trivial]
    · split_ifs; exacts [Pure.call trivial, trivial]
theorem run_cell (c : Cell R) (K : Cells R) : lawWith (ro Cell.law) (cell c) K = ro Cell.law c K := lawWith_call _ _ _
theorem key_read (c : KeyAt p) (K : Cells R) : ∀ r ∈ (lawWith (ro Cell.law) (keyCell c) K).support, keyVal r.2 c = some r.1 := fun r hr => by
  rw [keyCell, run_cell] at hr; exact (ro_read hr).1
theorem all_read (l : List (KeyAt p × R.K)) (K : Cells R) : ∀ r ∈ (lawWith (ro Cell.law) (allTrue l) K).support,
    (r.1 ↔ ∀ g ∈ l, keyVal r.2 g.1 = some g.2) ∧ ∀ g ∈ l, keyVal r.2 g.1 ≠ none := by
  induction l generalizing K with
  | nil => intro r hr; rw [mem_lawWith_pure.1 hr]; simp
  | cons g l ih =>
    intro r hr
    obtain ⟨x, hx, hr⟩ := mem_lawWith_seq.1 hr
    obtain ⟨y, hy, hr⟩ := mem_lawWith_seq.1 hr
    have e : keyVal y.2 g.1 = some x.1 := grows _ _ y hy _ _ (key_read _ _ x hx)
    rw [mem_lawWith_pure.1 hr]
    simp only [List.forall_mem_cons, e, (ih _ y hy).1, Option.some.injEq, eq_comm (a := x.1)]
    exact ⟨trivial, nofun, (ih _ y hy).2⟩
theorem chain_read (v : View p) (i : Fin 16) (j : p.Party) (K : Cells R) :
    ∀ r ∈ (lawWith (ro Cell.law) (onTables (chain v i j)) K).support, Real r.2 (.body v i j r.1) := fun r hr => by
  have e : onTables (R := R) (chain v i j) = keyCell ⟨.wrap, numbered v, 0, j⟩ >>= fun a =>
      ((List.range i).mapM fun n => keyCell ⟨.next, home v n, n, j⟩) >>= fun b => pure (a, b) := by
    have m (l : List ℕ) : onTables (R := R) (l.mapM fun n => look (.key .next (home v n) n j)) = l.mapM fun n => keyCell ⟨.next, home v n, n, j⟩ := by
      induction l with
      | nil => rfl
      | cons a l ih => rw [List.mapM_cons, List.mapM_cons, ← ih]; simp only [onTables, via_bind, via_pure]; rfl
    rw [← m]; simp only [onTables, chain, via_bind, via_pure]; rfl
  rw [e] at hr
  obtain ⟨x, hx, hr⟩ := mem_lawWith_seq.1 hr
  obtain ⟨y, hy, hr⟩ := mem_lawWith_seq.1 hr
  have f := mapM_read (fun n => keyCell (R := R) ⟨.next, home v n, n, j⟩) (fun K n => keyVal K ⟨.next, home v n, n, j⟩) (fun n => key_read _)
    (fun _ _ _ _ g e => g _ _ e) _ _ y hy
  have len : y.1.length = i := by simpa using f.length_eq.symm
  rw [mem_lawWith_pure.1 hr]
  refine ⟨len, fun g hg => ?_⟩
  rcases List.mem_cons.1 hg with rfl | hg
  · exact grows _ _ y hy _ _ (key_read _ _ x hx)
  · obtain ⟨⟨a, n⟩, hn, rfl⟩ := List.mem_map.1 hg
    obtain ⟨h, rfl⟩ := List.getElem?_eq_some_iff.1 (List.mk_mem_zipIdx_iff_getElem?.1 hn)
    simpa using (List.forall₂_iff_get.1 f).2 n (by simpa [← len] using h) h

/-! ## Bad states -/
/-- A test in the log holds on the cells that are drawn. -/
def Bad (s : Side R × Cells R) : Prop := ∃ q ∈ s.1.log, Replays Cell.law (q.check C C') True s.2
theorem leaves_seq {α β : Type} (c : OnCells R α) {f : α → OnCells R β} {P : β → Prop} (h : ∀ a, Leaves P (f a)) : Leaves P (c >>= f) := by
  induction c with
  | ret a => exact h a
  | draw l k ih => exact ih
  | ask x k ih => exact ih
theorem log_grows (x : Op R) (S : Side R) : Leaves (fun r => ∀ g ∈ S.log, g ∈ r.2.log) (secondE C C' x S) := by
  cases x with
  | cell c => exact leaves_seq _ fun _ _ e => e
  | opens U => exact fun _ e => e
  | own y => exact leaves_seq _ fun _ => leaves_seq (cell (.spot y)) fun _ _ e => e
  | probe ok q =>
    refine leaves_seq _ fun _ => ?_
    simp only [second]
    split_ifs
    · exact leaves_seq _ fun _ _ e => e
    · exact fun _ => List.mem_cons_of_mem _
  | hash z =>
    refine leaves_seq _ fun _ => ?_
    simp only [second]
    split_ifs
    · split
      · exact leaves_seq _ fun _ _ => List.mem_cons_of_mem _
      · refine leaves_seq _ fun _ => ?_
        split_ifs <;> exact leaves_seq _ fun _ _ e => e
    · exact leaves_seq _ fun _ _ e => e
theorem bad_stays (x : Op R) (s : Side R × Cells R) (b : Bad C C' s) : ∀ r ∈ (under (ro Cell.law) (secondE C C') x s).support, Bad C C' r.2 := fun r hr => by
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  obtain ⟨g, m, e⟩ := b
  exact ⟨g, lawWith_leaves (log_grows C C' x s.1) _ y hy g m, fun K' h => e K' ((grows _ _ y hy).trans h)⟩
theorem bad_risk (s : Side R × Cells R) : ind (Bad C C' s) ≤ risk C C' s.1 s.2 := by
  by_cases b : Bad C C' s
  swap
  · rw [ind_neg b]; exact zero_le
  obtain ⟨g, m, e⟩ := b
  suffices ∀ (l : List (Probe R)) K, g ∈ l → Replays Cell.law (g.check C C') True K → ∀ r ∈ (lawWith (ro Cell.law) (anyTrue C C' l) K).support, r.1 by
    rw [risk, Blur.lazy_ro, ← mean_ind_true, mean_map]
    exact (ind_le_one _).trans (le_mean _ fun r hr => (ind_pos (this _ _ m e r hr)).ge)
  intro l
  induction l with
  | nil => exact fun _ m => nomatch m
  | cons a l ih =>
    intro K m e r hr
    obtain ⟨x, hx, hr⟩ := mem_lawWith_seq.1 hr
    obtain ⟨y, hy, hr⟩ := mem_lawWith_seq.1 hr
    rw [mem_lawWith_pure.1 hr]
    rcases List.mem_cons.1 m with rfl | m
    · rw [e K (.refl K)] at hx
      obtain rfl : x = (True, K) := by simpa using hx
      exact .inl trivial
    · exact .inr (ih _ m (fun K' h => e K' ((grows _ _ x hx).trans h)) y hy)

end LargeTables.Wire.Swap
