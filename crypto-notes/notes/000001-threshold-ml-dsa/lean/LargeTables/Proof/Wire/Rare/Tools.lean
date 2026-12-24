import LargeTables.Proof.Wire.Plan
import MoulinTables.Proof.Wire.Locks.Rare.Tools

/-! # Code that reads cells alone, and a sum that holds a new cell -/
noncomputable section
namespace LargeTables.Wire.Rare
open Common Common.KeyOnly SeedEngine Finset Function Classical
open MoulinCores.Wire.Locks (Reads lazy_congr)
open MoulinTables.Wire.Locks (reads_off reads_each keeps_drawn)
open scoped ENNReal

section General
variable {Z : Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)}
/-- A sum of values, one of which comes from a new cell that no other part reads, meets a given value with chance 1/|G|. -/
theorem each_fresh {G : Type} [AddCommGroup G] [Fintype G] {n : ℕ} (f : Fin n → Prog Z V G) (l₀ : Fin n) (z₀ : Z) (cast : V z₀ → G)
    (h₀ : f l₀ = cast <$> call z₀) (law : (ν z₀).map cast = unif G) (hr : ∀ l ≠ l₀, Reads (· ≠ z₀) (f l)) (T : Tab V) (hT : T z₀ = none) (s : G) :
    mean (lawWith (ro ν) (each n f) T) (fun r => ind (s = ∑ l, r.1 l)) ≤ (Fintype.card G : ℝ≥0∞)⁻¹ := by
  induction n generalizing T s with
  | zero => exact l₀.elim0
  | succ n ih =>
    rw [each, mean_lawWith_seq]
    simp only [mean_lawWith_seq, mean_lawWith_pure, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    cases l₀ using Fin.cases with
    | zero =>
      have rd : Reads (· ≠ z₀) (each n fun i => f i.succ) := reads_each fun i => hr _ (Fin.succ_ne_zero i)
      have e (T' : Tab V) (φ : (Fin n → G) → ℝ≥0∞) : mean (lawWith (ro ν) (each n fun i => f i.succ) T') (fun r => φ r.1) =
          mean (lazy ν (each n fun i => f i.succ) T') φ := by rw [MoulinCores.Blur.lazy_ro, mean_map]
      rw [h₀, mean_lawWith_map, lawWith_call, ro_none _ hT, mean_map]
      have e' (a : V z₀) : mean (lawWith (ro ν) (each n fun i => f i.succ) (update T z₀ (some a))) (fun r => ind (s = cast a + ∑ l, r.1 l)) =
          mean (lazy ν (each n fun i => f i.succ) T) fun w => ind (s = cast a + ∑ l, w l) := by
        rw [e _ fun w => ind (s = cast a + ∑ l, w l), lazy_congr rd (T' := T) fun z hz => update_of_ne hz ..]
      simp only [e']
      rw [mean_comm]
      refine mean_le _ fun w _ => ?_
      rw [← mean_map (ν z₀) cast fun a => ind (s = a + ∑ l, w l), law]
      simp only [show ∀ a, s = a + ∑ l, w l ↔ a = s - ∑ l, w l from fun a => by rw [eq_sub_iff_add_eq, eq_comm]]
      rw [mean_ind_eq, unif_apply]
    | succ l₀ =>
      refine mean_le _ fun r hr' => ?_
      have := ih (fun i => f i.succ) l₀ h₀ (fun l hl => hr _ fun e => hl (Fin.succ_injective _ e)) r.2
        ((reads_off (hr 0 (Fin.succ_ne_zero l₀).symm) hr' (not_not.2 rfl)).trans hT) (s - r.1)
      simpa only [sub_eq_iff_eq_add'] using this
end General

variable {p : Profile} {R : Rings p} {C C' : Finset p.Party} {α β : Type}
/-- Operations that read a cell. -/
def toCells : (x : Op R) → OnCells R x.Val
  | .cell c => cell c | .own y => cell (.spot y) | .hash z => cell (.table (.hash z)) | .opens _ => pure () | .probe .. => pure False
/-- The operation reads a cell that meets A, or a stream. -/
def Mild (A : Cell R → Prop) : Op R → Prop | .cell c => A c | .own y => A (.spot y) | _ => False
def Still (A : Cell R → Prop) : Ops R α → Prop | .ret _ => True | .draw _ k => ∀ b, Still A (k b) | .ask x k => Mild A x ∧ ∀ r, Still A (k r)
variable {A : Cell R → Prop}
theorem Still.bind {q : Ops R α} {f : α → Ops R β} (h : Still A q) (h' : ∀ a, Still A (f a)) : Still A (q >>= f) := by
  induction q with
  | ret a => exact h' a
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem Still.map {q : Ops R α} (f : α → β) (h : Still A q) : Still A (f <$> q) := h.bind fun _ => trivial
theorem still_pure (a : α) : Still A (pure a : Ops R α) := trivial
theorem still_sample (l : PMF α) : Still A (sample l : Ops R α) := fun _ => trivial
theorem still_op {x : Op R} (h : Mild A x) : Still A (op x) := ⟨h, fun _ => trivial⟩
theorem still_each {n : ℕ} {f : Fin n → Ops R α} (h : ∀ i, Still A (f i)) : Still A (each n f) := by
  induction n with
  | zero => trivial
  | succ n ih => exact (h 0).bind fun _ => (ih fun i => h i.succ).bind fun _ => trivial
theorem still_fold {f : β → α → Ops R β} (l : List α) (h : ∀ b, ∀ a ∈ l, Still A (f b a)) (b : β) : Still A (l.foldlM f b) := by
  induction l generalizing b with
  | nil => trivial
  | cons a l ih => exact (h b a List.mem_cons_self).bind (ih fun b x hx => h b x (List.mem_cons_of_mem _ hx))
theorem Still.serve {q : Ops R α} (h : Still A q) (S : Side R) : q.serve (second C C') S = (·, S) <$> q.via toCells := by
  induction q with
  | ret a => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext fun b => ih b (h b))
  | ask x k ih =>
    have e : second C C' x S = (·, S) <$> toCells x := by cases x <;> first | rfl | exact h.1.elim
    show second C C' x S >>= (fun r => (k r.1).serve (second C C') r.2) = _ <$> (toCells x >>= fun r => (k r).via toCells)
    rw [e, bind_map_left, map_bind]
    exact congrArg _ (funext fun r => ih r (h.2 r))
theorem Still.reads {q : Ops R α} (h : Still A q) : Reads A (q.via toCells) := by
  induction q with
  | ret a => trivial
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih =>
    refine Reads.bind (p := toCells x) ?_ fun r => ih r (h.2 r)
    cases x <;> first | exact ⟨h.1, fun _ => trivial⟩ | exact h.1.elim
/-- The run of a caller under the second host. -/
abbrev runs (C C' : Finset p.Party) (q : Ops R α) (S : Side R) (K : Cells R) := lawWith (ro Cell.law) (q.serve (second C C') S) K
theorem mem_runs_seq {q : Ops R α} {f : α → Ops R β} {S K r} (hr : r ∈ (runs C C' (q >>= f) S K).support) :
    ∃ x ∈ (runs C C' q S K).support, r ∈ (runs C C' (f x.1.1) x.1.2 x.2).support := by
  rw [runs, serve_seq] at hr; exact mem_lawWith_seq.1 hr
theorem mem_runs_map {q : Ops R α} {f : α → β} {S K r} (hr : r ∈ (runs C C' (f <$> q) S K).support) :
    ∃ x ∈ (runs C C' q S K).support, r = ((f x.1.1, x.1.2), x.2) := by
  obtain ⟨x, hx, hr⟩ := mem_runs_seq (f := fun a => pure (f a)) hr
  exact ⟨x, hx, mem_lawWith_pure.1 hr⟩
/-- Such code keeps the side, and changes cells that meet A alone. -/
theorem Still.post {q : Ops R α} (h : Still A q) {S K r} (hr : r ∈ (runs C C' q S K).support) :
    r.1.2 = S ∧ (r.1.1, r.2) ∈ (lawWith (ro Cell.law) (q.via toCells) K).support ∧ ∀ c, ¬ A c → r.2 c = K c := by
  rw [runs, h.serve] at hr
  obtain ⟨x, hx, rfl⟩ := mem_lawWith_map.1 hr
  exact ⟨rfl, hx, fun c hc => reads_off h.reads hx hc⟩

end LargeTables.Wire.Rare
