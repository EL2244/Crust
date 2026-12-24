import NistP.GoSmall.Words.Spec
import NistP.GoSmall.Check.WordsFill
import NistP.Edge.Sym.CheckSound
import NistP.Edge.Sym.FormsSound
/-! # From the check of the jobs to `Acts` -/
namespace NistP.GoSmall.Words
open Isa NistP.Word NistP.Edge NistP.Edge.Sym

def check (P : Program) (T : Table) (jobs : List Job) : Bool :=
  wfTable 0 T && checkJobs (base P) T [] jobs && jobs.all (formed ·.sum)

/-- It is enough to look at the word functions, under any meaning of the table. -/
theorem ActsOn.of {P T jobs} (c : check P T jobs = true) {j : Job} (hj : j ∈ jobs) {Q R}
    (h : ∀ F, (∀ i g, fnAt T i = some g → ∀ x, F.fn i x = g.eval F x) → ∀ x, Q x →
      (∀ g, j.sum.fault = some g → (F.fn g x).headD 0 = 0) ∧ R x (F.fn j.sum.id x)) : ActsOn P j.sum Q R := by
  simp only [check, Bool.and_eq_true, List.all_eq_true] at c
  have M := Means.of (close_implements ⟨fun _ _ => [], fun _ _ => True⟩ T c.1.1)
  refine ⟨c.2 j hj, fun X m args x ld I pw q => ?_⟩
  have := checkJobs_sound (X := X) ⟨rfl, rfl, goRules_ok⟩ M (by simp) c.1.2 j hj m args x ld I pw (h _ M.2 x q).1
  exact this.mono fun v m' ⟨a, b, y, e, k⟩ => ⟨a, b, y, e ▸ (h _ M.2 x q).2, k⟩

theorem Acts.of {P T jobs} (c : check P T jobs = true) {j : Job} (hj : j ∈ jobs) {R}
    (h : ∀ F, (∀ i g, fnAt T i = some g → ∀ x, F.fn i x = g.eval F x) → ∀ x, R x (F.fn j.sum.id x))
    (n : j.sum.fault = none := by rfl) : Acts P j.sum R :=
  ActsOn.of c hj fun F hF x _ => ⟨fun g e => by simp [n] at e, h F hF x⟩

/-- The jobs from number a on, in two parts. -/
theorem jobs_from {B T} {jobs : List Job} (a m : Nat) (h : checkJobs B T ((jobs.take a).map (·.sum)) ((jobs.drop a).take m) = true)
    (r : checkJobs B T ((jobs.take (a + m)).map (·.sum)) (jobs.drop (a + m)) = true) : checkJobs B T ((jobs.take a).map (·.sum)) (jobs.drop a) = true := by
  have two : ∀ (l k : List Job) s, checkJobs B T s (l ++ k) = (checkJobs B T s l && checkJobs B T (s ++ l.map (·.sum)) k) := fun l k => by
    induction l <;> simp_all [checkJobs, Bool.and_assoc]
  rw [← List.take_append_drop m (jobs.drop a), two, h, ← List.map_append, ← List.take_add, List.drop_drop, r]; rfl

theorem all_from {α} {p : α → Bool} {l : List α} (a m : Nat) (h : ((l.drop a).take m).all p = true) (r : (l.drop (a + m)).all p = true) : (l.drop a).all p = true := by
  rw [← List.take_append_drop m (l.drop a), List.all_append, h, List.drop_drop, r]; rfl

theorem check_of {P T} {jobs : List Job} (a : (wfTable 0 T && jobs.all (formed ·.sum)) = true) (b : checkJobs (base P) T ((jobs.take 0).map (·.sum)) (jobs.drop 0) = true) :
    check P T jobs = true := by simp_all [check]

/-- Jobs that are checked without the summaries of others. -/
theorem check_alone {P T} {jobs : List Job} (a : (wfTable 0 T && jobs.all (formed ·.sum)) = true) (b : (jobs.drop 0).all (checkJob (base P) T []) = true) :
    ∀ j ∈ jobs, check P T [j] = true := by simp_all [check, checkJobs]

theorem ActsOn.renumber {P n ps os o r i j f g Q R} (h : ActsOn P ⟨n, ps, os, o, r, i, f⟩ Q R) : ActsOn P ⟨n, ps, os, o, r, j, g⟩ Q R :=
  ⟨h.1, fun X m args x a b c d => h.2 X m args x a b (c.imp fun {x y} h => by cases x; cases y; exact h) d⟩

end NistP.GoSmall.Words
