import NistP.Small.Rust.Watch
import NistP.Small.Check.AnyWatch
/-! # What calls on secrets show, hand over and leave, for all values of cpu and all lengths up to a bound -/
namespace NistP.Small.Watch
open NistP.Edge NistP.Small.Text NistP.Small.Taint NistP.Small.Rust

variable (b : Build) (cpu a n : ℕ) (mode : Mode)
def anyBefore (lowered : String) (tested := false) : String := let D := b.D cpu
  watcher s!"fastp_run_{b.field}" (if a = 7 then [(9, D.run 9)] else if a = 2 then (List.range (D.form.size + 1)).map (fun i => (100 + i, D.runOf (100 + i))) ++ [(2, D.run 2)] else runsFor D a 0) mode (a == 7) (!arm lowered) tested
def anyC (heads : List (String × String)) (head : List ℕ) (lowered : String) (b : Build) (cpu skew a n : ℕ) (mode : Mode) : Program :=
  watched s!"fastp_run_{b.field}" (opening a (marked (clearing lowered) (program lowered b.field (heads ++ C.system) fun o => anyCaller (b.D cpu) head skew a n mode o (arm lowered) ++ anyBefore b cpu a mode lowered true))) true
def anyRust (skew : ℕ) (lowered := b.lowered) (head := b.head cpu) : Program :=
  watched s!"fastp_run_{b.field}" (marked (clearing lowered) (b.crate (fun o => anyCrate (b.D cpu) head.1 a n (crate (b.D cpu) head.1 head.2 b.pad skew a n mode o (arm lowered && !b.field.startsWith "portable")) ++ anyBefore b cpu a mode lowered) (Llvm.carried lowered)))
def anyTime (skew : ℕ) (lowered := b.lowered) : Program :=
  lasting (handed s!"fastp_run_{b.field}" (b.crate (fun o => anyCrate (b.D cpu) (b.head cpu).1 a n (steady (b.D cpu) (b.head cpu).1 (b.head cpu).2 b.pad skew a n o) ++ gate (b.D cpu) s!"fastp_run_{b.field}" a) (Llvm.carried lowered)))

/-- The bytes of these stretches -/
def within (l : List (ℕ × ℕ)) (o : ℕ) : Bool := l.any fun r => r.1 ≤ o && o < r.1 + r.2
/-- As Watched and Steady, but for the calls that end, which the cases show. -/
def AnyWatched (P : Program) : Prop := ∀ X, Machine X "fastp_machine" (Build.opens a) →
  Alike P X (name a n) (inputs (b.D cpu) a n) (size (b.D cpu) a) (first b cpu a mode) fun o => told (b.D cpu) a n mode o || within (anyAt (b.D cpu) a n) o
def AnySteady (P : Program) : Prop := ∀ X, Machine X "fastp_machine" (Build.opens a) →
  Alike P X s!"fastp_call{a}_{n}" (steadyIn (b.D cpu) a n) (steadyOut (b.D cpu) a) (b.first cpu a n) fun o => Rust.told a o || within (anyAt (b.D cpu) a n) o

def anyLook (P : Program) : List Step.Job :=
  [Step.alike P "fastp_machine" (Build.opens a) (name a n) (inputs (b.D cpu) a n) (size (b.D cpu) a) (first b cpu a mode) (toldAt (b.D cpu) a n mode (inputs (b.D cpu) a n) ++ anyAt (b.D cpu) a n)]
def anyTimed (P : Program) : List Step.Job := [b.look cpu a n P (told := Rust.toldAt a (steadyIn (b.D cpu) a n) ++ anyAt (b.D cpu) a n)]

theorem within_of {l r o} (hr : r ∈ l) (h1 : r.1 ≤ o) (h2 : o < r.1 + r.2) : within l o = true := List.any_eq_true.2 ⟨r, hr, by simp [h1, h2]⟩

theorem told_of {D a n mode top r o} (hr : r ∈ toldAt D a n mode top) (h1 : r.1 ≤ o) (h2 : o < r.1 + r.2) : told D a n mode o = true := by
  unfold toldAt at hr; unfold told
  split <;> [rw [if_pos ‹_›] at hr; (rw [if_neg ‹_›] at hr; split)] <;> [skip; rw [if_pos ‹_›] at hr; (rw [if_neg ‹_›] at hr; split)] <;> [skip; skip; rw [if_pos ‹_›] at hr; rw [if_neg ‹_›] at hr]
  · cases List.mem_singleton.1 hr; simp at h1 h2 ⊢; omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> simp at h1 h2 ⊢ <;> omega
  · cases List.mem_singleton.1 hr; simp at h1 h2 ⊢; omega
  split at hr <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  · subst hr; simp_all
  · rcases hr with rfl | rfl <;> simp at h1 h2 ⊢ <;> omega

theorem any_watched {b cpu a n mode P} (h : Step.Walks P (anyLook b cpu a n mode P)) : AnyWatched b cpu a n mode P := fun _ => h.alike (.head _) fun r hr o h1 h2 _ =>
  Bool.or_eq_true_iff.2 ((List.mem_append.1 hr).imp (told_of · h1 h2) (within_of · h1 h2))
theorem any_steady {b cpu a n P} (h : Step.Walks P (anyTimed b cpu a n P)) : AnySteady b cpu a n P := fun _ => h.alike (.head _) fun r hr o h1 h2 _ =>
  Bool.or_eq_true_iff.2 ((List.mem_append.1 hr).imp (fun hr => by
    unfold Rust.toldAt at hr; unfold Rust.told
    split at hr <;> [skip; split at hr] <;> [skip; skip; cases hr] <;> cases List.mem_singleton.1 hr <;> simp_all <;> omega) (within_of · h1 h2))

/-- All lengths up to 72, those that are shifted apart -/
def anyLengths (size : ℕ) : List ℕ := if size = 66 then [65, 72] else [72]
def anyCalls : List (ℕ × ℕ × Mode) := [(0, 0, .kept), (1, 0, .kept), (1, 0, .known), (1, 0, .derived), (5, 0, .kept), (5, 0, .derived)]
def anySigns (size : ℕ) : List (ℕ × ℕ × Mode) := (anyLengths size).map (2, ·, .kept)
def anyPeers : List (ℕ × ℕ × Mode) := [(7, 0, .kept), (7, 0, .derived)]
abbrev anyJobs (x : ℕ × ℕ × Mode) := anyLook b cpu x.1 x.2.1 x.2.2
abbrev anyTimings (x : ℕ × ℕ) := anyTimed b cpu x.1 x.2
theorem any_watcheds {b cpu l P} (h : Step.All l P (anyJobs b cpu)) : ∀ x ∈ l, AnyWatched b cpu x.1 x.2.1 x.2.2 (P x) := fun x hx => any_watched (h x hx)
theorem any_steadies {b cpu l P} (h : Step.All l P (anyTimings b cpu)) : ∀ x ∈ l, AnySteady b cpu x.1 x.2 (P x) := fun x hx => any_steady (h x hx)

end NistP.Small.Watch
