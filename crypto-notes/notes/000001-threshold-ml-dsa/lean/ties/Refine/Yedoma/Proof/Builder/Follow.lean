import Refine.Yedoma.Statement.Builder
import Refine.Yedoma.Proof.Seals
/-! # The code of the builder follows its steps -/
namespace Refine.Yedoma
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust yedoma Builder
open _root_.seed_engine.program (Wire Public)
variable {σ α β : Type}

theorem run_answers {fits : Prop} {f : σ → Result (α × σ)} {s r} : answers fits f s = some r ↔ fits ∧ f s = ok r := by
  unfold answers; split <;> simp [*, returns_eq_some]
theorem run_changes {fits : Prop} {f : σ → Result σ} {s r} : changes fits f s = some r ↔ fits ∧ f s = ok r.2 := by
  unfold changes; split <;> simp [*, returns_eq_some, Prod.ext_iff]
theorem run_reads {f : σ → Result β} {g : β → Option α} {s r} : reads f g s = some r ↔ ∃ b, f s = ok b ∧ g b = some r.1 ∧ r.2 = s := by
  obtain ⟨a, t⟩ := r
  simp only [reads, Option.map_eq_some_iff, Option.bind_eq_some_iff, returns_eq_some, Prod.mk.injEq]
  exact ⟨fun ⟨_, ⟨b, e, g⟩, h, h'⟩ => ⟨b, e, h ▸ g, h'.symm⟩, fun ⟨b, e, g, h⟩ => ⟨a, ⟨b, e, g⟩, rfl, h.symm⟩⟩
theorem under_eq {cap : ℕ} {k : Usize} {n} : under cap k = some n ↔ k.val = n ∧ n < cap := by
  unfold under; split <;> simp <;> omega
variable [X : Engine]
theorem run_on {x : Build.Makes α} {b : Builder} {r} : on x b = some r ↔ ∃ p, x b.program = some (r.1, p) ∧ r.2 = { b with program := p } := by
  obtain ⟨a, t⟩ := r
  simp only [on, Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists]
  exact ⟨fun ⟨_, p, e, h, h'⟩ => ⟨p, h ▸ e, h'.symm⟩, fun ⟨p, e, h⟩ => ⟨a, p, e, rfl, h.symm⟩⟩
@[simp] theorem of_program (c : gates.Builder) : (Builder.of c).program = c.program := rfl
@[simp] theorem of_preparers (c : gates.Builder) : (Builder.of c).preparers = c.preparers := rfl
/-- A call on the program that answers, against a step under on. -/
theorem on_answers {fits : Prop} {f : X.Program → Result (α × X.Program)} {c : gates.Builder} {a b}
    (h : on (answers fits f) (.of c) = some (a, b)) : fits ∧ ∃ p, f c.program = ok (a, p) ∧ IsBuilder { c with program := p } b := by
  obtain ⟨p, e, rfl⟩ := run_on.1 h
  exact ⟨(run_answers.1 e).1, p, (run_answers.1 e).2, rfl⟩
theorem on_changes {fits : Prop} {f : X.Program → Result X.Program} {c : gates.Builder} {b}
    (h : on (changes fits f) (.of c) = some ((), b)) : fits ∧ ∃ p, f c.program = ok p ∧ IsBuilder { c with program := p } b := by
  obtain ⟨p, e, rfl⟩ := run_on.1 h
  exact ⟨(run_changes.1 e).1, p, (run_changes.1 e).2, rfl⟩
theorem on_reads {f : X.Program → Result Usize} {cap} {c : gates.Builder} {a b}
    (h : on (reads f (under cap)) (.of c) = some (a, b)) : ∃ k, f c.program = ok k ∧ k.val = a ∧ a < cap ∧ b = .of c := by
  obtain ⟨p, e, rfl⟩ := run_on.1 h
  obtain ⟨k, e', g, rfl⟩ := run_reads.1 e
  exact ⟨k, e', (under_eq.1 g).1, (under_eq.1 g).2, rfl⟩
theorem turnTo_follows (c : gates.Builder) (s : Usize) : Moves (gates.Builder.turn_to c s) (turnTo s.val (.of c)) IsBuilder := by
  intro t h
  obtain ⟨_, b, e0, h⟩ := run_bind.1 h
  obtain ⟨-, p, e, rfl⟩ := on_changes e0
  cases h
  simp only [word_of_val] at e
  simp [gates.Builder.turn_to, yedoma.seed_engine.program.Program.turn_to, e, IsBuilder, Builder.of]
theorem fixed_follows (c : gates.Builder) (l : alloc.vec.Vec U32) :
    Follows (gates.Builder.fixed c l) (fixed (nats l.val) (.of c)) Eq IsBuilder := by
  intro a t h
  obtain ⟨_, b, e0, h⟩ := run_bind.1 h
  obtain ⟨-, p, e, rfl⟩ := on_answers e0
  obtain ⟨_, _, e1, h⟩ := run_bind.1 h
  cases e1
  obtain ⟨_, _, e1, h⟩ := run_bind.1 h
  obtain ⟨hl, e1⟩ := run_need.1 e1
  cases e1; cases h
  have e' : X.program_picks c.program l.len 0#usize = ok (a, p) := by
    have : word (nats l.val).length = l.len := by rw [← word_of_val l.len]; simp [nats]
    rwa [this, show word 0 = 0#usize from word_of_val 0#usize] at e
  have := lanes_le
  simp only [gates.Builder.fixed, yedoma.seed_engine.program.Program.picks, e', bind_tc_ok]
  simp [Builder.of] at hl
  step as ⟨v, hv⟩
  simp [IsBuilder, Builder.of, hv]
theorem guard_follows (c : gates.Builder) (p : profile.Profile) (U : U32) :
    Moves (sealed.Profile.guard p c U) (Builder.guard (.of p) U (.of c)) IsBuilder := by
  intro t h
  simp only [sealed.Profile.guard, profile_sealed, seals_eq, bind_tc_ok, decide_eq_true_eq]
  unfold Builder.guard at h
  split at h
  · next q =>
    obtain ⟨_, b, e0, h⟩ := run_bind.1 h
    obtain ⟨-, x, e, rfl⟩ := on_changes e0
    cases h
    rw [if_pos q, show yedoma.seed_engine.program.sealed.Program.guard c.program U (decide (p.seals = .Lean)) = ok x from e, bind_tc_ok]
    by_cases s : p.slots = 1#usize
    · simp [s, IsBuilder, Builder.of, Profile.of]
    · have : p.slots.val ≠ 1 := fun e => s (UScalar.eq_of_val_eq e)
      simp [s, this, IsBuilder, Builder.of, Profile.of]
  · next q => cases h; rw [if_neg q]; exact (spec_ok _).2 rfl
omit X in
theorem slice_runs (l : Slice (Wire × Usize × Usize)) : slice ((runs l.val).map fun x => (x.1, word x.2.1, word x.2.2)) = l := by
  simp [runs, Function.comp_def]
theorem concat_call {c : gates.Builder} {l : Slice _} {a b} (h : on (Build.concat (runs l.val)) (.of c) = some (a, b)) :
    ∃ p, X.program_concat c.program l = ok (a, p) ∧ IsBuilder { c with program := p } b := by
  obtain ⟨-, p, e, h⟩ := on_answers h
  exact ⟨p, by rwa [slice_runs] at e, h⟩

end Refine.Yedoma
