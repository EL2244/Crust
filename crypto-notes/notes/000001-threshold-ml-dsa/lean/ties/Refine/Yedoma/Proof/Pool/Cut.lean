import Refine.Yedoma.Proof.Pool.Lists
import Refine.Yedoma.Statement.Rules
/-! # Calls that close attempts and take items out -/
namespace Refine.Yedoma.Proof
open Refine.Yedoma Classical List Pool
variable {p : Profile} {P Q : Pool} {g : Attempt → Prop} {h : Held Part → Prop} {j : Held Gate → Prop}

/-- A part after the attempts that g marks are closed. -/
noncomputable def freed (P : Pool) (g : Attempt → Prop) (x : Held Part) : Held Part :=
  { x with state := if ∃ a ∈ P.attempts, g a ∧ x.state = .bound a.name then .free else x.state }
@[simp] theorem freed_name (x : Held Part) : (freed P g x).name = x.name := rfl
@[simp] theorem freed_item (x : Held Part) : (freed P g x).item = x.item := rfl
theorem freed_state (x : Held Part) : (freed P g x).state = x.state ∧ (¬ ∃ a ∈ P.attempts, g a ∧ x.state = .bound a.name) ∨
    (freed P g x).state = .free ∧ ∃ a ∈ P.attempts, g a ∧ x.state = .bound a.name := by
  by_cases c : ∃ a ∈ P.attempts, g a ∧ x.state = .bound a.name
  · exact .inr ⟨if_pos c, c⟩
  · exact .inl ⟨if_neg c, c⟩
theorem freed_of_not_bound {x : Held Part} (c : ∀ y, x.state ≠ .bound y) : freed P g x = x := by
  have : ¬ ∃ a ∈ P.attempts, g a ∧ x.state = .bound a.name := fun ⟨a, _, _, e⟩ => c _ e
  simp [freed, this]

/-- Q is P with the attempts that g marks closed, and without the parts and gates that h and j mark. -/
structure Cut (P Q : Pool) (g : Attempt → Prop) (h : Held Part → Prop) (j : Held Gate → Prop) : Prop where
  names : (Q.parts.map (·.name)).Nodup ∧ (Q.gates.map (·.name)).Nodup ∧ (Q.attempts.map (·.name)).Nodup
  attempts : ∀ a, a ∈ Q.attempts ↔ a ∈ P.attempts ∧ ¬ g a
  parts : ∀ y, y ∈ Q.parts ↔ ∃ x ∈ P.parts, ¬ h x ∧ y = freed P g x
  gates : ∀ y, y ∈ Q.gates ↔ y ∈ P.gates ∧ ¬ j y
  broken : Q.broken = true ↔ P.broken = true ∨ (∃ a ∈ P.attempts, g a ∧ a.started) ∨ (∃ x ∈ P.parts, h x ∧ x.state = .spent) ∨
    ∃ x ∈ P.gates, j x ∧ x.state ≠ .free
  size : Q.size ≤ P.size

theorem Cut.congr {g' h' j'} (c : Cut P Q g h j) (eg : ∀ a ∈ P.attempts, g a ↔ g' a) (eh : ∀ x ∈ P.parts, h x ↔ h' x)
    (ej : ∀ x ∈ P.gates, j x ↔ j' x) : Cut P Q g' h' j' := by
  have f : ∀ x, freed P g x = freed P g' x := fun x => by
    simp only [freed]; congr 2; exact propext (exists_congr fun a => and_congr_right fun ha => by rw [eg a ha])
  refine ⟨c.names, fun a => ?_, fun y => ?_, fun y => ?_, ?_, c.size⟩
  · rw [c.attempts]; exact and_congr_right fun ha => by rw [eg a ha]
  · rw [c.parts]; exact exists_congr fun x => and_congr_right fun hx => by rw [eh x hx, f]
  · rw [c.gates]; exact and_congr_right fun ha => by rw [ej y ha]
  · rw [c.broken]
    refine or_congr_right (or_congr ?_ (or_congr ?_ ?_)) <;> refine exists_congr fun x => and_congr_right fun hx => ?_
    · rw [eg x hx]
    · rw [eh x hx]
    · rw [ej x hx]

theorem Cut.sound (c : Cut P Q g h j) (s : P.Sound p) (hg : ∀ a ∈ P.attempts, ∀ x ∈ P.parts, h x → x.state = .bound a.name → g a) :
    Q.Sound p := by
  refine ⟨c.names, fun y hy => ?_, fun y hy => s.gates y ((c.gates y).1 hy).1, fun a ha => ?_⟩
  · obtain ⟨x, hx, -, rfl⟩ := (c.parts y).1 hy
    refine ⟨(s.parts x hx).1, fun z e => ?_⟩
    rcases freed_state (P := P) (g := g) x with ⟨e', no⟩ | ⟨e', -⟩ <;> rw [e'] at e
    · obtain ⟨a, ha, rfl, k⟩ := (s.parts x hx).2 z e
      exact ⟨a, (c.attempts a).2 ⟨ha, fun t => no ⟨a, ha, t, e⟩⟩, rfl, k⟩
    · cases e
  · obtain ⟨ha, ng⟩ := (c.attempts a).1 ha
    obtain ⟨f1, f2, f3, k, there⟩ := s.attempts a ha
    refine ⟨f1, f2, f3, fun y hy e => ?_, ?_⟩
    · obtain ⟨x, hx, -, rfl⟩ := (c.parts y).1 hy
      obtain ⟨kind, st⟩ := k x hx e
      refine ⟨kind, ?_⟩
      rcases freed_state (P := P) (g := g) x with ⟨e', -⟩ | ⟨-, b, hb, gb, eb⟩
      · rwa [e']
      · rcases st with st | st
        · rw [eb] at st
          exact absurd (same_of_name s.names.2.2 hb ha (State.bound.inj st) ▸ gb) ng
        · rw [eb] at st; cases st.1
    · rcases there with ⟨x, hx, e⟩ | ⟨st, br⟩
      · by_cases hh : h x
        · rcases (k x hx e).2 with st | st
          · exact absurd (hg a ha x hx hh st) ng
          · exact .inr ⟨st.2, c.broken.2 (.inr (.inr (.inl ⟨x, hx, hh, st.1⟩)))⟩
        · exact .inl ⟨_, (c.parts _).2 ⟨x, hx, hh, rfl⟩, e⟩
      · exact .inr ⟨st, c.broken.2 (.inl br)⟩

theorem Cut.spares (c : Cut P Q g h j) : P.Spares Q := by
  intro nb
  have n := mt c.broken.2 (by simp [nb])
  simp only [not_or, not_exists, not_and] at n
  refine ⟨by simpa using n.1, fun a ha st => (c.attempts a).2 ⟨ha, fun t => n.2.1 a ha t st⟩,
    fun x hx st => (c.gates x).2 ⟨hx, fun t => n.2.2.2 x hx t st⟩, fun x hx st => (c.parts x).2 ⟨x, hx, fun t => n.2.2.1 x hx t st, ?_⟩⟩
  exact (freed_of_not_bound (by simp [st])).symm

/-- Two such steps make one, if the second one marks parts by their names. -/
theorem Cut.trans {R : Pool} {g' j'} {h' : Name → Prop} (c : Cut P Q g h j) (d : Cut Q R g' (h' ·.name) j') :
    Cut P R (fun a => g a ∨ g' a) (fun x => h x ∨ h' x.name) (fun x => j x ∨ j' x) := by
  have two : ∀ x, freed Q g' (freed P g x) = freed P (fun a => g a ∨ g' a) x := fun x => by
    rcases freed_state (P := P) (g := g) x with ⟨e, no⟩ | ⟨e, a, ha, ga, ea⟩
    · simp only [freed] at e ⊢
      simp only [e]; congr 2
      refine propext ⟨fun ⟨a, ha, t, u⟩ => ⟨a, ((c.attempts a).1 ha).1, .inr t, u⟩, fun ⟨a, ha, t, u⟩ => ?_⟩
      have ng : ¬ g a := fun v => no ⟨a, ha, v, u⟩
      exact ⟨a, (c.attempts a).2 ⟨ha, ng⟩, t.resolve_left ng, u⟩
    · rw [freed_of_not_bound (by simp [e])]
      simp only [freed] at e ⊢
      rw [e, if_pos ⟨a, ha, .inl ga, ea⟩]
  refine ⟨d.names, fun a => ?_, fun y => ?_, fun y => ?_, ?_, d.size.trans c.size⟩
  · rw [d.attempts, c.attempts]; tauto
  · rw [d.parts]
    constructor
    · rintro ⟨z, hz, n', rfl⟩
      obtain ⟨x, hx, n, rfl⟩ := (c.parts z).1 hz
      exact ⟨x, hx, not_or.2 ⟨n, n'⟩, two x⟩
    · rintro ⟨x, hx, n, rfl⟩
      exact ⟨_, (c.parts _).2 ⟨x, hx, (not_or.1 n).1, rfl⟩, (not_or.1 n).2, (two x).symm⟩
  · rw [d.gates, c.gates]; tauto
  · rw [d.broken, c.broken]
    constructor
    · rintro ((a | ⟨a, ha, t, u⟩ | ⟨x, hx, t, u⟩ | ⟨x, hx, t, u⟩) | ⟨a, ha, t, u⟩ | ⟨z, hz, t, u⟩ | ⟨x, hx, t, u⟩)
      · exact .inl a
      · exact .inr (.inl ⟨a, ha, .inl t, u⟩)
      · exact .inr (.inr (.inl ⟨x, hx, .inl t, u⟩))
      · exact .inr (.inr (.inr ⟨x, hx, .inl t, u⟩))
      · exact .inr (.inl ⟨a, ((c.attempts a).1 ha).1, .inr t, u⟩)
      · obtain ⟨x, hx, -, rfl⟩ := (c.parts z).1 hz
        refine .inr (.inr (.inl ⟨x, hx, .inr t, ?_⟩))
        rcases freed_state (P := P) (g := g) x with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] at u
        · exact u
        · cases u
      · exact .inr (.inr (.inr ⟨x, ((c.gates x).1 hx).1, .inr t, u⟩))
    · rintro (a | ⟨a, ha, t, u⟩ | ⟨x, hx, t, u⟩ | ⟨x, hx, t, u⟩)
      · exact .inl (.inl a)
      · by_cases v : g a
        · exact .inl (.inr (.inl ⟨a, ha, v, u⟩))
        · exact .inr (.inl ⟨a, (c.attempts a).2 ⟨ha, v⟩, t.resolve_left v, u⟩)
      · by_cases v : h x
        · exact .inl (.inr (.inr (.inl ⟨x, hx, v, u⟩)))
        · exact .inr (.inr (.inl ⟨x, (c.parts x).2 ⟨x, hx, v, (freed_of_not_bound (by simp [u])).symm⟩, t.resolve_left v, u⟩))
      · by_cases v : j x
        · exact .inl (.inr (.inr (.inr ⟨x, hx, v, u⟩)))
        · exact .inr (.inr (.inr ⟨x, (c.gates x).2 ⟨hx, v⟩, t.resolve_left v, u⟩))

/-- Closing a list of attempts. -/
theorem closed_cut (n : (P.parts.map (·.name)).Nodup ∧ (P.gates.map (·.name)).Nodup) {left gone : List Attempt}
    (nl : (left.map (·.name)).Nodup) (hl : ∀ a, a ∈ left ↔ a ∈ P.attempts ∧ ¬ g a) (hg : ∀ a, a ∈ gone ↔ a ∈ P.attempts ∧ g a)
    (len : left.length ≤ P.attempts.length) : Cut P (P.closed left gone) g (fun _ => False) (fun _ => False) := by
  refine ⟨⟨by simpa [closed] using n.1, n.2, nl⟩, hl, fun y => ?_, by simp [closed], ?_, by simp [closed, size]; omega⟩
  · simp only [closed, mem_release, not_false_eq_true, true_and, freed, hg, and_assoc]
    exact exists_congr fun x => and_congr_right fun _ => by congr!
  · simp [closed, hg, and_assoc]
theorem shut_cut (s : P.Sound p) (g) : Cut P (P.shut g) g (fun _ => False) (fun _ => False) :=
  closed_cut ⟨s.names.1, s.names.2.1⟩ (left_nodup g s.names.2.2) (fun _ => mem_left) (fun _ => mem_gone) (left_length ..)
/-- Taking parts or gates out. -/
theorem parts_cut (s : P.Sound p) {l : List (Held Part)} {b : Bool} (nl : (l.map (·.name)).Nodup) (hl : ∀ x, x ∈ l ↔ x ∈ P.parts ∧ ¬ h x)
    (len : l.length ≤ P.parts.length) (hb : b = true ↔ P.broken = true ∨ ∃ x ∈ P.parts, h x ∧ x.state = .spent) :
    Cut P { P with parts := l, broken := b } (fun _ => False) h (fun _ => False) :=
  ⟨⟨nl, s.names.2⟩, by simp, by simp [hl, freed], by simp, by simpa using hb, by simp [size]; omega⟩
theorem gates_cut (s : P.Sound p) (j) {b : Bool} (hb : b = true ↔ P.broken = true ∨ ∃ x ∈ P.gates, j x ∧ x.state ≠ .free) :
    Cut P { P with gates := (without j P.gates).1, broken := b } (fun _ => False) (fun _ => False) j :=
  ⟨⟨s.names.1, left_nodup j s.names.2.1, s.names.2.2⟩, by simp, by simp [freed], by simp, by simpa using hb,
    by have := left_length j P.gates; simp [size]; omega⟩
end Refine.Yedoma.Proof
