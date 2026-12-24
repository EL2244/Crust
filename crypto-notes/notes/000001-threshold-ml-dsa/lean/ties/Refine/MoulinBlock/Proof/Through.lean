import Refine.MoulinBlock.Statement.Walked
import Refine.MoulinUnaided.Proof.Bytes
import Refine.MoulinUnaided.Proof.Cut
/-! # What a signer went through when it comes to the loading round -/
noncomputable section
namespace Refine.MoulinBlock.Met
open Classical Common _root_.Moulin
open Refine.MoulinUnaided.Wire hiding Form
variable [set : Grade] {ε ω : Type} {O : Calls} {E : Engine ε ω} {run : BlockRun ω} {q : Party (Blocking ε ω)} {x : BlockKept}

omit set in
theorem bound {α β : Type} {a : Except Abort α} {f : α → Except Abort β} {b} (h : a >>= f = .ok b) : ∃ y, a = .ok y ∧ f y = .ok b := by
  cases a with
  | error _ => cases h
  | ok y => exact ⟨y, rfl, h⟩
omit set in
theorem due_ok {α : Type} {a : Option α} {y} (h : due a = .ok y) : a = some y := by
  cases a <;> cases h; rfl
/-- The reply has the form of the round, and lists the party's own entries. -/
structure Came (p : Party (Blocking ε ω)) (l : Landed) : Prop where
  form : ∃ y, land p.waiting.fields p.ch.parties p.ch.place y = some l
  own : ∀ i f, p.waiting.fields[i]? = some f → f.Lists → p.ch.place ∈ p.ch.parties.places f.src → f.ReadBy p.ch.parties p.ch.place →
    l.entry i p.ch.place = p.waiting.data.getD i []
/-- The channel on which the step runs. -/
def stepped (O : Calls) (p : Party (Blocking ε ω)) (l : Landed) : Chan :=
  if p.state.phase matches .nonces then { p.ch.absorb O l with task := some p.state.task }.absorb O l else p.ch.absorb O l
theorem turn {p p' : Party (Blocking ε ω)} {y l} (h : (Party.round O (blocking O E run) (some p) y).2 = some p')
    (hl : land p.waiting.fields p.ch.parties p.ch.place y = some l) :
    Came p l ∧ ∃ r s, p.state.next O E run (stepped O p l) l = .ok (r, s) ∧ p' = ⟨(stepped O p l).sent, s, r⟩ := by
  simp only [Party.round] at h
  split at h <;> try (cases h; done)
  all_goals
    rename_i e
    obtain ⟨⟨l', ch⟩, e1, e2⟩ := bound e
    simp only [Chan.receive, hl] at e1
    obtain ⟨_, c1, e1⟩ := bound e1
    obtain ⟨_, -, e1⟩ := bound e1
    cases e1
    have own := by_contra fun c => by rw [check, if_neg c] at c1; cases c1
    simp only [blocking] at e2
    split at e2
    · obtain ⟨_, -, e2⟩ := bound e2; cases e2
    obtain ⟨⟨r, s⟩, e4, e3⟩ := bound e2
    cases e3
  cases h
  exact ⟨⟨⟨y, hl⟩, own⟩, _, _, e4, rfl⟩
theorem late {p : Party (Blocking ε ω)} {t} (h : Through O (blocking O E run) p t q) (hq : q.state.phase = .load x) :
    ((∃ k b, p.state.phase = .commit k b) ∨ (∃ k l b, p.state.phase = .open k l b) → False) ∧
      ∀ y, p.state.phase = .load y → t = [] := by
  induction h with
  | done p => exact ⟨(by rintro (⟨_, _, e⟩ | ⟨_, _, _, e⟩) <;> (rw [hq] at e; cases e)), fun _ _ => rfl⟩
  | reply h hl _ ih =>
    obtain ⟨-, r, s, e, rfl⟩ := turn h hl
    refine ⟨?_, fun y c => ((ih hq).1 (.inl ?_)).elim⟩
    · rintro (⟨_, _, c⟩ | ⟨_, _, _, c⟩) <;> simp only [Blocking.next, c] at e <;> cases e
      exact (ih hq).1 (.inr ⟨_, _, _, rfl⟩)
    · simp only [Blocking.next, c, Blocking.checkKey] at e
      obtain ⟨_, -, e⟩ := bound e
      cases e; exact ⟨_, _, rfl⟩
theorem adv {p : Party (Blocking ε ω)} {t} (h : Through O (blocking O E run) p t q) (hq : q.state.phase = .load x)
    (hp : ∀ y, p.state.phase ≠ .load y) : ∃ l t' r s, t = (p, l) :: t' ∧ Came p l ∧ p.state.next O E run (stepped O p l) l = .ok (r, s) ∧
      Through O (blocking O E run) ⟨(stepped O p l).sent, s, r⟩ t' q := by
  cases h with
  | done => exact (hp _ hq).elim
  | reply h hl rest => obtain ⟨c, r, s, e, rfl⟩ := turn h hl; exact ⟨_, _, r, s, rfl, c, e, rest⟩
/-- The channel c is that of the session whose first reply gave c₁. -/
structure On (c₁ c : Chan) : Prop where
  (parties : c.parties = c₁.parties) (place : c.place = c₁.place) (party : c.party = true) (sid : c.sid = c₁.sid) (task : c.task = none)
omit set in
theorem On.next {c₁ c : Chan} (h : On c₁ c) (l) : On c₁ (c.absorb O l) ∧ On c₁ (c.absorb O l).sent := by
  obtain ⟨a, b, c, d, e⟩ := h
  simp only [Chan.absorb, e, Chan.sent]
  exact ⟨⟨a, b, c, d, rfl⟩, a, b, c, d, rfl⟩
omit set in
theorem values_len {n ps j y l} (old : ¬ ps.IsNew j) (h : land [.values n] ps j y = some l) : (l.values P 0).length = n := by
  have read : (Field.values n).ReadBy ps j := .inl old
  simp only [land, List.flatMap_cons, List.flatMap_nil, List.append_nil, if_pos read, if_neg old, List.map_cons, List.map_nil] at h
  split_ifs at h with c
  cases h
  exact (inverts.2.2.1 n _ c.2.1).1
omit set in
theorem own_len {f : Field} {fs ps j y l n} (e : f.own ps j = [.mod P n]) (h : land (f :: fs) ps j y = some l) :
    (readMod P (l.own.getD 0 [])).length = n := by
  unfold land at h
  extract_lets read front c at h
  split at h <;> cases h
  rename_i c
  have := c.2.2
  rw [List.flatMap_cons, fits_append, e] at this
  simp only [List.map_cons, cut, List.getD_cons_zero, e]
  exact (inverts.2.2.1 n _ this.1).1
/-- The rounds of the program, up to the first round of the final check. -/
theorem walks {c₁ : Chan} (old : ¬ c₁.parties.IsNew c₁.place) (hq : q.state.phase = .load x) (S : Steps (BlockKept × ω)) :
    ∀ (s : Blocking ε ω) ch l r s' t, On c₁ ch → s.proceed O E ch l S = .ok (r, s') →
      Through O (blocking O E run) ⟨ch.sent, s', r⟩ t q → ∃ prog rest tr out, ∃ p : Party (Blocking ε ω), t = prog ++ rest ∧ Goes S tr out ∧
        List.Forall₂ (fun y v => ∃ ch : Chan, y.1.ch = ch.sent ∧ y.1.waiting = MoulinUnaided.Wire.Prep.opening O ch v) prog (tr.map (·.1)) ∧
        prog.map (·.2.values P 0) = tr.map (·.2) ∧ Through O (blocking O E run) p rest q ∧ On c₁ p.ch ∧
        p.state = { s with phase := .final 0 out.1 out.2 } := by
  induction S with
  | done b =>
    intro s ch l r s' t on e th
    obtain ⟨out, rfl, e⟩ := bound e
    obtain ⟨k, w⟩ := out
    have e : s.final O E ch l 0 k w = _ := e
    simp only [Blocking.final, MoulinUnaided.Wire.Prep.finalCheck, on.party] at e
    cases e
    exact ⟨[], t, [], (k, w), _, rfl, .done _, .nil, rfl, th, ⟨on.1, on.2, on.3, on.4, on.5⟩, rfl⟩
  | round v next ih =>
    intro s ch l r s' t on e th
    cases e
    obtain ⟨l', t', r, s', rfl, came, e, th⟩ := adv th hq nofun
    have on' : On c₁ ch.sent := ⟨on.1, on.2, on.3, on.4, on.5⟩
    obtain ⟨prog, rest, tr, out, p, rfl, go, f, g, th, h1, h2⟩ := ih _ _ _ _ _ _ _ (on'.next l').1 e th
    obtain ⟨y, hy⟩ := came.form
    exact ⟨_ :: prog, rest, (v, _) :: tr, out, p, rfl, .round (values_len (by rw [on'.1, on'.2]; exact old) hy) go,
      .cons ⟨ch, rfl, rfl⟩ f, congrArg (_ :: ·) g, th, h1, h2⟩
end Refine.MoulinBlock.Met
