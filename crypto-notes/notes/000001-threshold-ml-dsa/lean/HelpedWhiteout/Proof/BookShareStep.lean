import HelpedWhiteout.Proof.BookShareAt
/-! # The steps of the machine in four shapes: what they do to disks, nonces and the events that carry time -/
namespace HelpedWhiteout.Book.Share
open Classical Function
variable {n : ℕ} {D ι X Y : Type} {B : Board n}

/-- Restores, new nonces and Deals. -/
def Loud : Event n D ι X Y → Prop
  | .restore _ | .hello _ _ | .dealt _ _ _ _ => True
  | _ => False
/-- The process `a'` is `a`, with its nonce kept or dropped. -/
def Kept (a a' : Proc n D ι X) : Prop := a'.i = a.i ∧ a'.last = a.last ∧ a'.old = a.old ∧ (a'.nonce = none ∨ a'.nonce = a.nonce)
inductive Shift (s : State n D ι X Y) : State n D ι X Y → Prop
  | quiet (s' : State n D ι X Y) (es : List (Event n D ι X Y)) : s'.disk = s.disk → s'.log = es ++ s.log → (∀ e ∈ es, ¬ Loud e) →
      (∀ p a', s'.procs p = some a' → (a'.nonce = none ∧ a'.old = false ∧ a'.last = s.disk a'.i) ∨
        ∃ a, s.procs p = some a ∧ Kept a a') → Shift s s'
  | restore (i : Fin n) (sv : Saved n D ι) :
      Shift s ⟨fun p => (s.procs p).map fun a => { a with old := a.old || a.i = i }, update s.disk i sv, .restore i :: s.log⟩
  | hello (p : ℕ) (a : Proc n D ι X) (x : D) : s.procs p = some a → (∀ j b sv o, .dealt j b sv o ∈ s.log → b.nonce a.i ≠ x) →
      Shift s ⟨update s.procs p (some { a with nonce := x }), s.disk, .hello a.i x :: s.log⟩
  | write (p : ℕ) (a a' : Proc n D ι X) (l : Ledger n D ι) (e : Event n D ι X Y) : s.procs p = some a → s.disk a.i = a.last →
      Kept a a' → (¬ Loud e ∨ ∃ b, e = .dealt a.i b (l :: a.last) a.old ∧ a.nonce = some (b.nonce a.i) ∧ a'.nonce = none) →
      Shift s ⟨update s.procs p (some { a' with last := l :: a.last }), update s.disk a.i (l :: a.last), e :: s.log⟩

variable {s : State n D ι X Y}
theorem Kept.refl (a : Proc n D ι X) : Kept a a := ⟨rfl, rfl, rfl, .inr rfl⟩
theorem Shift.same : Shift s s := .quiet s [] rfl rfl (by simp) fun _ a h => .inr ⟨a, h, .refl a⟩
theorem Shift.put {p : ℕ} {a a' : Proc n D ι X} {es : List (Event n D ι X Y)} (h : s.procs p = some a) (hk : Kept a a')
    (he : ∀ e ∈ es, ¬ Loud e) : Shift s (s.put p a' es) := by
  refine .quiet _ es rfl rfl he fun q c hc => .inr ?_
  by_cases hq : q = p
  · subst hq
    obtain rfl : a' = c := by simpa [State.put] using hc
    exact ⟨a, h, hk⟩
  · exact ⟨c, by simpa [State.put, hq] using hc, .refl c⟩
theorem Shift.wrote {p : ℕ} {a a' : Proc n D ι X} {l : Ledger n D ι} {e : Saved n D ι → Event n D ι X Y} (h : s.procs p = some a)
    (hk : Kept a a') (he : ¬ Loud (e (l :: a.last)) ∨
      ∃ b, e (l :: a.last) = .dealt a.i b (l :: a.last) a.old ∧ a.nonce = some (b.nonce a.i) ∧ a'.nonce = none) :
    Shift s (s.write all p a' l e) := by
  unfold State.write
  split_ifs with hc
  · have hd : s.disk a.i = a.last := by rw [← hk.1, ← hk.2.1]; exact hc rfl
    have := Shift.write p a a' l _ h hd hk he
    rw [← hk.1, ← hk.2.1] at this
    exact this
  · refine .quiet _ [] rfl rfl (by simp) fun q c hc => .inr ?_
    by_cases hq : q = p
    · subst hq
      simp at hc
    · exact ⟨c, by simpa [hq] using hc, .refl c⟩
theorem Shift.onHeld {p : ℕ} {rid : D} {f : Proc n D ι X → Held n D ι X → State n D ι X Y}
    (h : ∀ a c, s.procs p = some a → Shift s (f a c)) : Shift s (s.onHeld p rid f) := by
  unfold State.onHeld
  cases ha : s.procs p with
  | none => exact .same
  | some a =>
    cases hc : a.held rid with
    | none => simpa [hc] using Shift.same
    | some c => simpa [hc] using h a c ha

theorem shift_next (x : Move n D ι X Y) (ho : Ok B all s x) (hi : Ideal B all s x) : Shift s (next B all s x) := by
  cases x with
  | start p i =>
    refine .quiet _ [] rfl rfl (by simp) fun q c hc => ?_
    by_cases hq : q = p
    · subst hq
      obtain rfl : (⟨i, s.disk i, none, fun _ => none, false⟩ : Proc n D ι X) = c := by simpa [next, State.put] using hc
      exact .inl ⟨rfl, rfl, rfl⟩
    · exact .inr ⟨c, by simpa [next, State.put, hq] using hc, .refl c⟩
  | restore i sv => exact .restore i sv
  | hello p x =>
    cases ha : s.procs p with
    | none => exact absurd ha ho
    | some a =>
      simp only [next, ha, Option.elim]
      exact .hello p a x ha ((hi a ha).2 rfl)
  | deal p b keep cm =>
    obtain ⟨a, ha, -, -, hn, -⟩ := ho
    have ha : s.procs p = some a := ha
    simp only [next, ha, Option.elim, if_true]
    by_cases hr : True → B.Room b.toOrder
    · rw [if_pos hr]
      exact .wrote ha ⟨rfl, rfl, rfl, .inl rfl⟩ (.inr ⟨b, rfl, hn, rfl⟩)
    · rw [if_neg hr]
      cases keep
      · exact .put ha ⟨rfl, rfl, rfl, .inl rfl⟩ (by simp)
      · exact .wrote ha ⟨rfl, rfl, rfl, .inl rfl⟩ (.inl id)
  | admit p rid w =>
    refine .onHeld fun a c ha => .put ha ⟨rfl, rfl, rfl, .inr rfl⟩ fun e he => ?_
    cases w
    · simp at he
    · obtain rfl : e = .sure a.i c.b := by simpa using he
      exact id
  | reveal p msg rq =>
    refine .onHeld fun a c ha => .put ha ⟨rfl, rfl, rfl, .inr rfl⟩ fun e he => ?_
    obtain rfl := List.mem_singleton.mp he
    exact id
  | answer p rid k w =>
    refine .onHeld fun a c ha => ?_
    cases (c.token k).bind (·.bound) with
    | none => exact .same
    | some rq =>
      refine .put ha ⟨rfl, rfl, rfl, .inr rfl⟩ fun e he => ?_
      obtain ⟨z, -, rfl⟩ := List.mem_map.mp he
      exact id
  | close p rid =>
    refine .onHeld fun a c ha => .put ha ⟨rfl, rfl, rfl, .inr rfl⟩ fun e he => ?_
    obtain rfl := List.mem_singleton.mp he
    exact id
  | settle p t R =>
    obtain ⟨a, ha, -⟩ := ho
    have ha : s.procs p = some a := ha
    simp only [next, ha, Option.elim]
    exact .wrote ha (.refl a) (.inl id)
end HelpedWhiteout.Book.Share
