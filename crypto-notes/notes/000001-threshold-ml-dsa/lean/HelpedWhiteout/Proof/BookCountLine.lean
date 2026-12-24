import HelpedWhiteout.Proof.PlanBook
/-! # Along each written state, every ledger passes on what the ledgers before it account for -/
noncomputable section
namespace HelpedWhiteout.Book.Count
open Classical Finset Function
variable {n : ℕ} {D ι X Y : Type} {B : Board n} {s : State n D ι X Y}

theorem log_put (p : ℕ) (a : Proc n D ι X) (e : List (Event n D ι X Y)) : s.log ⊆ (s.put p a e).log :=
  List.subset_append_right _ _
theorem log_write (p : ℕ) (a : Proc n D ι X) (l : Ledger n D ι) (e : Saved n D ι → Event n D ι X Y) :
    s.log ⊆ (s.write all p a l e).log := by
  unfold State.write
  split_ifs
  · exact List.subset_append_right _ _
  · exact List.Subset.refl _
theorem log_onHeld (p : ℕ) (rid : D) (f : Proc n D ι X → Held n D ι X → State n D ι X Y) (hf : ∀ a h, s.log ⊆ (f a h).log) :
    s.log ⊆ (s.onHeld p rid f).log := by
  unfold State.onHeld
  rcases s.procs p with _ | a
  · exact List.Subset.refl _
  · simp only [Option.elim_some]
    rcases a.held rid with _ | h
    · exact List.Subset.refl _
    · exact hf a h
/-- The log only grows. -/
theorem log_next (x : Move n D ι X Y) : s.log ⊆ (next B all s x).log := by
  cases x with
  | start p i => exact log_put _ _ _
  | restore i sv => exact List.subset_cons_self _ _
  | hello p x =>
    simp only [next]
    rcases s.procs p with _ | a
    · exact List.Subset.refl _
    · exact log_put _ _ _
  | deal p b keep cm =>
    simp only [next]
    rcases s.procs p with _ | a
    · exact List.Subset.refl _
    · simp only [Option.elim_some]
      split
      · exact log_write _ _ _ _
      · split
        · exact log_write _ _ _ _
        · exact log_put _ _ _
  | admit p rid al => exact log_onHeld _ _ _ fun _ _ => log_put _ _ _
  | reveal p msg rq => exact log_onHeld _ _ _ fun _ _ => log_put _ _ _
  | answer p rid k e =>
    refine log_onHeld _ _ _ fun a h => ?_
    rcases (h.token k).bind (·.bound) with _ | rq
    · exact List.Subset.refl _
    · exact log_put _ _ _
  | close p rid => exact log_onHeld _ _ _ fun _ _ => log_put _ _ _
  | settle p t R =>
    simp only [next]
    rcases s.procs p with _ | a
    · exact List.Subset.refl _
    · exact log_write _ _ _ _

/-- A relation between an older and a newer ledger that each write keeps, given the reports of the log `L`. -/
structure Passing (B : Board n) (L : List (Event n D ι X Y)) (P : Ledger n D ι → Ledger n D ι → Prop) : Prop where
  trans : ∀ {a b c}, P a b → P b c → P a c
  above : ∀ {a b}, b.Above a → P a b
  settle : ∀ (a : Ledger n D ι) t R, (∀ x ∈ R, B.f < #x.1 ∧ x.1 ⊆ t.S ∧ ∀ i ∈ x.1 \ B.C, .closed i t.rid (x.2 i) ∈ L) →
    P a ⟨a.U + settled B all t R, a.O.erase t⟩
variable {L : List (Event n D ι X Y)} {P : Ledger n D ι → Ledger n D ι → Prop}
/-- Each two ledgers of a state stand in the relation, the older first. -/
def Good (P : Ledger n D ι → Ledger n D ι → Prop) (sv : Saved n D ι) : Prop :=
  ∀ a b : Saved n D ι, a <:+ b → b <:+ sv → P (a.headD .empty) (b.headD .empty)
theorem Passing.refl (h : Passing B L P) (a : Ledger n D ι) : P a a := h.above ⟨fun _ => le_rfl, Subset.refl _⟩
theorem Good.cons (h : Passing B L P) {sv : Saved n D ι} (g : Good P sv) {l : Ledger n D ι} (hl : P (sv.headD .empty) l) :
    Good P (l :: sv) := by
  intro a b ab bs
  rcases List.suffix_cons_iff.1 bs with rfl | bs
  · rcases List.suffix_cons_iff.1 ab with rfl | ab
    · exact h.refl _
    · exact h.trans (g a sv ab List.suffix_rfl) hl
  · exact g a b ab bs
theorem good_start (h : Passing B L P) : Good P [.empty] :=
  Good.cons h (fun a b ab bs => by
    obtain rfl := List.suffix_nil.1 bs
    obtain rfl := List.suffix_nil.1 ab
    exact h.refl _) (h.refl _)

/-- The state that an event wrote. -/
def saved : Event n D ι X Y → Option (Saved n D ι)
  | .wrote _ sv => some sv
  | .dealt _ _ sv _ => some sv
  | _ => none
structure Safe (P : Ledger n D ι → Ledger n D ι → Prop) (s : State n D ι X Y) : Prop where
  last : ∀ p a, s.procs p = some a → Good P a.last
  disk : ∀ i, Good P (s.disk i)
  log : ∀ e ∈ s.log, ∀ sv, saved e = some sv → Good P sv
theorem Safe.put (c : Safe P s) (p : ℕ) (a : Proc n D ι X) (es : List (Event n D ι X Y)) (ha : Good P a.last)
    (he : ∀ e ∈ es, ∀ sv, saved e = some sv → Good P sv) : Safe P (s.put p a es) where
  last p' a' h := by
    by_cases e : p' = p
    · subst e
      obtain rfl : a = a' := by simpa [State.put] using h
      exact ha
    · exact c.last p' a' (by simpa [State.put, e] using h)
  disk := c.disk
  log e h := (List.mem_append.1 h).elim (he e) (c.log e)
theorem Safe.write (c : Safe P s) (p : ℕ) (a : Proc n D ι X) (l : Ledger n D ι) (e : Saved n D ι → Event n D ι X Y)
    (ha : Good P (l :: a.last)) (he : ∀ sv, saved (e sv) = some sv) : Safe P (s.write all p a l e) := by
  unfold State.write
  split_ifs
  · have q := c.put p { a with last := l :: a.last } [e (l :: a.last)] ha fun x hx sv hs => by
      obtain rfl := List.mem_singleton.1 hx
      obtain rfl := Option.some.inj ((he _).symm.trans hs)
      exact ha
    refine ⟨q.last, fun i => ?_, q.log⟩
    by_cases h : i = a.i
    · subst h
      simpa using ha
    · simpa [h] using c.disk i
  · refine ⟨fun p' a' h => ?_, c.disk, c.log⟩
    by_cases e : p' = p
    · subst e
      simp at h
    · exact c.last p' a' (by simpa [e] using h)
theorem Safe.onHeld (c : Safe P s) (p : ℕ) (rid : D) (f : Proc n D ι X → Held n D ι X → State n D ι X Y)
    (hf : ∀ a h, Good P a.last → Safe P (f a h)) : Safe P (s.onHeld p rid f) := by
  unfold State.onHeld
  rcases hp : s.procs p with _ | a
  · exact c
  · simp only [Option.elim_some]
    rcases a.held rid with _ | h
    · exact c
    · exact hf a h (c.last p a hp)

theorem Safe.next (h : Passing B L P) (c : Safe P s) (hL : s.log ⊆ L) (x : Move n D ι X Y) (ok : Ok B all s x)
    (id : Ideal B all s x) : Safe P (next B all s x) := by
  cases x with
  | start p i => exact c.put _ _ _ (c.disk i) (by simp)
  | restore i sv =>
    refine ⟨fun p a e => ?_, fun i' => ?_, fun e he => ?_⟩
    · obtain ⟨a', e', rfl⟩ := Option.map_eq_some_iff.1 e
      exact c.last p a' e'
    · by_cases e : i' = i
      · subst e
        have : Good P sv := by
          rcases ok with rfl | e | ⟨b, o, e⟩
          · exact good_start h
          · exact c.log _ e _ rfl
          · exact c.log _ e _ rfl
        simpa [Book.next] using this
      · simpa [Book.next, e] using c.disk i'
    · rcases List.mem_cons.1 he with rfl | he
      · simp [saved]
      · exact c.log e he
  | hello p x =>
    simp only [Book.next]
    rcases hp : s.procs p with _ | a
    · exact c
    · exact c.put _ _ _ (c.last p a hp) (by simp [saved])
  | deal p b keep cm =>
    obtain ⟨a, hp, -, -, -, hU, hO⟩ := ok
    have hp : s.procs p = some a := hp
    have ab : P a.led b.led := h.above ⟨hU rfl, hO rfl⟩
    simp only [Book.next, hp, Option.elim_some]
    split
    · exact c.write _ _ _ _ ((c.last p a hp).cons h (h.trans ab (h.above ⟨fun _ => le_rfl, subset_insert _ _⟩))) fun _ => rfl
    · split
      · exact c.write _ _ _ _ ((c.last p a hp).cons h ab) fun _ => rfl
      · exact c.put _ _ _ (c.last p a hp) (by simp)
  | admit p rid al => exact c.onHeld _ _ _ fun _ _ g => c.put _ _ _ g (by cases al <;> simp [saved])
  | reveal p msg rq => exact c.onHeld _ _ _ fun _ _ g => c.put _ _ _ g (by simp [saved])
  | answer p rid k e =>
    refine c.onHeld _ _ _ fun a h g => ?_
    rcases (h.token k).bind (·.bound) with _ | rq
    · exact c
    · exact c.put _ _ _ g (by cases e <;> simp [saved])
  | close p rid => exact c.onHeld _ _ _ fun _ _ g => c.put _ _ _ g (by simp [saved])
  | settle p t R =>
    obtain ⟨a, hp, -, hR⟩ := ok
    have hp : s.procs p = some a := hp
    simp only [Book.next, hp, Option.elim_some]
    exact c.write _ _ _ _ ((c.last p a hp).cons h (h.settle a.led t R fun x hx =>
      ⟨(hR x hx).1 rfl, (hR x hx).2 rfl, fun i hi => hL (id rfl x hx i hi)⟩)) fun _ => rfl

theorem safe (h : Passing B L P) (r : Reach B all s) (hL : s.log ⊆ L) : Safe P s := by
  induction r with
  | start => exact ⟨fun p a e => by simp [State.start] at e, fun _ => good_start h, fun e he => by simp [State.start] at he⟩
  | step x _ ok id ih =>
    have := List.Subset.trans (log_next (B := B) x) hL
    exact (ih this).next h this x ok id
end HelpedWhiteout.Book.Count
