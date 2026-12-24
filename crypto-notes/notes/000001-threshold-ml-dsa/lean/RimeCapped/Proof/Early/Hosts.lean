import RimeCapped.Proof.Early.Readings
/-! # Both boxes on public states

The public state is a state of the box whose vectors z are not read. In both boxes the reply fixes the next public state. The early box keeps
the vector of each attempt in a hidden cell. -/
noncomputable section
namespace RimeCapped.Early
open Classical Finset Function Common Row Box
variable {ρ : Row} (S : Source ρ) (A : Mat)

/-- The cell of the attempt j. -/
def cell (ρ : Row) (j : ℕ) : Option (Fin ρ.Qa) := if h : j < ρ.Qa then some ⟨j, h⟩ else none
theorem cell_ne {j j' : ℕ} (h : j < ρ.Qa) (e : j' ≠ j) : cell ρ j' ≠ cell ρ j := by
  unfold cell; split_ifs <;> simp [e]
theorem cell_ne_none {j : ℕ} (h : j < ρ.Qa) : cell ρ j ≠ none := by simp [cell, h]
def touch : Call ρ → Box.State S → Option (Fin ρ.Qa)
  | .draw .., s => cell ρ s.books.att
  | .refine j _, _ | .release j, _ => cell ρ j
  | _, _ => none
/-- The reply of the early box and the new value of the cell, from its value b. -/
def obs : (c : Call ρ) → Box.State S → Pair → PMF (c.Reply × Pair)
  | .books, s, b => pure (s.books, b)
  | .slot, _, b | .close _, _, b => pure ((), b)
  | .draw ℓ arm, s, b => if s.books.MayDraw ℓ ∧ ∀ x ∈ arm, Peak ρ.P x.1 then
      arm.elim ((fun k => (some (some k), 0)) <$> unif ρ.Index) fun x =>
        shown (ρ.coarse S.e S.N A x.2 (S.centre s.src ℓ s.books.att x.1)) (fun z => index (Common.image A z - x.2)) 4096 0
    else pure (none, b)
  | .refine j I, s, b => match s.entries j with
    | some ⟨ℓ, arm, k, _, none⟩ => (·, b) <$> arm.elim (idealFiner k I) fun x => finer S.e A x.2 (S.centre s.src ℓ j x.1) b I
    | _ => pure (none, b)
  | .release j, s, b => match s.entries j with
    | some ⟨ℓ, some _, _, _, some (some (_, r))⟩ => if s.books.MayAnswer ℓ then pure (some (b.1, b.2 + r), b) else pure (none, b)
    | _ => pure (none, b)
/-- The next public state, from the reply. -/
def next : (c : Call ρ) → Box.State S → c.Reply → Box.State S
  | .books, s, _ => s
  | .slot, s, _ => if s.books.MayOpen then { s with books := s.books.opened 1, src := S.opened s.books s.src } else s
  | .close ℓ, s, _ => if ℓ ∈ s.books.slots then { s with books := s.books.closed {ℓ}, src := S.closed ℓ s.src } else s
  | .draw ℓ arm, s, a => a.elim s fun o =>
    { s with books := s.books.drawn 1, entries := update s.entries s.books.att (o.map fun k => ⟨ℓ, arm, k, 0, none⟩) }
  | .refine j I, s, a => match s.entries j with
    | some u@⟨_, _, _, _, none⟩ => { s with entries := update s.entries j (some { u with refined := some (a.map (I, ·)) }) }
    | _ => s
  | .release j, s, a => match s.entries j, a with
    | some ⟨ℓ, some (c, _), _, _, some (some (I, _))⟩, some z => { s with books := s.books.answered ℓ I c, src := S.answered ℓ I c z s.src }
    | _, _ => s
/-- The reply of the late box. -/
def late : (c : Call ρ) → Box.State S → PMF c.Reply
  | .books, s => pure s.books
  | .slot, _ | .close _, _ => pure ()
  | .draw ℓ arm, s => if s.books.MayDraw ℓ ∧ ∀ x ∈ arm, Peak ρ.P x.1 then (fun k => some (some k)) <$> unif ρ.Index else pure none
  | .refine j I, s => match s.entries j with
    | some ⟨_, _, k, _, none⟩ => idealFiner k I
    | _ => pure none
  | .release j, s => match s.entries j with
    | some ⟨ℓ, some (c, t), k, _, some (some (I, r))⟩ =>
      if s.books.MayAnswer ℓ then some <$> onCoset S.e A (S.centre s.src ℓ j c) I (point k + modq r + t) else pure none
    | _ => pure none
/-- The state of the early box, from the public state and the cells. -/
def fill (u : Box.State S × (Option (Fin ρ.Qa) → Pair)) : Box.State S :=
  { u.1 with entries := fun j => (u.1.entries j).map fun e => { e with z := u.2 (cell ρ j) } }

theorem pmf_map {α β : Type} (f : α → β) (p : PMF α) : f <$> p = p.map f := rfl
theorem pmf_pure {α : Type} (a : α) : (pure a : PMF α) = PMF.pure a := rfl

theorem answer_late : Box.answer false S A = fun x s => (late S A x s).map fun a => (a, next S x s a) := by
  funext x s
  cases x with
  | books | slot | close => simp only [Box.answer, late, next, pmf_pure, PMF.pure_map]
  | draw ℓ arm =>
    simp only [Box.answer, late]
    split_ifs
    · simp [next, pmf_map, PMF.map_comp, comp_def]
    · simp [next, pmf_pure, PMF.pure_map]
  | refine j I =>
    rcases h : s.entries j with _ | ⟨ℓ, arm, k, z, _ | r⟩ <;> simp [Box.answer, late, next, h, pmf_map, pmf_pure, PMF.pure_map]
  | release j =>
    rcases h : s.entries j with _ | ⟨ℓ, _ | ⟨c, t⟩, k, z, _ | _ | ⟨I, r⟩⟩ <;>
      simp only [Box.answer, late, next, h, pmf_pure, PMF.pure_map]
    split_ifs with h1 h2
    · cases h2
    · simp [pmf_map, PMF.map_comp, comp_def]
    · simp [PMF.pure_map]

theorem fill_update {_ : DecidableEq (Option (Fin ρ.Qa))} (s : Box.State S) (v : Option (Fin ρ.Qa) → Pair) {j : ℕ} (hj : j < ρ.Qa) (b : Books ρ) (o : Option (Entry ρ)) (z : Pair) :
    fill S ({ s with books := b, entries := update s.entries j o }, update v (cell ρ j) z) =
      { fill S (s, v) with books := b, entries := update (fill S (s, v)).entries j (o.map fun e => { e with z := z }) } := by
  simp only [fill, Box.State.mk.injEq, true_and, and_true]
  funext j'
  by_cases e : j' = j
  · subst e; simp
  · simp [e, cell_ne hj e]
theorem fill_update' (s : Box.State S) (v : Option (Fin ρ.Qa) → Pair) (j : ℕ) (o : Entry ρ) :
    fill S ({ s with entries := update s.entries j (some o) }, v) =
      { fill S (s, v) with entries := update (fill S (s, v)).entries j (some { o with z := v (cell ρ j) }) } := by
  simp only [fill, Box.State.mk.injEq, true_and, and_true]
  funext j'
  by_cases e : j' = j
  · subst e; simp
  · simp [e]

section
variable (s : Box.State S) (v : Option (Fin ρ.Qa) → Pair)
theorem fill_books : (fill S (s, v)).books = s.books := Eq.trans rfl rfl
theorem fill_src : (fill S (s, v)).src = s.src := Eq.trans rfl rfl
theorem filter_true {α : Type} (o : Option α) : (o.filter fun _ => true) = o := by cases o <;> rfl
theorem early_draw (ℓ : ℕ) (arm : Option (Challenge × Vec 6 Fq)) :
    (hidden (touch S) (obs S A) (next S) (.draw ℓ arm) (s, v)).map (fun r => (r.1, fill S r.2)) =
      Box.answer true S A (.draw ℓ arm) (fill S (s, v)) := by
  rw [hidden, PMF.map_comp]
  simp only [obs, Box.answer, fill_books, fill_src]
  split_ifs with h
  · rcases arm with _ | ⟨c, t⟩
    · simp [next, touch, pmf_map, PMF.map_comp, comp_def, fill_update S s v h.1.1, fill_src]
    · rw [Option.filter_some, if_pos rfl, Option.elim_some, Option.elim_some, shown]
      generalize tries _ 4096 = d
      simp only [next, touch, pmf_map, PMF.map_comp, comp_def, Option.elim_some, fill_update S s v h.1.1]
      exact congrArg (PMF.map · d) (funext fun o => by cases o <;> rfl)
  · simp [next, pmf_pure, PMF.pure_map]
theorem early_refine (j : ℕ) (I : Places ρ.m) :
    (hidden (touch S) (obs S A) (next S) (.refine j I) (s, v)).map (fun r => (r.1, fill S r.2)) =
      Box.answer true S A (.refine j I) (fill S (s, v)) := by
  rw [hidden, PMF.map_comp]
  have he : (fill S (s, v)).entries j = (s.entries j).map fun e => { e with z := v (cell ρ j) } := rfl
  rcases h : s.entries j with _ | ⟨ℓ, arm, k, z, _ | r⟩ <;> rw [h] at he
  · simp [obs, Box.answer, next, h, he, pmf_pure, PMF.pure_map]
  · simp [obs, Box.answer, next, touch, h, he, fill_src, pmf_map, PMF.map_comp, comp_def, fill_update', filter_true]
  · simp [obs, Box.answer, next, h, he, pmf_pure, PMF.pure_map]
theorem early_release (j : ℕ) :
    (hidden (touch S) (obs S A) (next S) (.release j) (s, v)).map (fun r => (r.1, fill S r.2)) =
      Box.answer true S A (.release j) (fill S (s, v)) := by
  rw [hidden, PMF.map_comp]
  have he : (fill S (s, v)).entries j = (s.entries j).map fun e => { e with z := v (cell ρ j) } := rfl
  rcases h : s.entries j with _ | ⟨ℓ, _ | ⟨c, t⟩, k, z, _ | _ | ⟨I, r⟩⟩ <;> rw [h] at he <;>
    simp only [obs, Box.answer, next, h, he, fill_books, pmf_pure, PMF.pure_map, Option.map_some, Option.map_none, comp_def, update_eq_self]
  split_ifs
  · simp [pmf_map, PMF.pure_map, touch, fill]
  · simp [PMF.pure_map]
end
theorem answer_early (x : Call ρ) (u : Box.State S × (Option (Fin ρ.Qa) → Pair)) :
    (hidden (touch S) (obs S A) (next S) x u).map (fun r => (r.1, fill S r.2)) = Box.answer true S A x (fill S u) := by
  obtain ⟨s, v⟩ := u
  cases x with
  | books => simp [hidden, obs, Box.answer, next, pmf_pure, PMF.pure_map, fill_books]
  | slot | close =>
    simp only [hidden, obs, Box.answer, next, pmf_pure, PMF.pure_map, fill_books, fill_src, update_eq_self]
    split_ifs <;> rfl
  | draw ℓ arm => exact early_draw S A s v ℓ arm
  | refine j I => exact early_refine S A s v j I
  | release j => exact early_release S A s v j

/-- The early box is the hidden host, from any first values of the cells. -/
theorem lawWith_early {α : Type} (p : Prog (Call ρ) Call.Reply α) (u : Box.State S × (Option (Fin ρ.Qa) → Pair)) :
    (lawWith (Box.answer true S A) p (fill S u)).map Prod.fst = (lawWith (hidden (touch S) (obs S A) (next S)) p u).map Prod.fst := by
  rw [← lawWith_abs (fill S) (answer_early S A), PMF.map_comp]; rfl
end RimeCapped.Early
