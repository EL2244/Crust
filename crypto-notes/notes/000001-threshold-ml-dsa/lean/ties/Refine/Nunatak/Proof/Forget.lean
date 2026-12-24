import Refine.Nunatak.Proof.Moves
/-! # Forgetting keeps the notes sound -/
noncomputable section
namespace Refine.Nunatak
open Common _root_.Nunatak _root_.Nunatak.Protocol Wire Classical Function

/-- An entry that a filter keeps stands after the kept entries before it. -/
theorem filter_place {α : Type} {l : List α} {P : α → Bool} {i : ℕ} {x : α} (h : l[i]? = some x) (hx : P x = true) :
    (l.filter P)[(l.take i).countP P]? = some x := by
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 h
  conv_lhs => arg 1; rw [← List.take_append_drop i l, List.drop_eq_getElem_cons lt]
  rw [List.filter_append, List.filter_cons_of_pos hx, List.countP_eq_length_filter, List.getElem?_append_right le_rfl]
  simp
theorem zipIdx_place {α : Type} {l : List α} {P : ℕ → Bool} {b : ℕ} (lt : b < l.length) (hb : P b = true) :
    ((l.zipIdx.filter (P ·.2)).map (·.1))[(List.range b).countP P]? = l[b]? := by
  have e : (List.range b).countP P = (l.zipIdx.take b).countP (P ·.2) := by
    have : (l.zipIdx.take b).map (·.2) = List.range b := by
      rw [List.map_take, List.zipIdx_map_snd, ← List.range_eq_range', List.take_range, min_eq_left lt.le]
    rw [← this, List.countP_map]; rfl
  rw [List.getElem?_map, e, filter_place (x := (l[b], b)) (by simp [lt]) hb]; simp [lt]

namespace Wire
/-- A start can still use the attempt. -/
def Note.live (n : Note) (a : AttemptNote) : Bool := !a.used && (n.nonces[a.nonce]?).elim false (!·.spent)
/-- Batch b holds such an attempt. -/
def Note.holds (n : Note) (b : ℕ) : Bool := (n.attempts.filter n.live).any (·.batch = b)
/-- The attempt with the new places of its batch and its nonce. -/
def Note.moved (n : Note) (a : AttemptNote) : AttemptNote :=
  { a with batch := (List.range a.batch).countP n.holds, nonce := (n.nonces.take a.nonce).countP (!·.spent) }
variable {n : Note}
theorem forget_waits (h : n.session.isSome ∨ n.working.any (·.waits)) : n.forget = n := if_pos h
theorem forget_eq (a : n.session = none) (b : n.working.any (·.waits) = false) : n.forget = { n with
    batches := (n.batches.zipIdx.filter (n.holds ·.2)).map (·.1), nonces := n.nonces.filter (!·.spent),
    attempts := (n.attempts.filter n.live).map n.moved } := if_neg (by simp only [a, b]; simp)
theorem forget_cases (n : Note) : n.forget = n ∨ n.session = none ∧ n.working.any (·.waits) = false := by
  by_cases h : n.session.isSome ∨ n.working.any (·.waits)
  · exact .inl (forget_waits h)
  · exact .inr ⟨by simpa using (not_or.1 h).1, Bool.eq_false_iff.2 (not_or.1 h).2⟩
@[simp] theorem forget_session (n : Note) : n.forget.session = n.session := by unfold Note.forget; split <;> rfl
@[simp] theorem forget_made (n : Note) : n.forget.made = n.made := by unfold Note.forget; split <;> rfl
@[simp] theorem forget_working (n : Note) : n.forget.working = n.working := by unfold Note.forget; split <;> rfl
@[simp] theorem forget_steps (n : Note) : n.forget.steps = n.steps := by simp [Note.steps]
theorem forget_batches (n : Note) : n.forget.batches.Sublist n.batches := by
  rcases forget_cases n with e | ⟨a, b⟩
  · rw [e]
  · rw [forget_eq a b]
    simpa only [List.zipIdx_map_fst] using (List.filter_sublist (l := n.batches.zipIdx) (p := (n.holds ·.2))).map (·.1)
theorem forget_nonces (n : Note) : n.forget.nonces.Sublist n.nonces := by
  rcases forget_cases n with e | ⟨a, b⟩
  · rw [e]
  · rw [forget_eq a b]; exact List.filter_sublist
/-- An unspent nonce stays. -/
theorem forget_unspent {m : NonceNote} (hm : m ∈ n.nonces) (s : m.spent = false) : m ∈ n.forget.nonces := by
  rcases forget_cases n with e | ⟨a, b⟩
  · rwa [e]
  · rw [forget_eq a b]; exact List.mem_filter.2 ⟨hm, by simp [s]⟩
theorem forget_length (n : Note) : n.forget.attempts.length ≤ n.attempts.length := by
  rcases forget_cases n with e | ⟨a, b⟩
  · rw [e]
  · rw [forget_eq a b]; simpa using List.length_filter_le _ _
theorem forget_unused (n : Note) : n.forget.attempts.countP (!·.used) ≤ n.attempts.countP (!·.used) := by
  rcases forget_cases n with e | ⟨a, b⟩
  · rw [e]
  · rw [forget_eq a b, List.countP_map]; exact List.filter_sublist.countP_le
/-- The places of a live attempt's batch and nonce after forgetting. -/
theorem moved_places (a : n.session = none) (b : n.working.any (·.waits) = false) {x : AttemptNote} (hx : x ∈ n.attempts)
    (l : n.live x = true) (r : x.batch < n.batches.length) :
    n.forget.batches[(n.moved x).batch]? = n.batches[x.batch]? ∧ n.forget.nonces[(n.moved x).nonce]? = n.nonces[x.nonce]? := by
  rw [forget_eq a b]
  refine ⟨zipIdx_place r (List.any_eq_true.2 ⟨x, List.mem_filter.2 ⟨hx, l⟩, by simp⟩), ?_⟩
  cases o : n.nonces[x.nonce]? with
  | none => simp [Note.live, o] at l
  | some m => exact filter_place o (by simp only [Note.live, o, Option.elim, Bool.and_eq_true] at l; exact l.2)
/-- Attempt t' after forgetting is attempt t before, with its name, batch, nonce and mark. -/
structure Came (n : Note) (t' t : ℕ) : Prop where
  lt : t' < n.forget.attempts.length ∧ t < n.attempts.length
  number : n.forget.attempts[t']!.number = n.attempts[t]!.number
  used : n.forget.attempts[t']!.used = n.attempts[t]!.used
  batch : n.forget.batches[n.forget.attempts[t']!.batch]? = n.batches[n.attempts[t]!.batch]?
  nonce : n.forget.nonces[n.forget.attempts[t']!.nonce]? = n.nonces[n.attempts[t]!.nonce]?
variable {t t' : ℕ}
theorem Came.id (h : Came n t' t) : n.forget.id t' = n.id t := by simp only [Note.id, h.batch, h.number]
theorem Came.roles (h : Came n t' t) : n.forget.roles t' = n.roles t := by simp only [Note.roles, h.batch]
theorem Came.spent (h : Came n t' t) : n.forget.spent t' = n.spent t := by simp only [Note.spent, h.nonce]
theorem Came.busy (h : Came n t' t) : n.forget.busy t' = n.busy t := by simp only [Note.busy, h.nonce]
theorem came_of (a : n.session = none) (b : n.working.any (·.waits) = false) (r : ∀ x ∈ n.attempts, x.batch < n.batches.length) {x}
    (h : n.attempts[t]? = some x) (h' : (n.attempts.filter n.live)[t']? = some x) : Came n t' t := by
  have e : n.forget.attempts[t']? = some (n.moved x) := by rw [forget_eq a b, List.getElem?_map, h']; rfl
  have m := List.mem_filter.1 (List.mem_of_getElem? h')
  have p := moved_places a b m.1 m.2 (r x m.1)
  have e₁ : n.forget.attempts[t']! = n.moved x := by simp [List.getElem!_eq_getElem?_getD, e]
  have e₂ : n.attempts[t]! = x := by simp [List.getElem!_eq_getElem?_getD, h]
  exact ⟨⟨(List.getElem?_eq_some_iff.1 e).1, (List.getElem?_eq_some_iff.1 h).1⟩, by rw [e₁, e₂]; rfl, by rw [e₁, e₂]; rfl,
    by rw [e₁, e₂, p.1], by rw [e₁, e₂, p.2]⟩
theorem came_same (e : n.forget = n) (h : t < n.attempts.length) : Came n t t :=
  ⟨⟨e.symm ▸ h, h⟩, by rw [e], by rw [e], by rw [e], by rw [e]⟩
/-- Each attempt after forgetting is one before. -/
theorem forget_from (r : ∀ x ∈ n.attempts, x.batch < n.batches.length) (h : t' < n.forget.attempts.length) :
    ∃ t, Came n t' t := by
  rcases forget_cases n with e | ⟨a, b⟩
  · exact ⟨t', came_same e (e ▸ h)⟩
  · have l : t' < (n.attempts.filter n.live).length := by simpa [forget_eq a b] using h
    obtain ⟨t, ht⟩ := List.getElem?_of_mem (List.mem_filter.1 (List.getElem_mem l)).1
    exact ⟨t, came_of a b r ht (List.getElem?_eq_getElem l)⟩
/-- An unused attempt on an unspent nonce stays. -/
theorem forget_stays (r : ∀ x ∈ n.attempts, x.batch < n.batches.length) (h : t < n.attempts.length)
    (u : n.attempts[t]!.used = false) (s : n.spent t = false) : ∃ t', Came n t' t := by
  rcases forget_cases n with e | ⟨a, b⟩
  · exact ⟨t, came_same e h⟩
  · have e : n.attempts[t]! = n.attempts[t] := by simp [h]
    refine ⟨_, came_of a b r (List.getElem?_eq_getElem h) (filter_place (List.getElem?_eq_getElem h) ?_)⟩
    rw [Note.spent, e] at s
    rw [e] at u
    cases o : n.nonces[n.attempts[t].nonce]? <;> simp_all [Note.live]
theorem ids_eq (n : Note) : (List.range n.attempts.length).map n.id =
    n.attempts.map fun a => ((n.batches[a.batch]?).elim [] (·.1), a.number) :=
  List.ext_getElem (by simp) fun i a _ => by
    have : i < n.attempts.length := by simpa using a
    simp [Note.id, this]
theorem forget_ids (r : ∀ x ∈ n.attempts, x.batch < n.batches.length) :
    ((List.range n.forget.attempts.length).map n.forget.id).Sublist ((List.range n.attempts.length).map n.id) := by
  rcases forget_cases n with e | ⟨a, b⟩
  · rw [e]
  · rw [ids_eq, ids_eq, show n.forget.attempts = (n.attempts.filter n.live).map n.moved by rw [forget_eq a b], List.map_map,
      List.map_congr_left (g := fun a => ((n.batches[a.batch]?).elim [] (·.1), a.number)) fun x hx => ?_]
    · exact List.filter_sublist.map _
    · have m := List.mem_filter.1 hx
      simp only [Function.comp, (moved_places a b m.1 m.2 (r x m.1)).1]; rfl
end Wire

variable {p : Party} {n : Note} {M : Names} {st : MState}
theorem Sound.batched (h : Sound p n M st) : ∀ x ∈ n.attempts, x.batch < n.batches.length := fun x hx => by
  obtain ⟨t, ht⟩ := List.getElem?_of_mem hx
  obtain ⟨m, -, r, -, e, -⟩ := h.attempts t x ht
  obtain ⟨b, hb, -⟩ := Option.map_eq_some_iff.1 e
  rw [show n.attempts[t]! = x by simp [List.getElem!_eq_getElem?_getD, ht]] at hb
  exact (List.getElem?_eq_some_iff.1 hb).1
/-- **Forgetting keeps the notes sound.** -/
theorem Sound.forget (h : Sound p n M st) : Sound p n.forget M st := by
  rcases forget_cases n with e | ⟨a, b⟩
  · rwa [e]
  refine ⟨h.names, ⟨h.apart.1.sublist ((forget_batches n).map _), h.apart.2.1.sublist ((forget_nonces n).map _),
    h.apart.2.2.sublist (forget_ids h.batched)⟩, ⟨(forget_length n).trans h.counts.1,
    (forget_nonces n).length_le.trans h.counts.2.1, (forget_batches n).length_le.trans h.counts.2.2⟩,
    fun m hm => h.nonces m ((forget_nonces n).subset hm), fun t' x hx => ?_, fun z hz => ?_, fun k r hr i j u v => ?_⟩
  · obtain ⟨t, c⟩ := forget_from h.batched (List.getElem?_eq_some_iff.1 hx).1
    have e₁ : n.forget.attempts[t']! = x := by simp [List.getElem!_eq_getElem?_getD, Option.mem_def.1 hx]
    have e₂ : n.attempts[t]! = n.attempts[t]'c.lt.2 := by simp [c.lt.2]
    obtain ⟨m, hm, r, hr, w⟩ := h.attempts t _ (List.getElem?_eq_getElem c.lt.2)
    refine ⟨m, ?_, r, c.id ▸ hr, ?_⟩
    · rw [← e₁, Option.mem_def, c.nonce, e₂]; exact hm
    · rw [c.roles, ← e₁, c.used, e₂]; exact w
  · rw [forget_session, a] at hz; cases hz
  · obtain ⟨z, hz, -⟩ := h.live k r hr i j u v
    rw [a] at hz; cases hz
/-- The batch in work is no part of Sound. -/
theorem Sound.working (h : Sound p n M st) (w) : Sound p { n with working := w } M st :=
  ⟨h.names, h.apart, h.counts, h.nonces, h.attempts, h.session, h.live⟩

end Refine.Nunatak
