import Refine.Nunatak.Proof.Sound
/-! # The notes after an abort, and after each step -/
noncomputable section
namespace Refine.Nunatak
open Common _root_.Nunatak _root_.Nunatak.Protocol Wire Classical Function

variable {p : Party} {n : Note} {M : Names} {st : MState}

/-- Nonce a of the notes serves an attempt in flight. -/
def Wire.Note.Serves (n : Note) (a : ℕ) : Prop := ∃ u ∈ n.steps, ∃ t ∈ u.attempt, n.attempts[t]!.nonce = a
/-- What holds between an abort and the end of the session. -/
structure Ends (p : Party) (n : Note) (M : Names) (st : MState) : Prop where
  names : M.batches.Nodup ∧ (M.nonces.map (·.1)).Nodup ∧ M.attempts.Nodup ∧ M.batches.length = st.batches.length ∧
    M.nonces.map (·.2) = st.nonces.map (·.roles) ∧ M.attempts.length = st.attempts.length
  apart : (n.batches.map (·.1)).Nodup ∧ (n.nonces.map (·.id)).Nodup ∧ ((List.range n.attempts.length).map n.id).Nodup
  counts : n.attempts.length ≤ 2 ^ 27 ∧ n.nonces.length ≤ 2 ^ 27 ∧ n.batches.length ≤ 2 ^ 20
  nonces : ∀ a, ∀ m ∈ n.nonces[a]?, ∃ r ∈ st.nonces[M.nonce m.id]?, ∃ i, IsRoles m.roles r.roles ∧ r.roles (roleOf i) = p ∧
    (m.spent = false → ¬ n.Serves a → r.spent i = false ∧ r.live i = none)
  attempts : ∀ t, ∀ a ∈ n.attempts[t]?, ∃ m ∈ n.nonces[a.nonce]?, ∃ r ∈ st.attempts[M.attempt (n.id t)]?,
    n.roles t = some m.roles ∧ r.nonce = M.nonce m.id ∧ IsRoles m.roles r.batch.roles ∧
    (a.used = false → ∀ i, r.batch.roles (roleOf i) = p → r.message i = none)

theorem Sound.ends (h : Sound p n M st) : Ends p n M st := by
  refine ⟨h.names, h.apart, h.counts, fun a m hm => ?_, h.attempts⟩
  obtain ⟨k, hk, i, x, y, z⟩ := h.nonces m (List.mem_of_getElem? hm)
  refine ⟨k, hk, i, x, y, fun s o => ⟨(z s).1, ?_⟩⟩
  by_contra e
  obtain ⟨j, e⟩ := Option.ne_none_iff_exists'.1 e
  obtain ⟨w, hw, u, hu, t, ht, rfl, g⟩ := h.live _ k hk i j y e
  obtain ⟨m', r', k', i', P⟩ := h.placed ((h.session w hw).2.2.2.2 u hu t ht).1
  have : r'.nonce = M.nonce m.id := by simpa [(find_iff.1 P.find).1] using g
  exact o ⟨u, by simpa [Note.steps, Option.mem_def.1 hw] using hu, t, ht, h.nonce_inj P.note hm (P.nonce.symm.trans this)⟩
theorem Ends.endSession (h : Ends p n M st) : Ends p n M (st.endSession p) := by
  refine ⟨?_, h.apart, h.counts, fun a m hm => ?_, h.attempts⟩
  · obtain ⟨a, b, c, d, e, g⟩ := h.names
    exact ⟨a, b, c, d, by simpa [State.endSession, NonceRec.endBy, Function.comp_def] using e, g⟩
  · obtain ⟨k, hk, i, x, y, z⟩ := h.nonces a m hm
    refine ⟨k.endBy p, by simp [State.endSession, Option.mem_def.1 hk], i, x, y, fun s o => ?_⟩
    obtain ⟨u, v⟩ := z s o
    simp [NonceRec.endBy, u, v]
theorem foldl_drop (l : List Stage) (n : Note) : let n' := l.foldl Note.dropStage n
    n'.batches = n.batches ∧ n'.attempts = n.attempts ∧ n'.made = n.made ∧ n'.session = n.session ∧
    ∀ a, n'.nonces[a]? = (n.nonces[a]?).map fun m =>
      if ∃ u ∈ l, ∃ t ∈ u.attempt, n.attempts[t]!.nonce = a then m.dropped else m := by
  induction l generalizing n with
  | nil => simp
  | cons u l ih =>
    obtain ⟨a, b, c, d, e⟩ := ih (n.dropStage u)
    have s : (n.dropStage u).batches = n.batches ∧ (n.dropStage u).attempts = n.attempts ∧ (n.dropStage u).made = n.made ∧
        (n.dropStage u).session = n.session := by cases u <;> exact ⟨rfl, rfl, rfl, rfl⟩
    refine ⟨a.trans s.1, b.trans s.2.1, c.trans s.2.2.1, d.trans s.2.2.2, fun x => ?_⟩
    rw [List.foldl_cons, e, s.2.1]
    unfold Note.dropStage
    cases o : u.attempt with
    | none => simp [o]
    | some t =>
      simp only [Option.elim, Note.drop, Note.mark, List.getElem?_modify, List.mem_cons, exists_eq_or_imp, o,
        Option.mem_def, Option.some.injEq, exists_eq_left']
      cases n.nonces[x]? with
      | none => rfl
      | some m =>
        by_cases y : n.attempts[t]!.nonce = x
        · simp only [y, if_true, true_or, Option.map_eq_map, Option.map_some, NonceNote.dropped]; split <;> rfl
        · simp only [y, if_false, false_or, Option.map_eq_map, Option.map_some]
theorem finish_nonces (n : Note) (a : ℕ) :
    n.finish.nonces[a]? = (n.nonces[a]?).map fun m => if n.Serves a then m.dropped else m := by
  refine ((foldl_drop n.steps n).2.2.2.2 a).trans ?_
  congr 1; funext m; exact if_congr Iff.rfl rfl rfl
@[simp] theorem finish_batches (n : Note) : n.finish.batches = n.batches := (foldl_drop n.steps n).1
@[simp] theorem finish_attempts (n : Note) : n.finish.attempts = n.attempts := (foldl_drop n.steps n).2.1
@[simp] theorem finish_made (n : Note) : n.finish.made = n.made := (foldl_drop n.steps n).2.2.1
@[simp] theorem finish_working (n : Note) : n.finish.working = n.working := by
  show (n.steps.foldl Note.dropStage n).working = _
  generalize n.steps = l
  induction l generalizing n with
  | nil => rfl
  | cons u l ih => rw [List.foldl_cons, ih]; cases u <;> rfl
@[simp] theorem finish_session (n : Note) : n.finish.session = none := rfl
@[simp] theorem finish_id (n : Note) (t : ℕ) : n.finish.id t = n.id t := by simp [Note.id]
@[simp] theorem finish_roles (n : Note) (t : ℕ) : n.finish.roles t = n.roles t := by simp [Note.roles]
theorem finish_ids (n : Note) : n.finish.nonces.map (·.id) = n.nonces.map (·.id) := by
  refine List.ext_getElem? fun a => ?_
  simp only [List.getElem?_map, finish_nonces, Option.map_map]
  congr 1; funext m; simp only [Function.comp]; split <;> rfl
/-- The end of the session restores the relation. -/
theorem Ends.finish (h : Ends p n M st) : Sound p n.finish M (st.endSession p) := by
  have h' := h.endSession
  have len := congrArg List.length (finish_ids n)
  simp only [List.length_map] at len
  refine ⟨h'.names, ⟨by simpa using h.apart.1, finish_ids n ▸ h.apart.2.1, ?_⟩, by simpa [len] using h.counts, ?_, ?_, ?_, ?_⟩
  · rw [finish_attempts, show n.finish.id = n.id from funext (finish_id n)]; exact h.apart.2.2
  · intro m hm
    obtain ⟨a, ha⟩ := List.getElem?_of_mem hm
    rw [finish_nonces] at ha
    obtain ⟨m₀, h₀, rfl⟩ := Option.map_eq_some_iff.1 ha
    obtain ⟨k, hk, i, x, y, z⟩ := h'.nonces a m₀ h₀
    split
    · exact ⟨k, hk, i, x, y, fun s => by cases s⟩
    · rename_i o; exact ⟨k, hk, i, x, y, fun s => ⟨(z s o).1, fun _ => (z s o).2⟩⟩
  · intro t a ha
    obtain ⟨m, hm, r, hr, x, y, z, w⟩ := h.attempts t a (by simpa using ha)
    refine ⟨_, by rw [Option.mem_def, finish_nonces, hm]; rfl, r, by rw [finish_id]; exact hr, ?_, ?_, ?_, w⟩ <;>
      simp only [finish_roles] <;> split <;> assumption
  · intro z hz; cases hz
  · intro b k hk i j x y
    simp only [State.endSession, List.getElem?_map, Option.mem_def, Option.map_eq_some_iff] at hk
    obtain ⟨k₀, -, rfl⟩ := hk
    simp only [NonceRec.endBy] at x y
    rw [if_pos x] at y; cases y
/-- Dropping a nonce, marking attempts used and changing the steps keep Ends, if each nonce that stops serving is dropped. -/
theorem Ends.weaken (h : Ends p n M st) {n' : Note} (batches : n'.batches = n.batches)
    (attempts : List.Forall₂ (fun a' a => a'.batch = a.batch ∧ a'.number = a.number ∧ a'.nonce = a.nonce ∧
      (a'.used = false → a.used = false)) n'.attempts n.attempts)
    (nonces : List.Forall₂ (fun m' m => m'.id = m.id ∧ m'.roles = m.roles ∧ (m'.spent = false → m.spent = false))
      n'.nonces n.nonces)
    (serves : ∀ a, ∀ m ∈ n'.nonces[a]?, m.spent = false → n.Serves a → n'.Serves a) : Ends p n' M st := by
  have la := attempts.length_eq
  have ln := nonces.length_eq
  have ga {t : ℕ} {a'} (e : n'.attempts[t]? = some a') : ∃ a, n.attempts[t]? = some a ∧ a'.batch = a.batch ∧
      a'.number = a.number ∧ a'.nonce = a.nonce ∧ (a'.used = false → a.used = false) := by
    obtain ⟨l, rfl⟩ := List.getElem?_eq_some_iff.1 e
    exact ⟨n.attempts[t]'(la ▸ l), by simp, List.forall₂_iff_get.1 attempts |>.2 t l (la ▸ l)⟩
  have gn {b : ℕ} {m} (e : n.nonces[b]? = some m) : ∃ m', n'.nonces[b]? = some m' ∧ m'.id = m.id ∧ m'.roles = m.roles ∧
      (m'.spent = false → m.spent = false) := by
    obtain ⟨l, rfl⟩ := List.getElem?_eq_some_iff.1 e
    exact ⟨n'.nonces[b]'(ln ▸ l), by simp, List.forall₂_iff_get.1 nonces |>.2 b (ln ▸ l) l⟩
  have gb (t : ℕ) : n'.attempts[t]!.batch = n.attempts[t]!.batch ∧ n'.attempts[t]!.number = n.attempts[t]!.number := by
    by_cases l : t < n'.attempts.length
    · obtain ⟨a, e, x, y, -⟩ := ga (List.getElem?_eq_getElem l)
      simp [List.getElem!_eq_getElem?_getD, e, l, x, y]
    · simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt l),
        List.getElem?_eq_none (la ▸ Nat.le_of_not_lt l : n.attempts.length ≤ t)]
  have id' : n'.id = n.id := funext fun t => by simp only [Note.id, (gb t).1, (gb t).2, batches]
  have roles' (t : ℕ) : n'.roles t = n.roles t := by simp only [Note.roles, (gb t).1, batches]
  have ids : n'.nonces.map (·.id) = n.nonces.map (·.id) := by
    refine List.ext_getElem (by simp [ln]) fun b x y => ?_
    simpa using (List.forall₂_iff_get.1 nonces |>.2 b (by simpa using x) (by simpa using y)).1
  refine ⟨h.names, ⟨batches ▸ h.apart.1, ids ▸ h.apart.2.1, by rw [la, id']; exact h.apart.2.2⟩,
    ⟨la ▸ h.counts.1, ln ▸ h.counts.2.1, batches ▸ h.counts.2.2⟩,
    fun b m' hm' => ?_, fun t a' ha' => ?_⟩
  · have l : b < n.nonces.length := ln ▸ (List.getElem?_eq_some_iff.1 hm').1
    obtain ⟨m₁, e, x, y, z⟩ := gn (List.getElem?_eq_getElem l)
    obtain rfl : m₁ = m' := by simpa [e] using hm'
    obtain ⟨k, hk, i, u, v, w⟩ := h.nonces b _ (List.getElem?_eq_getElem l)
    exact ⟨k, x ▸ hk, i, y ▸ u, v, fun s o => w (z s) fun o' => o (serves b _ e s o')⟩
  · obtain ⟨a, e, -, -, y, z⟩ := ga ha'
    obtain ⟨m, hm, r, hr, u, v, w, o⟩ := h.attempts t a e
    obtain ⟨m', e', x₁, x₂, -⟩ := gn hm
    exact ⟨m', y ▸ e', r, id' ▸ hr, by rw [roles', x₂, u], x₁ ▸ v, x₂ ▸ w, fun s => o (z s)⟩
/-- The model may also mark a used attempt and spend its nonce, once the notes have dropped that nonce. -/
theorem Ends.put (h : Ends p n M st) {t m r k r'} {k' : Protocol.NonceRec} (more : Log)
    (f : st.find (M.attempt (n.id t)) = some (r, k)) (hm : n.nonces[n.attempts[t]!.nonce]? = some m) (en : r.nonce = M.nonce m.id)
    (ht : t < n.attempts.length) (used : n.attempts[t]!.used = true) (spent : m.spent = true) (eb : r'.batch = r.batch)
    (en' : r'.nonce = r.nonce) (ek : k'.roles = k.roles) : Ends p n M (st.put (M.attempt (n.id t)) r' k' more) := by
  obtain ⟨fa, fn⟩ := find_iff.1 f
  have la := (List.getElem?_eq_some_iff.1 fa).1
  have ln := (List.getElem?_eq_some_iff.1 fn).1
  refine ⟨?_, h.apart, h.counts, fun b m₁ hb => ?_, fun u a ha => ?_⟩
  · obtain ⟨a, b, c, d, e, g⟩ := h.names
    refine ⟨a, b, c, d, ?_, by simpa [State.put] using g⟩
    rw [e]
    refine List.ext_getElem? fun x => ?_
    simp only [State.put, List.getElem?_map, List.getElem?_set, en']
    split
    · rename_i e; subst e; simp [ln, ek, (List.getElem?_eq_some_iff.1 fn).2]
    · rfl
  · obtain ⟨k₁, hk₁, i, x, y, z⟩ := h.nonces b m₁ hb
    by_cases e : r.nonce = M.nonce m₁.id
    · obtain rfl : k₁ = k := by rw [← e, Option.mem_def, fn] at hk₁; exact (Option.some.inj hk₁).symm
      have l : M.nonce m.id < (M.nonces.map (·.1)).length := by
        have := congrArg List.length h.names.2.2.2.2.1
        simp only [List.length_map] at *; omega
      have e' := idxOf_inj l (en.symm.trans e)
      obtain ⟨l₁, e₁⟩ := List.getElem?_eq_some_iff.1 hm
      obtain ⟨l₂, e₂⟩ := List.getElem?_eq_some_iff.1 hb
      have := (List.Nodup.getElem_inj_iff h.apart.2.1 (i := n.attempts[t]!.nonce) (j := b) (hi := by rw [List.length_map]; exact l₁)
        (hj := by rw [List.length_map]; exact l₂)).1 (by simp only [List.getElem_map, e₁, e₂, e'])
      obtain rfl : m = m₁ := by rw [this, Option.mem_def.1 hb] at hm; exact (Option.some.inj hm).symm
      exact ⟨k', by simp [State.put, en', ← e, ln], i, ek ▸ x, ek ▸ y, fun s => by rw [spent] at s; cases s⟩
    · exact ⟨k₁, by simpa [State.put, List.getElem?_set, en', e] using hk₁, i, x, y, z⟩
  · obtain ⟨m₁, hm₁, r₁, hr₁, x, y, z, w⟩ := h.attempts u a ha
    by_cases e : M.attempt (n.id t) = M.attempt (n.id u)
    · obtain rfl : r₁ = r := by rw [← e, Option.mem_def, fa] at hr₁; exact (Option.some.inj hr₁).symm
      have l : M.attempt (n.id t) < M.attempts.length := h.names.2.2.2.2.2 ▸ la
      obtain rfl : t = u := (List.nodup_map_iff_inj_on List.nodup_range).1 h.apart.2.2 t (by simpa) u
        (by simpa using (List.getElem?_eq_some_iff.1 ha).1) (idxOf_inj l e)
      refine ⟨m₁, hm₁, r', by simp [State.put, la], x, en' ▸ y, eb ▸ z, fun s => ?_⟩
      simp [List.getElem!_eq_getElem?_getD, Option.mem_def.1 ha, s] at used
    · exact ⟨m₁, hm₁, r₁, by simpa [State.put, List.getElem?_set, e] using hr₁, x, y, z, w⟩

end Refine.Nunatak
