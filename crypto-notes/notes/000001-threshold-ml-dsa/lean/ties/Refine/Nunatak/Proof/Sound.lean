import Refine.Nunatak.Proof.Notes
/-! # The notes keep to the model's marks -/
noncomputable section
namespace Refine.Nunatak
open Common _root_.Nunatak _root_.Nunatak.Protocol Wire Classical Function

theorem IsRoles.unique {r : nunatak.Roles} {ρ ρ' : Roles} (h : IsRoles r ρ) (h' : IsRoles r ρ') : ρ = ρ' := by
  refine Equiv.ext fun k => Fin.ext ?_
  obtain ⟨a, b, c⟩ := h; obtain ⟨a', b', c'⟩ := h'
  fin_cases k
  exacts [a.symm.trans a', b.symm.trans b', c.symm.trans c']
theorem signer_unique {ρ : Roles} {p : Party} {i i' : Signer} (h : ρ (roleOf i) = p) (h' : ρ (roleOf i') = p) : i = i' :=
  Fin.succ_injective _ (ρ.injective (h.trans h'.symm))
theorem idxOf_inj {α : Type} [BEq α] [LawfulBEq α] {l : List α} {a b : α} (h : l.idxOf a < l.length)
    (e : l.idxOf a = l.idxOf b) : a = b := by
  exact (List.idxOf_inj (List.idxOf_lt_length_iff.1 h)).1 e

section Find
variable {st : MState} {j j' : ℕ} {r r' : Protocol.AttemptRec etaMac} {n n' : Protocol.NonceRec} {more : Log} {p : Party}
theorem find_iff : st.find j = some (r, n) ↔ st.attempts[j]? = some r ∧ st.nonces[r.nonce]? = some n := by
  unfold State.find
  cases st.attempts[j]? with
  | none => simp
  | some a =>
    simp only [Option.bind_some, Option.map_eq_some_iff, Prod.mk.injEq, Option.some.injEq]
    exact ⟨fun ⟨b, e, x, y⟩ => ⟨x, x ▸ y ▸ e⟩, fun ⟨x, e⟩ => ⟨n, x ▸ e, x, rfl⟩⟩
theorem find_put (f : st.find j = some (r, n)) (e : r'.nonce = r.nonce) : (st.put j r' n' more).find j = some (r', n') := by
  obtain ⟨a, b⟩ := find_iff.1 f
  have := (List.getElem?_eq_some_iff.1 a).1
  have := (List.getElem?_eq_some_iff.1 b).1
  refine find_iff.2 ⟨?_, ?_⟩ <;> simp [State.put, *]
theorem find_put_ne {r₁ n₁} (f : st.find j' = some (r₁, n₁)) (hj : j' ≠ j) (hn : r₁.nonce ≠ r'.nonce) :
    (st.put j r' n' more).find j' = some (r₁, n₁) := by
  obtain ⟨a, b⟩ := find_iff.1 f
  refine find_iff.2 ⟨?_, ?_⟩ <;> simp [State.put, List.getElem?_set, Ne.symm hj, Ne.symm hn, a, b]
theorem find_endSession (f : st.find j = some (r, n)) : (st.endSession p).find j = some (r, n.endBy p) := by
  obtain ⟨a, b⟩ := find_iff.1 f
  refine find_iff.2 ⟨a, ?_⟩
  simp [State.endSession, b]
theorem abort_eq {c : Corruption} {ρ : Roles} {i : Signer} (h : ¬ c.At ρ (roleOf i)) (e : ρ (roleOf i) = p) :
    st.abort c ρ i = st.endSession p := by rw [State.abort, if_neg h, e]
end Find

variable {p : Party} {n : Note} {M : Names} {st : MState}

/-- What the notes and the model hold for attempt t of the party, which signs it as signer i. -/
structure Placed (p : Party) (n : Note) (M : Names) (st : MState) (t : ℕ) (m : NonceNote) (r : Protocol.AttemptRec etaMac)
    (k : Protocol.NonceRec) (i : Signer) : Prop where
  note : n.nonces[n.attempts[t]!.nonce]? = some m
  find : st.find (M.attempt (n.id t)) = some (r, k)
  nonce : r.nonce = M.nonce m.id
  roles : n.roles t = some m.roles ∧ IsRoles m.roles k.roles ∧ r.batch.roles = k.roles ∧ k.roles (roleOf i) = p
  spent : m.spent = false → k.spent i = false ∧ (m.busy = false → k.live i = none)
  used : n.attempts[t]!.used = false → r.message i = none
theorem Sound.placed (h : Sound p n M st) {t : ℕ} (ht : t < n.attempts.length) : ∃ m r k i, Placed p n M st t m r k i := by
  have e : n.attempts[t]! = n.attempts[t] := by simp [ht]
  obtain ⟨m, hm, r, hr, a, b, c, d⟩ := h.attempts t n.attempts[t] (by simp [ht])
  obtain ⟨k, hk, i, x, y, z⟩ := h.nonces m (List.mem_of_getElem? hm)
  have w := c.unique x
  exact ⟨m, r, k, i, e ▸ hm, find_iff.2 ⟨hr, b ▸ hk⟩, b, ⟨a, x, w, y⟩, z, fun u => d (e ▸ u) i (w ▸ y)⟩
theorem Sound.attempt_inj (h : Sound p n M st) {t u : ℕ} (ht : t < n.attempts.length) (hu : u < n.attempts.length)
    (e : M.attempt (n.id t) = M.attempt (n.id u)) : t = u := by
  obtain ⟨m, hm, r, hr, -⟩ := h.attempts t n.attempts[t] (by simp [ht])
  have l : M.attempt (n.id t) < M.attempts.length := h.names.2.2.2.2.2 ▸ (List.getElem?_eq_some_iff.1 hr).1
  have := idxOf_inj l e
  have d := (List.nodup_map_iff_inj_on List.nodup_range).1 h.apart.2.2
  exact d t (by simpa) u (by simpa) this
theorem Sound.nonce_inj (h : Sound p n M st) {a b : ℕ} {m m' : NonceNote} (ha : n.nonces[a]? = some m)
    (hb : n.nonces[b]? = some m') (e : M.nonce m.id = M.nonce m'.id) : a = b := by
  obtain ⟨k, hk, -⟩ := h.nonces m (List.mem_of_getElem? ha)
  have l : M.nonce m.id < (M.nonces.map (·.1)).length := by
    have := congrArg List.length h.names.2.2.2.2.1
    have := (List.getElem?_eq_some_iff.1 hk).1
    simp only [List.length_map] at *; omega
  have e' := idxOf_inj l e
  obtain ⟨la, ea⟩ := List.getElem?_eq_some_iff.1 ha
  obtain ⟨lb, eb⟩ := List.getElem?_eq_some_iff.1 hb
  have := (List.Nodup.getElem_inj_iff h.apart.2.1 (i := a) (j := b) (hi := by simpa) (hj := by simpa)).1 (by simp [ea, eb, e'])
  exact this
theorem Flies.live {u msg j r k} (h : Flies p u msg j r k) : ∃ i, k.roles (roleOf i) = p ∧ k.live i = some j := by
  cases u with
  | started => exact ⟨0, h.1, h.2.2.1⟩
  | opened => exact ⟨0, h.1, h.2.2.2.2.1⟩
  | answered => exact ⟨1, h.1, h.2.2.2.1⟩
  | done => exact h.elim
/-- An attempt in flight is the live one on its nonce. -/
theorem Sound.flight (h : Sound p n M st) {z u t m r k i} (hz : n.session = some z) (hu : u ∈ z.steps)
    (ht : u.attempt = some t) (P : Placed p n M st t m r k i) : Flies p u z.msg (M.attempt (n.id t)) r k ∧
      k.live i = some (M.attempt (n.id t)) := by
  obtain ⟨-, -, -, ⟨r', k'⟩, f, F⟩ := (h.session z hz).2.2.2.2 u hu t ht
  obtain ⟨rfl, rfl⟩ : r' = r ∧ k' = k := by simpa [P.find, eq_comm] using f
  obtain ⟨i', a, b⟩ := F.live
  exact ⟨F, signer_unique a P.roles.2.2.2 ▸ b⟩
/-- Two placed attempts on one nonce of the notes share the nonce of the model. -/
theorem Placed.same {t u m m' r r' k k' i i'} (P : Placed p n M st t m r k i) (P' : Placed p n M st u m' r' k' i')
    (e : n.attempts[t]!.nonce = n.attempts[u]!.nonce) : m = m' ∧ k = k' ∧ i = i' := by
  have a : m = m' := by have := P.note; rw [e, P'.note] at this; exact (Option.some.inj this).symm
  have b : k = k' := by
    have x := (find_iff.1 P.find).2; have y := (find_iff.1 P'.find).2
    rw [P.nonce, a, ← P'.nonce, y] at x; exact (Option.some.inj x).symm
  exact ⟨a, b, signer_unique P.roles.2.2.2 (b ▸ P'.roles.2.2.2)⟩
/-- Attempts in flight have distinct nonces. -/
theorem Sound.flight_inj (h : Sound p n M st) {z u u' t t'} (hz : n.session = some z) (hu : u ∈ z.steps) (hu' : u' ∈ z.steps)
    (ht : u.attempt = some t) (ht' : u'.attempt = some t') (e : n.attempts[t]!.nonce = n.attempts[t']!.nonce) : t = t' := by
  have l := ((h.session z hz).2.2.2.2 u hu t ht).1
  have l' := ((h.session z hz).2.2.2.2 u' hu' t' ht').1
  obtain ⟨m, r, k, i, P⟩ := h.placed l
  obtain ⟨m', r', k', i', P'⟩ := h.placed l'
  obtain ⟨rfl, rfl, rfl⟩ := P.same P' e
  have := (h.flight hz hu ht P).2.symm.trans (h.flight hz hu' ht' P').2
  exact h.attempt_inj l l' (Option.some.inj this)
/-- No attempt is in flight on a nonce that serves none in the model. -/
theorem Sound.idle (h : Sound p n M st) {z t m r k i u t'} (hz : n.session = some z) (P : Placed p n M st t m r k i)
    (o : k.live i = none) (hu : u ∈ z.steps) (ht' : u.attempt = some t') : n.attempts[t']!.nonce ≠ n.attempts[t]!.nonce := by
  intro e
  obtain ⟨m', r', k', i', P'⟩ := h.placed ((h.session z hz).2.2.2.2 u hu t' ht').1
  obtain ⟨rfl, rfl, rfl⟩ := P'.same P e
  have := (h.flight hz hu ht' P').2
  rw [o] at this; cases this

/-- **One step on attempt t.** The notes change the attempt's mark, its nonce's marks and the session's steps, and the model
changes the attempt and its nonce. -/
theorem Sound.put (h : Sound p n M st) {t m r k i} (ht : t < n.attempts.length) (P : Placed p n M st t m r k i)
    {r' : Protocol.AttemptRec etaMac} {k' : Protocol.NonceRec} (more : Log) (eb : r'.batch = r.batch) (en : r'.nonce = r.nonce)
    (ek : k'.roles = k.roles) {n' : Note} {f : NonceNote → NonceNote} {z z' : Session}
    (batches : n'.batches = n.batches) (attempts : n'.attempts = n.attempts.modify t ({ · with used := true }))
    (nonces : n'.nonces = n.nonces.modify n.attempts[t]!.nonce f) (hf : (f m).id = m.id ∧ (f m).roles = m.roles)
    (marks : (f m).spent = false → k'.spent i = false ∧ ((f m).busy = false → k'.live i = none))
    (hz : n.session = some z) (hz' : n'.session = some z')
    (same : z'.msg = z.msg ∧ z'.roles = z.roles ∧ z'.width = z.width) (roles : m.roles = z.roles)
    (once : (z'.steps.filterMap (·.attempt)).Nodup ∧ z'.steps.length ≤ n'.attempts.countP (·.used))
    (new : ∀ u ∈ z'.steps, ∀ t' ∈ u.attempt, t' = t ∧ Flies p u z.msg (M.attempt (n.id t)) r' k' ∨
      u ∈ z.steps ∧ n.attempts[t']!.nonce ≠ n.attempts[t]!.nonce)
    (old : ∀ u ∈ z.steps, ∀ t' ∈ u.attempt, n.attempts[t']!.nonce ≠ n.attempts[t]!.nonce → u ∈ z'.steps)
    (live : ∀ j, k'.live i = some j → j = M.attempt (n.id t) ∧ ∃ u ∈ z'.steps, u.attempt = some t) :
    Sound p n' M (st.put (M.attempt (n.id t)) r' k' more) := by
  have get (u : ℕ) : n'.attempts[u]! = if u = t then { n.attempts[u]! with used := true } else n.attempts[u]! := by
    have := use_get n t u
    simp only [Note.use, mark_attempts, ht, and_true] at this
    rw [attempts, this]
  have id' (u : ℕ) : n'.id u = n.id u := by simp only [Note.id, get, batches]; split <;> rfl
  have roles' (u : ℕ) : n'.roles u = n.roles u := by simp only [Note.roles, get, batches]; split <;> rfl
  have len : n'.attempts.length = n.attempts.length := by simp [attempts]
  obtain ⟨fa, fn⟩ := find_iff.1 P.find
  have la := (List.getElem?_eq_some_iff.1 fa).1
  have ln := (List.getElem?_eq_some_iff.1 fn).1
  have nget (b : ℕ) : n'.nonces[b]? = if b = n.attempts[t]!.nonce then some (f m) else n.nonces[b]? := by
    rw [nonces, List.getElem?_modify]
    by_cases e : b = n.attempts[t]!.nonce
    · rw [if_pos e, e, P.note]; simp
    · rw [if_neg e]; simp only [if_neg (Ne.symm e)]; cases n.nonces[b]? <;> rfl
  have ids : n'.nonces.map (·.id) = n.nonces.map (·.id) := by
    refine List.ext_getElem? fun b => ?_
    simp only [List.getElem?_map, nget]
    split
    · rename_i e; rw [e, P.note]; simp [hf.1]
    · rfl
  have other {t' m₁ r₁ k₁ i₁} (l : t' < n.attempts.length) (P₁ : Placed p n M st t' m₁ r₁ k₁ i₁)
      (e : n.attempts[t']!.nonce ≠ n.attempts[t]!.nonce) :
      (st.put (M.attempt (n.id t)) r' k' more).find (M.attempt (n.id t')) = some (r₁, k₁) :=
    find_put_ne P₁.find (fun x => e (by rw [h.attempt_inj l ht x])) fun x =>
      e (h.nonce_inj P₁.note P.note (by rw [← P₁.nonce, x, en, P.nonce]))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨a, b, c, d, e, g⟩ := h.names
    refine ⟨a, b, c, d, ?_, by simpa [State.put] using g⟩
    rw [e]
    refine List.ext_getElem? fun x => ?_
    simp only [State.put, List.getElem?_map, List.getElem?_set, en]
    split
    · rename_i e; subst e; simp [ln, ek, (List.getElem?_eq_some_iff.1 fn).2]
    · rfl
  · refine ⟨batches ▸ h.apart.1, ids ▸ h.apart.2.1, ?_⟩
    rw [len, show n'.id = n.id from funext id']; exact h.apart.2.2
  · have := congrArg List.length ids
    simp only [List.length_map] at this
    exact ⟨len ▸ h.counts.1, this ▸ h.counts.2.1, batches ▸ h.counts.2.2⟩
  · intro m₁ hm₁
    obtain ⟨b, hb⟩ := List.getElem?_of_mem hm₁
    rw [nget] at hb
    split at hb
    · cases hb
      refine ⟨k', ?_, i, hf.2 ▸ ek ▸ P.roles.2.1, ek ▸ P.roles.2.2.2, marks⟩
      simp [State.put, hf.1, ← P.nonce, en, ln]
    · rename_i e
      obtain ⟨k₁, hk₁, rest⟩ := h.nonces m₁ (List.mem_of_getElem? hb)
      refine ⟨k₁, ?_, rest⟩
      have : r.nonce ≠ M.nonce m₁.id := fun x => e (h.nonce_inj hb P.note (x.symm.trans P.nonce))
      simpa [State.put, List.getElem?_set, en, this] using hk₁
  · intro u a ha
    have lu : u < n.attempts.length := len ▸ (List.getElem?_eq_some_iff.1 ha).1
    have ea : a = n'.attempts[u]! := by simp [List.getElem!_eq_getElem?_getD, Option.mem_def.1 ha]
    obtain ⟨m₁, r₁, k₁, i₁, P₁⟩ := h.placed lu
    have an : a.nonce = n.attempts[u]!.nonce := by rw [ea, get]; split <;> rfl
    have hm : ∃ m₂ ∈ n'.nonces[a.nonce]?, m₂.id = m₁.id ∧ m₂.roles = m₁.roles := by
      rw [an, nget]
      split
      · rename_i e; obtain ⟨rfl, -⟩ := P₁.same P e; exact ⟨_, rfl, hf⟩
      · exact ⟨m₁, P₁.note, rfl, rfl⟩
    obtain ⟨m₂, hm₂, e₁, e₂⟩ := hm
    by_cases e : u = t
    · subst e
      obtain ⟨rfl, rfl, rfl⟩ := P₁.same P rfl
      obtain rfl : r₁ = r := by have := P₁.find.symm.trans P.find; simpa using (Prod.mk.inj (Option.some.inj this)).1
      refine ⟨m₂, hm₂, r', by simp [State.put, id', la], ?_, ?_, ?_, ?_⟩
      · rw [roles', e₂]; exact P.roles.1
      · rw [en, e₁]; exact P.nonce
      · rw [eb, e₂, P.roles.2.2.1]; exact P.roles.2.1
      · rw [ea, get, if_pos rfl]; intro x; cases x
    · have : M.attempt (n.id t) ≠ M.attempt (n.id u) := fun x => e (h.attempt_inj ht lu x).symm
      refine ⟨m₂, hm₂, r₁, by simpa [State.put, id', List.getElem?_set, this] using (find_iff.1 P₁.find).1, ?_, ?_, ?_, ?_⟩
      · rw [roles', e₂]; exact P₁.roles.1
      · rw [e₁]; exact P₁.nonce
      · rw [e₂, P₁.roles.2.2.1]; exact P₁.roles.2.1
      · rw [ea, get, if_neg e]
        intro x i₂ y
        rw [P₁.roles.2.2.1] at y
        exact signer_unique y P₁.roles.2.2.2 ▸ P₁.used x
  · intro z₁ hz₁
    obtain rfl : z' = z₁ := by simpa [hz'] using hz₁
    obtain ⟨a, b, -, -, old'⟩ := h.session z hz
    refine ⟨same.2.1 ▸ a, by rw [same.2.1, same.2.2]; exact b, once.1, once.2, fun u hu t' ht' => ?_⟩
    rw [len, id', roles', get, same.1, same.2.1]
    rcases new u hu t' ht' with ⟨rfl, F⟩ | ⟨hu', e⟩
    · exact ⟨ht, by simp, roles ▸ P.roles.1, (r', k'), find_put P.find en, F⟩
    · obtain ⟨l, x, y, -⟩ := old' u hu' t' ht'
      obtain ⟨m₁, r₁, k₁, i₁, P₁⟩ := h.placed l
      refine ⟨l, by split; exacts [rfl, x], y, (r₁, k₁), other l P₁ e, (h.flight hz hu' ht' P₁).1⟩
  · intro b k₁ hk₁ i₁ j a₁ a₂
    refine ⟨z', hz', ?_⟩
    by_cases e : b = r.nonce
    · subst e
      obtain rfl : k' = k₁ := by simpa [State.put, en, ln] using hk₁
      obtain rfl := signer_unique a₁ (ek ▸ P.roles.2.2.2)
      obtain ⟨rfl, u, hu, e⟩ := live j a₂
      exact ⟨u, hu, t, e, by rw [id'], by simp [State.put, la, en]⟩
    · have hk : st.nonces[b]? = some k₁ := by simpa [State.put, List.getElem?_set, en, Ne.symm e] using hk₁
      obtain ⟨z₁, hz₁, u, hu, t', ht', rfl, g⟩ := h.live b k₁ hk i₁ _ a₁ a₂
      obtain rfl : z = z₁ := by simpa [hz] using hz₁
      have l := ((h.session z hz).2.2.2.2 u hu t' ht').1
      obtain ⟨m₁, r₁, k₂, i₂, P₁⟩ := h.placed l
      have g' : r₁.nonce = b := by simpa [(find_iff.1 P₁.find).1] using g
      have d : n.attempts[t']!.nonce ≠ n.attempts[t]!.nonce := fun x => e (by
        obtain ⟨rfl, -⟩ := P₁.same P x; rw [← g', P₁.nonce, P.nonce])
      refine ⟨u, old u hu t' ht' d, t', ht', by rw [id'], ?_⟩
      rw [(find_iff.1 (other l P₁ d)).1]; simp [g']

end Refine.Nunatak
