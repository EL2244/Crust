import Refine.RimeEarned.Proof.HostBound.Steps
/-! # What a request does to the sessions, and what it counts -/
noncomputable section
namespace Refine.RimeEarned
open Classical Rust Fips204 RimeCapped Relation Host
namespace Rations
variable {φ : Fns} {account gid b : Bytes} {h : Host}
theorem passed_prefix {h' : Host} {step} (t) (e : h'.slots = h.slots ++ t) : h.passed h' gid step = 0 := by
  unfold passed; rw [e]; exact count_prefix (by simp) _ _
/-- A step at place i counts once if it stores a reply, under the gid and the step of its session. -/
theorem passed_set {h' : Host} {step i s} (hi : i < h.slots.length) (e : h'.slots = h.slots.set i s) : h.passed h' gid step =
    if h.slots[i].gid = gid ∧ h.slots[i].state.waits = step ∧ h.slots[i].replies.length < s.replies.length then 1 else 0 := by
  unfold passed; rw [e, count_set (by simp) _ _ hi]; simp
theorem begun_short {h' : Host} (e : h'.slots.length ≤ h.slots.length) : h.begun h' gid = 0 := by
  unfold begun; rw [List.drop_eq_nil_of_le e]; rfl
theorem begun_one {h' : Host} {s} (e : h'.slots = h.slots ++ [s]) : h.begun h' gid = if s.gid = gid then 1 else 0 := by
  unfold begun; rw [e, List.drop_left]; simp [List.countP_cons]
theorem note_keeps (step) (s : Slot) : (h.note φ step b s).gid = s.gid := by
  unfold note
  cases h.row s.gid with
  | none => rfl
  | some ρ => rw [Option.elim_some]; split_ifs <;> rfl
theorem runs_wait {α β : Type} (f : α → β) (n : Name) (p account) (r : Except Why (α × Bytes × Process)) (z) :
    (n.runs p account r).1.map f ≠ .wait z := by
  unfold Name.runs
  split_ifs
  · exact nofun
  · rcases r with w | ⟨x, c, q⟩ <;> exact nofun
theorem step_wait {a st z} (e : (h.step φ account gid a b st).1 = .wait z) :
    z = wait φ b ∧ (h.step φ account gid a b st).2 = h.proc := by
  cases st with
  | committed d =>
    simp only [Host.step] at e
    split at e
    · exact absurd e (runs_wait _ _ _ _ _ _)
    · cases e
  | opened d =>
    simp only [Host.step] at e
    generalize h.file a gid d.fd = o at e
    cases o
    · cases e
    · exact absurd e (runs_wait _ _ _ _ _ _)
  | refined d =>
    simp only [Host.step] at e
    generalize Option.filter _ _ = o at e
    cases o
    · cases e
    · exact absurd e (runs_wait _ _ _ _ _ _)
  | revealed d => exact absurd e (runs_wait _ _ _ _ _ _)
  | flagged d =>
    simp only [Host.step, Flagged.respond] at e ⊢
    split_ifs at e ⊢
    · cases e; exact ⟨rfl, rfl⟩
    · exact absurd e (runs_wait _ _ _ _ _ _)
  | ended => cases e
theorem note_account (step) (s : Slot) : (h.note φ step b s).account = s.account := by
  unfold note
  cases h.row s.gid with
  | none => rfl
  | some ρ => rw [Option.elim_some]; split_ifs <;> rfl
/-- A request leaves the sessions, ends one, ends the host, adds a session or takes one to its next state. -/
inductive Does (φ : Fns) (h : Host) (account fresh b : Bytes) (r : Except Why Bytes × Host) : Prop
  | idle : r.2.slots = h.slots → (∀ reply, r.1 = .ok reply → r.2 = h ∧
      (reply = wait φ b ∨ ∃ s ∈ h.slots, s.account = account ∧ (φ.H "filed" [b], reply) ∈ s.replies)) → Does φ h account fresh b r
  | ends (i w) (hi : i < h.slots.length) : r.1 = .error w → r.2.slots = h.slots.set i { h.slots[i] with state := .ended } →
      Does φ h account fresh b r
  | fault (w) : r.1 = .error w → r.2.slots = [] → Does φ h account fresh b r
  | begins (s d reply) : r.1 = .ok reply → num b 0 1 = 1 → r.2.slots = h.slots ++ [s] → s.account = account →
      s.state = .committed d → s.replies = [(φ.H "filed" [b], reply)] → (commit φ h.proc account fresh b).1 = .ok (d, reply) →
      Does φ h account fresh b r
  | passes (i a s reply) (hi : i < h.slots.length) : r.1 = .ok reply → num b 0 1 ≠ 1 → h.slots[i].state.waits = num b 0 1 →
      r.2.slots = h.slots.set i s → s.gid = h.slots[i].gid → s.account = account →
      s.replies = h.slots[i].replies ++ [(φ.H "filed" [b], reply)] →
      (h.step φ account h.slots[i].gid a b h.slots[i].state).1 = .next s.state reply → Does φ h account fresh b r
theorem does (fresh now) : Does φ h account fresh b (h.request φ account fresh now b) := by
  have no (w) : Does φ h account fresh b (.error w, h) := .idle rfl fun _ => nofun
  unfold Host.request
  split
  · exact no _
  · exact no _
  next a step cm _ hb =>
  obtain ⟨rfl, rfl⟩ : num b 0 1 = step ∧ part b 1 64 = cm := by
    unfold head at hb; split_ifs at hb; cases hb; exact ⟨rfl, rfl⟩
  split
  · exact no _
  split
  · next reply k =>
    refine .idle rfl fun z e => ⟨rfl, .inr ?_⟩
    cases e
    obtain ⟨l₁, l₂, k, -⟩ := List.lookup_eq_some_iff.1 k
    have m : (φ.H "filed" [b], reply) ∈ (h.slots.filter (·.account = account)).flatMap (·.replies) := by rw [k]; simp
    obtain ⟨s, m, k⟩ := List.mem_flatMap.1 m
    exact ⟨s, List.mem_of_mem_filter m, by simpa using List.of_mem_filter m, k⟩
  split_ifs with one
  · unfold Host.commit
    dsimp only
    split
    · exact no _
    split_ifs
    · exact no _
    rcases e : (RimeEarned.commit φ h.proc account fresh b).1 with r | ⟨d, z⟩
    · exact .idle rfl fun _ => nofun
    · exact .begins _ d z rfl one rfl rfl rfl rfl e
  generalize e : List.findIdx? _ _ = o
  cases o with
  | none => exact no _
  | some i =>
    obtain ⟨hi, c, -⟩ := List.findIdx?_eq_some_iff_getElem.1 e
    simp only [decide_eq_true_eq] at c
    rw [Option.elim_some]
    unfold Host.advance
    rw [getElem!_pos h.slots i hi]
    dsimp only
    split
    · next x reply k => exact .passes i a _ reply hi rfl one c.2.2 rfl (note_keeps ..) ((note_account ..).trans c.2.1) rfl k
    · exact .idle (List.set_getElem_self hi) fun _ => nofun
    · next z k =>
      obtain ⟨rfl, k'⟩ := step_wait k
      refine .idle (List.set_getElem_self hi) fun _ e => ⟨?_, .inl (by cases e; rfl)⟩
      rw [k', List.set_getElem_self hi]
    · split_ifs
      · exact .fault _ rfl rfl
      · exact .ends i _ hi rfl rfl
theorem waits_ne (x : State) : x.waits ≠ 1 := by cases x <;> exact nofun
theorem counted : Counted := by
  intro φ h account fresh now b
  dsimp only
  have D := does (φ := φ) (h := h) (account := account) (b := b) fresh now
  generalize h.request φ account fresh now b = r at D ⊢
  cases D with
  | idle e k =>
    refine ⟨fun _ _ gid step => ?_, fun reply x => .inl (k reply x)⟩
    rw [begun_short (congrArg _ e).le, passed_prefix [] (e.trans (List.append_nil _).symm), ite_self]
  | ends i w hi x e =>
    refine ⟨fun _ _ gid step => ?_, fun _ y => by rw [x] at y; cases y⟩
    rw [begun_short (by simp [e]), passed_set hi e]; simp
  | fault w x e =>
    refine ⟨fun _ _ gid step => ?_, fun _ y => by rw [x] at y; cases y⟩
    simp [begun, passed, e]
  | begins s d reply x one e ha _ hr =>
    refine ⟨fun _ y => (by rw [x] at y; cases y), fun z y => .inr ⟨s, by simp [e], ⟨ha, ?_⟩, fun gid step => ?_⟩⟩
    · rw [x] at y; cases y; simp [hr]
    · rw [begun_one e, passed_prefix _ e, one]
      by_cases c : step = 1 <;> simp [c, eq_comm]
  | passes i a s reply hi x one hw e hg ha hr =>
    refine ⟨fun _ y => (by rw [x] at y; cases y), fun z y => .inr ⟨s, e ▸ List.mem_set hi s, ⟨ha, ?_⟩, fun gid step => ?_⟩⟩
    · rw [x] at y; cases y; simp [hr]
    · rw [begun_short (by simp [e]), passed_set hi e, hr, hw, hg]
      by_cases c : step = 1
      · simp [c, one.symm]
      · simp [c, eq_comm]
end Rations
end Refine.RimeEarned
