import Graupel.Moves.Proof.DealtSteps
/-! # How the record of resharing grows -/
noncomputable section
namespace Graupel.Reshare.Moves.Deal
open Classical Finset Function Common
variable {L : Line} {p p' p'' : Pub L} {y : Sums.Box.Call L} {m : Seat L} {n : Digest}

/-- The machine that a call corrupts. -/
def fell : Sums.Box.Call L → Pub L → Option (Seat L) | .fall m, p => if p.2.Falls m then some m else none | _, _ => none
/-- The table and the record after a list of calls. -/
def run (l : List (Sums.Box.Call L)) (p : Pub L) : Pub L := l.foldl (fun p y => next y p) p
/-- The table and the weights of a run with a list. -/
def weighed (p : Pub L) (n : Digest) : Option (Table × Weights) := p.1.bind fun T => (p.2.runs n).bind fun y => y.weights.map (T, ·)
theorem after_fallen (r : Record L) (c) : (after r c).fallen = r.fallen := by
  unfold after; split <;> (try split_ifs) <;> rfl
theorem fell_some (h : fell y p = some m) : y = .fall m ∧ p.2.Falls m ∧ next y p = (p.1, p.2.fall m) := by
  cases y <;> simp only [fell, reduceCtorEq] at h
  split_ifs at h with f
  cases h; exact ⟨rfl, f, by simp only [next, if_pos f]⟩
theorem fell_none (h : fell y p = none) : (next y p).2.fallen = p.2.fallen := by
  obtain ⟨_ | T, r⟩ := p <;> cases y <;> simp only [next, after_fallen, Record.dealt] <;> simp only [fell] at h <;>
    split_ifs at h with f <;> rw [if_neg f]

/-- Corruptions, requests, weights and the strings of dealers stay, and a corrupted signer deals no more. -/
structure Grows (p p' : Pub L) : Prop where
  table : ∀ T, p.1 = some T → p'.1 = some T
  fallen : ∀ c, p.2.fallen c ⊆ p'.2.fallen c
  runs : ∀ n y, p.2.runs n = some y → ∃ y', p'.2.runs n = some y' ∧ y'.q = y.q ∧ (∀ w, y.weights = some w → y'.weights = some w) ∧
    ∀ j, y.dealt j ≠ none ∨ j ∈ p.2.fallen y.q.old → y'.dealt j = y.dealt j
theorem Grows.refl (p : Pub L) : Grows p p := ⟨fun _ => id, fun _ => subset_rfl, fun _ y h => ⟨y, h, rfl, fun _ => id, fun _ _ => rfl⟩⟩
theorem Grows.trans (h : Grows p p') (h' : Grows p' p'') : Grows p p'' :=
  ⟨fun T e => h'.table T (h.table T e), fun c => (h.fallen c).trans (h'.fallen c), fun n y e => by
    obtain ⟨y', e', a, b, c⟩ := h.runs n y e
    obtain ⟨y'', e'', a', b', c'⟩ := h'.runs n y' e'
    exact ⟨y'', e'', a'.trans a, fun w u => b' w (b w u), fun j u => (c' j (u.imp (fun v => c j (.inl v) ▸ v) fun v =>
      a ▸ h.fallen _ v)).trans (c j u)⟩⟩
theorem Grows.weighed (h : Grows p p') {v} (e : weighed p n = some v) : weighed p' n = some v := by
  simp only [Deal.weighed, Option.bind_eq_some_iff, Option.map_eq_some_iff] at e ⊢
  obtain ⟨T, a, y, b, w, c, d⟩ := e
  obtain ⟨y', b', -, c', -⟩ := h.runs n y b
  exact ⟨T, h.table T a, y', b', w, c' w c, d⟩
theorem grows_put {T} {r r' : Record L} {y y' : Run L} (e : r.runs n = some y) (f : r'.fallen = r.fallen)
    (u : r'.runs = update r.runs n (some y')) (a : y'.q = y.q) (b : ∀ w, y.weights = some w → y'.weights = some w)
    (c : ∀ j, y.dealt j ≠ none ∨ j ∈ r.fallen y.q.old → y'.dealt j = y.dealt j) : Grows (T, r) (T, r') :=
  ⟨fun _ => id, fun _ => f ▸ subset_rfl, fun n' z h => by
    by_cases o : n' = n
    · subst o; cases e.symm.trans h; exact ⟨y', by simp [u], a, b, c⟩
    · exact ⟨z, by simpa [u, o] using h, rfl, fun _ => id, fun _ _ => rfl⟩⟩
theorem grows_after (T) (r : Record L) (c) : Grows (T, r) (T, after r c) := by
  unfold after
  split
  · split_ifs with h
    · exact ⟨fun _ => id, fun _ => subset_rfl, fun n y e => ⟨y, (update_of_ne (by rintro rfl; simp [h.1] at e) ..).trans e, rfl,
        fun _ => id, fun _ _ => rfl⟩⟩
    · exact .refl _
  · next g =>
    obtain ⟨e, a, -, b, -⟩ := gate_some.1 g
    exact grows_put e rfl rfl rfl (fun _ => id) fun j u => update_of_ne (by rintro rfl; exact u.elim (· b) (mem_sdiff.1 a).2) ..
  · next g => exact grows_put (gate_some.1 g).1 rfl rfl rfl (fun _ => id) fun _ _ => rfl
  · next g =>
    obtain ⟨e, -, -, a, -⟩ := gate_some.1 g
    exact grows_put e rfl rfl rfl (fun w u => by rw [u] at a; exact congrArg some a.symm) fun _ _ => rfl
  · exact ⟨fun _ => id, fun _ => subset_rfl, (Grows.refl (T, r)).runs⟩
  · exact .refl _
theorem fall_sub (r : Record L) (m : Seat L) (c) : r.fallen c ⊆ (r.fall m).fallen c := by
  by_cases h : c = m.1
  · subst h; simp [Record.fall, subset_insert]
  · simp [Record.fall, h]
theorem grows_next (y) (p : Pub L) : Grows p (next y p) := by
  have fall (m T) (r : Record L) : Grows (T, r) (T, if r.Falls m then r.fall m else r) := by
    split_ifs
    exacts [⟨fun _ => id, fall_sub r m, (Grows.refl (T, r)).runs⟩, .refl _]
  obtain ⟨_ | T, r⟩ := p <;> cases y
  exacts [.refl _, fall .., ⟨nofun, fun _ => subset_rfl, (Grows.refl (none, r)).runs⟩, .refl _, grows_after .., fall .., .refl _, .refl _]
theorem grows_run (l) (p : Pub L) : Grows p (run l p) := by
  induction l generalizing p with
  | nil => exact .refl p
  | cons y l ih => exact (grows_next y p).trans (ih _)

/-- What each record of the box meets. -/
structure Sound (p : Pub L) : Prop where
  few : ∀ c, #(p.2.fallen c) < L.t c
  once : p.2.names.Nodup
  all : ∀ n, n ∈ p.2.names ↔ p.2.runs n ≠ none
  admits : ∀ n y, p.2.runs n = some y → y.q.Admits
  full : ∀ n y, p.2.runs n = some y → y.weights ≠ none → ∀ k : Party, k.val < L.n y.q.new → k ∈ y.added ∪ p.2.fallen y.q.new
  blank : p.1 = none → ∀ n, p.2.runs n = none
theorem sound_start (h : Sums.Sized L) : Sound (L := L) (none, .start) :=
  ⟨fun c => (h c).1, List.nodup_nil, by simp [Record.start], nofun, nofun, fun _ _ => rfl⟩
theorem Sound.put {T} {r r' : Record L} (h : Sound (some T, r)) {y y' : Run L} (e : r.runs n = some y) (f : r'.fallen = r.fallen)
    (g : r'.names = r.names) (u : r'.runs = update r.runs n (some y')) (a : y'.q = y.q)
    (b : y'.weights ≠ none → ∀ k : Party, k.val < L.n y.q.new → k ∈ y'.added ∪ r.fallen y.q.new) : Sound (some T, r') := by
  refine ⟨f ▸ h.few, g ▸ h.once, fun n' => ?_, fun n' z d => ?_, fun n' z d => ?_, nofun⟩ <;> by_cases o : n' = n
  · subst o; simpa [g, u, e] using h.all n'
  · simpa [g, u, o] using h.all n'
  · subst o; cases (show y' = z by simpa [u] using d); exact a ▸ h.admits _ _ e
  · exact h.admits n' z (by simpa [u, o] using d)
  · subst o; cases (show y' = z by simpa [u] using d); rw [a]; exact f ▸ b
  · exact f ▸ h.full n' z (by simpa [u, o] using d)
theorem Sound.after {T} {r : Record L} (h : Sound (some T, r)) (c) : Sound (some T, after r c) := by
  unfold Deal.after
  split
  · next n q =>
    split_ifs with g
    · refine ⟨h.few, List.nodup_cons.2 ⟨fun i => (h.all n).1 i g.1, h.once⟩, fun n' => ?_, fun n' z d => ?_, fun n' z d => ?_, nofun⟩ <;>
        by_cases o : n' = n
      · simp [o]
      · simpa [o] using h.all n'
      · subst o; cases (update_self ..).symm.trans d; exact g.2
      · exact h.admits n' z (by simpa [o] using d)
      · subst o; cases (update_self ..).symm.trans d; exact fun u => (u rfl).elim
      · exact h.full n' z (by simpa [o] using d)
    · exact h
  · next g => exact h.put (gate_some.1 g).1 rfl rfl rfl rfl fun u k v => h.full _ _ (gate_some.1 g).1 u k v
  · next g => exact h.put (gate_some.1 g).1 rfl rfl rfl rfl fun u k v =>
      union_subset_union_left (subset_insert ..) (h.full _ _ (gate_some.1 g).1 u k v)
  · next g => exact h.put (gate_some.1 g).1 rfl rfl rfl rfl fun _ => (gate_some.1 g).2.2.1
  · exact ⟨h.few, h.once, h.all, h.admits, h.full, nofun⟩
  · exact h
theorem Sound.next (h : Sound p) (y) : Sound (next y p) := by
  have fall (m T) (r : Record L) (h : Sound (T, r)) : Sound (T, if r.Falls m then r.fall m else r) := by
    split_ifs with f
    · refine ⟨fun c => ?_, h.once, h.all, h.admits, fun n y e u k v => union_subset_union_right (fall_sub r m _) (h.full n y e u k v), h.blank⟩
      by_cases o : c = m.1
      · subst o; simpa [Record.fall, card_insert_of_notMem f.1] using f.2
      · simpa [Record.fall, o] using h.few c
    · exact h
  obtain ⟨_ | T, r⟩ := p <;> cases y
  exacts [h, fall _ _ _ h, ⟨h.few, h.once, h.all, h.admits, h.full, nofun⟩, h, h.after _, fall _ _ _ h, h, h]
theorem Sound.run (h : Sound p) (l) : Sound (run l p) := by
  induction l generalizing p with
  | nil => exact h
  | cons y l ih => exact ih (h.next y)
theorem Sound.least (h : Sound p) {q : Request L} (a : q.Admits) : least p.2 q ∈ honest p.2 q := by
  obtain ⟨j, e⟩ := min_of_nonempty (s := honest p.2 q) (sdiff_nonempty_of_card_lt_card ((h.few _).trans_le a.2.1))
  exact (show Deal.least p.2 q = j from congrArg (Option.getD · 0) e) ▸ mem_of_min e
end Graupel.Reshare.Moves.Deal
