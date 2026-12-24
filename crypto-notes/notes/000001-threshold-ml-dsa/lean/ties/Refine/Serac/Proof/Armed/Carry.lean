import Refine.Serac.Proof.Armed.Rounds
/-! # Requests, failures and the call for salts -/
noncomputable section
namespace Refine.Serac.Proof.Armed
open Aeneas Aeneas.Std Rust serac Classical
open serac.coordinator (Coordinator Want)
open Refine.NunatakCores (Ident Stand Due out)
open Refine.NunatakCores.Proof.Armed (out_perm nodup_parts place_inj places_inj)
open Common (Bytes)

variable {c : Coordinator} {b : Board}

def Locks (h h' : Known) : Prop := h' = h ∨ h.state = .free ∧ h' = { h with state := .locked }

theorem Locks.trans {a b d : Known} (x : Locks a b) (y : Locks b d) : Locks a d := by
  rcases x with rfl | ⟨s, rfl⟩
  · exact y
  · rcases y with rfl | ⟨t, -⟩
    · exact .inr ⟨s, rfl⟩
    · simp at t
theorem locks_trans : ∀ {a b d : List Known}, List.Forall₂ Locks a b → List.Forall₂ Locks b d → List.Forall₂ Locks a d
  | _, _, _, .nil, .nil => .nil
  | _, _, _, .cons x p, .cons y q => .cons (x.trans y) (locks_trans p q)
theorem locks_ids : ∀ {a b : List Known}, List.Forall₂ Locks a b → b.map (·.id) = a.map (·.id)
  | _, _, .nil => rfl
  | _, _, .cons x p => by
    simp only [List.map_cons, locks_ids p]
    rcases x with rfl | ⟨-, rfl⟩ <;> rfl
theorem locks_back : ∀ {a b : List Known}, List.Forall₂ Locks a b → ∀ h' ∈ b, ∃ h ∈ a, Locks h h'
  | _, _, .nil => by simp
  | _, _, .cons x p => by
    intro h' m
    rcases List.mem_cons.1 m with rfl | m
    · exact ⟨_, List.mem_cons_self, x⟩
    · obtain ⟨h, k, y⟩ := locks_back p h' m
      exact ⟨h, List.mem_cons_of_mem _ k, y⟩
theorem locks_keep : ∀ {a b : List Known}, List.Forall₂ Locks a b → ∀ h ∈ a, h.state ≠ .free → h ∈ b
  | _, _, .nil => by simp
  | _, _, .cons x p => by
    intro h m s
    rcases List.mem_cons.1 m with rfl | m
    · rcases x with rfl | ⟨t, -⟩
      · exact List.mem_cons_self
      · exact absurd t s
    · exact List.mem_cons_of_mem _ (locks_keep p h m s)
theorem has_locked {a b : List Known} (p : List.Forall₂ Locks a b) {x i} (h : Has a x i .locked) : Has b x i .locked :=
  let ⟨k, m, y⟩ := h; ⟨k, locks_keep p k m (by rw [y.2.2]; simp), y⟩
theorem has_free {a b : List Known} (p : List.Forall₂ Locks a b) {x i} (h : Has b x i .free) : Has a x i .free := by
  obtain ⟨k, m, y⟩ := h
  obtain ⟨h, m', rfl | ⟨-, rfl⟩⟩ := locks_back p k m
  · exact ⟨_, m', y⟩
  · simp at y

/-- One part. -/
theorem one_spec (n part : ℕ) (l : List Known) (batches : List Bytes) :
    let r := l.foldl (carryOne n part) ([], batches, [])
    List.Forall₂ Locks l r.1 ∧ r.2.2.length ≤ n ∧ r.2.2.Sublist (l.map (·.id)) ∧ ∀ x ∈ r.2.2, Has l x part .free ∧ Has r.1 x part .locked := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l h ih =>
    obtain ⟨p, k, u, y⟩ := ih
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, List.map_append]
    generalize List.foldl (carryOne n part) ([], batches, []) l = s at *
    have more : ∀ {a e : List Known} {x i t}, Has a x i t → Has (a ++ e) x i t := fun ⟨k, m, z⟩ => ⟨k, List.mem_append_left _ m, z⟩
    unfold carryOne
    split
    · rename_i w
      refine ⟨List.rel_append p (.cons (.inr ⟨w.2.2.1, rfl⟩) .nil), by simpa using w.1, u.append (.refl _), fun x e => ?_⟩
      rcases List.mem_append.1 e with e | e
      · exact ⟨more (y x e).1, more (y x e).2⟩
      · rw [List.mem_singleton.1 e]
        exact ⟨⟨h, by simp, rfl, w.2.1, w.2.2.1⟩, ⟨_, List.mem_append_right _ (List.mem_singleton_self _), rfl, w.2.1, rfl⟩⟩
    · exact ⟨List.rel_append p (.cons (.inl rfl) .nil), k, u.trans (List.sublist_append_left _ _), fun x e => ⟨more (y x e).1, more (y x e).2⟩⟩

theorem carry_spec (n : ℕ) (l : List Known) (parts : ℕ) (hn : (l.map (·.id)).Nodup) : let r := carry n l parts
    r.2.2.flatten.Nodup ∧ List.Forall₂ Locks l r.1 ∧
    r.2.2.length = parts ∧ ∀ i, ∀ a ∈ r.2.2[i]?, a.length ≤ n ∧ ∀ x ∈ a, Has l x i .free ∧ Has r.1 x i .locked := by
  induction parts with
  | zero => exact ⟨by simp [carry], List.forall₂_same.2 fun _ _ => .inl rfl, by simp [carry]⟩
  | succ part ih =>
    obtain ⟨d, p, len, y⟩ := ih
    simp only [carry]
    generalize carry n l part = s at *
    obtain ⟨p', n', u', y'⟩ := one_spec n part s.1 s.2.1
    have hs : (s.1.map (·.id)).Nodup := locks_ids p ▸ hn
    refine ⟨?_, locks_trans p p', by simp [len], fun i a m => ?_⟩
    · rw [List.flatten_append, List.nodup_append]
      refine ⟨d, by simpa using u'.nodup hs, fun x m z m' e => ?_⟩
      subst e
      obtain ⟨a, ma, m⟩ := List.mem_flatten.1 m
      obtain ⟨i, e⟩ := List.getElem?_of_mem ma
      simpa using (has_same hs ((y i a e).2 x m).2 (y' x (by simpa using m')).1).2
    · by_cases hi : i < s.2.2.length
      · rw [Option.mem_def, List.getElem?_append_left hi] at m
        exact ⟨(y i a m).1, fun x e => ⟨((y i a m).2 x e).1, has_locked p' ((y i a m).2 x e).2⟩⟩
      · rw [Option.mem_def, List.getElem?_append_right (by omega), List.getElem?_singleton] at m
        split at m
        · cases m
          obtain rfl : i = part := by omega
          exact ⟨n', fun x e => ⟨has_free p (y' x e).1, (y' x e).2⟩⟩
        · cases m

/-- The rows of columns whose names are apart are apart. -/
theorem rows_nodup (C : List (List Ident)) (n : ℕ) (col : ∀ a ∈ C, a.Nodup)
    (apart : ∀ (i j : ℕ) x, (∃ a ∈ C[i]?, x ∈ a) → (∃ a ∈ C[j]?, x ∈ a) → i = j) :
    ((List.range n).map fun k => C.map (·[k]?)).flatten.reduceOption.Nodup := by
  have at' : ∀ (k i : ℕ) x, (C.map (·[k]?))[i]? = some (some x) → ∃ a ∈ C[i]?, a[k]? = some x := fun k i x e => by simpa using e
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.flatten_append, List.reduceOption_append, List.nodup_append]
    refine ⟨ih, ?_, fun x m z m' e => ?_⟩
    · simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil]
      refine nodup_parts _ fun i j x u v => ?_
      obtain ⟨a, ma, u⟩ := at' _ _ _ u
      obtain ⟨a', ma', v⟩ := at' _ _ _ v
      exact apart i j x ⟨a, ma, List.mem_of_getElem? u⟩ ⟨a', ma', List.mem_of_getElem? v⟩
    · subst e
      obtain ⟨r, mr, m⟩ := List.mem_flatten.1 (List.reduceOption_mem_iff.1 m)
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 mr
      simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil] at m'
      obtain ⟨i, u⟩ := List.getElem?_of_mem m
      obtain ⟨j, v⟩ := List.getElem?_of_mem (List.reduceOption_mem_iff.1 m')
      obtain ⟨a, ma, u⟩ := at' _ _ _ u
      obtain ⟨a', ma', v⟩ := at' _ _ _ v
      obtain rfl := apart i j x ⟨a, ma, List.mem_of_getElem? u⟩ ⟨a', ma', List.mem_of_getElem? v⟩
      obtain rfl : a = a' := Option.mem_unique ma ma'
      have := (List.getElem?_inj (List.getElem?_eq_some_iff.1 u).1 (col a (List.mem_of_getElem? ma))).1 (u.trans v.symm)
      have := List.mem_range.1 hk
      omega

theorem locks_spec (T : Tracked c b) {l : List Known} (p : List.Forall₂ Locks b.items l) : Goes c b { b with items := l } :=
  change T (by have := T.apart.1; simp only [Board.ids] at this ⊢; exact locks_ids p ▸ this)
    (fun h m => by
      obtain ⟨k, mk, rfl | ⟨-, rfl⟩⟩ := locks_back p h m
      · exact ⟨_, mk, rfl, rfl, rfl⟩
      · exact ⟨k, mk, rfl, rfl, rfl⟩) .rfl
    (List.Subperm.refl _) (fun h m a _ s => locks_keep p h m (by simp [s])) (loaded T :)
    fun w hw => ⟨w, hw, rfl, fun h m s => locks_keep p h m (by simp [s])⟩

theorem request_spec (T : Tracked c b) (hw : b.work = none) (want : Want) (n : ℕ) : let b' := b.cleared.locked c want n
    Goes c b b' ∧ Goes c b { b' with items := restate b'.items .locked .free } ∧ ∀ turn (w : coordinator.Work),
      ¬ b.cleared.Short c want n → b.cleared.Sets c n want w.order.task → Goes c b { b' with turn, work := some w } := by
  intro b'
  have C : Goes c b b.cleared := unread T
  obtain ⟨d, p, len, y⟩ := carry_spec n b.cleared.items (1 + stages c.group.profile) C.1.apart.1
  have F : Goes c b b' ∧ b'.work = none := by
    simp only [b', Board.locked]
    split
    · exact ⟨C.trans (locks_spec C.1 p), hw⟩
    · exact ⟨C, hw⟩
  obtain ⟨F, hw'⟩ := F
  refine ⟨F, F.trans (change F.1 (by simp only [Board.ids, restate_ids]; exact F.1.apart.1) (restate_stems _ _ _) .rfl (List.Subperm.refl _)
    (fun k m a _ s => restate_keeps m (by simp [s])) (loaded F.1 :) fun w h => by rw [show _ = none from hw'] at h; cases h),
    fun turn w long sets => ⟨⟨F.1.apart, F.1.finds, fun k => ⟨(F.1.sums k).nonces, (F.1.sums k).pools, (F.1.sums k).flights⟩, fun v hv => ?_⟩, F.2⟩⟩
  cases hv
  obtain ⟨relay, layout, S, task⟩ := w
  rcases want with _ | _ | _ <;> rcases task with ⟨τ, all⟩ | ⟨m, pool⟩ | m <;> simp only [Board.Sets] at sets
  · have e : named ⟨S, .Attempts τ all⟩ = (List.range n).map fun k => (b.cleared.columns c n).2.2.map (·[k]?) := sets.2
    have long : n ≤ ((b.cleared.columns c n).2.2[0]!).length := not_lt.1 fun h => long (.inl ⟨rfl, h⟩)
    have items : b'.items = (b.cleared.columns c n).1 := by simp [b', Board.locked]
    unfold Board.columns at e long items
    refine ⟨?_, fun a m => ?_, by simp⟩
    · rw [carried, e]
      refine rows_nodup _ _ (fun a m => (List.nodup_flatten.1 d).1 a m) fun i j x ⟨a, ma, u⟩ ⟨a', ma', v⟩ => ?_
      exact (has_same C.1.apart.1 ((y i a ma).2 x u).1 ((y j a' ma').2 x v).1).1
    · rw [e] at m
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 m
      have hk := List.mem_range.1 hk
      refine ⟨by simp [len], ?_, fun i x u => ?_⟩
      · rw [getElem!_pos _ 0 (by omega)] at long
        rw [getElem!_pos _ 0 (by simp [len])]
        simp only [List.getElem_map, ne_eq, List.getElem?_eq_none_iff]; omega
      · obtain ⟨a, ma, u⟩ : ∃ a ∈ (carry n b.cleared.items (1 + stages c.group.profile)).2.2[i]?, a[k]? = some x := by simpa using u
        exact items ▸ ((y i a ma).2 x (List.mem_of_getElem? u)).2
  · refine ⟨by simp [carried, named], by simp [named], fun m' k e => long (.inr ⟨rfl, k, ?_⟩)⟩
    cases e
    simpa [k] using sets.2.symm
  · exact ⟨by simp [carried, named], by simp [named], by simp⟩

theorem discard_spec : Goes c b b.discard :=
  ⟨⟨by simp [Board.discard, Board.ids, Board.kits, Board.keys, Board.pending, Board.flights], by simp [Board.discard, Board.pending, Board.flights],
    fun _ => ⟨by simp [Board.discard], by simp [Board.discard], by simp [Board.discard, Board.flights]⟩, by simp [Board.discard]⟩,
    by simp [Board.discard, Board.ids], by simp [Board.discard, Board.kits]⟩

theorem fail_spec (T : Tracked c b) (ended : Bool) : Goes c b (b.fail c ended) := by
  unfold Board.fail
  dsimp only
  obtain ⟨nd, back, keep⟩ := pull_spec (·.state = .locked) b.items _ T.apart.1
  exact change T nd (.of back) .rfl (List.Subperm.refl _) (fun h x a _ s => keep h x (by simp [s])) (loaded T :) (by simp)

theorem tidy_spec (T : Tracked c b) : Goes c b (b.tidy c) := by
  unfold Board.tidy
  dsimp only
  obtain ⟨nd, back, keep⟩ := pull_spec (fun h => h.state = .free ∧ h.pool ≠ none ∧ stocked b.pools h.pool = none) b.items b.dropped T.apart.1
  refine change T nd (.of back) (.of ?_) (List.Subperm.refl _) (fun h x a _ s => keep h x (by simp [s])) (loaded T :)
    fun w hw => ⟨w, hw, rfl, fun h x s => keep h x (by simp [s])⟩
  dsimp only
  rcases List.eq_nil_or_concat b.pools with e | ⟨l, s, e⟩ <;> simp [e]

theorem lacks_spec (T : Tracked c b) (attempts nonces : ℕ) : Goes c b (b.lacks c attempts nonces).2 := by
  unfold Board.lacks
  dsimp only
  split
  · exact (closeFlights T).trans (tidy_spec (closeFlights T).1)
  · exact tidy_spec T

end Refine.Serac.Proof.Armed
