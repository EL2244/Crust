import Refine.NunatakCores.Proof.Armed.Signing
/-! # Requests, failures and the call for salts -/
noncomputable section
namespace Refine.NunatakCores.Proof.Armed
open Aeneas Aeneas.Std Rust nunatak_cores Classical
open nunatak_cores.coordinator (Coordinator)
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

/-- One attempt. -/
theorem one_spec (l : List Known) (batches : List Bytes) (parts : ℕ) :
    let r := l.foldl carryOne ([], batches, List.replicate parts none)
    List.Forall₂ Locks l r.1 ∧ r.2.2.length = parts ∧ ∀ i x, r.2.2[i]? = some (some x) → Has l x i .free ∧ Has r.1 x i .locked := by
  induction l using List.reverseRecOn with
  | nil => simp [List.getElem?_replicate]
  | append_singleton l h ih =>
    obtain ⟨p, n, y⟩ := ih
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
    generalize List.foldl carryOne ([], batches, List.replicate parts none) l = s at *
    have more : ∀ {a e : List Known} {x i t}, Has a x i t → Has (a ++ e) x i t := fun ⟨k, m, z⟩ => ⟨k, List.mem_append_left _ m, z⟩
    unfold carryOne
    split
    · rename_i w
      refine ⟨List.rel_append p (.cons (.inr ⟨w.1, rfl⟩) .nil), by simpa using n, fun i x e => ?_⟩
      dsimp only at e ⊢
      rw [List.getElem?_set] at e
      split at e
      · rename_i j
        split at e
        · cases e
          exact ⟨⟨h, by simp, rfl, j, w.1⟩, ⟨_, List.mem_append_right _ (List.mem_singleton_self _), rfl, j, rfl⟩⟩
        · cases e
      · exact ⟨more (y i x e).1, more (y i x e).2⟩
    · exact ⟨List.rel_append p (.cons (.inl rfl) .nil), n, fun i x e => ⟨more (y i x e).1, more (y i x e).2⟩⟩

theorem nodup_parts : ∀ (a : List (Option Ident)), (∀ (i j : ℕ) x, a[i]? = some (some x) → a[j]? = some (some x) → i = j) → a.reduceOption.Nodup
  | [], _ => by simp
  | none :: a, h => by
    rw [List.reduceOption_cons_of_none]
    exact nodup_parts a fun i j x p q => by have := h (i + 1) (j + 1) x (by simpa) (by simpa); omega
  | some x :: a, h => by
    rw [List.reduceOption_cons_of_some, List.nodup_cons]
    refine ⟨fun m => ?_, nodup_parts a fun i j x p q => by have := h (i + 1) (j + 1) x (by simpa) (by simpa); omega⟩
    obtain ⟨j, e⟩ := List.getElem?_of_mem (List.reduceOption_mem_iff.1 m)
    have := h 0 (j + 1) x (by simp) (by simpa)
    omega

theorem has_same {l : List Known} (hn : (l.map (·.id)).Nodup) {x i j s t} (p : Has l x i s) (q : Has l x j t) : i = j ∧ s = t := by
  obtain ⟨a, ma, x₁, x₂, x₃⟩ := p
  obtain ⟨b, mb, y₁, y₂, y₃⟩ := q
  have := same_of_id hn ma mb (x₁.trans y₁.symm)
  subst this
  exact ⟨x₂.symm.trans y₂, x₃.symm.trans y₃⟩

theorem carry_spec (parts : ℕ) (l : List Known) (n : ℕ) (hn : (l.map (·.id)).Nodup) : let r := carry parts l n
    r.2.2.flatten.reduceOption.Nodup ∧ List.Forall₂ Locks l r.1 ∧
    ∀ a ∈ r.2.2, a.length = parts ∧ ∀ i x, a[i]? = some (some x) → Has l x i .free ∧ Has r.1 x i .locked := by
  induction n with
  | zero => exact ⟨by simp [carry], List.forall₂_same.2 fun _ _ => .inl rfl, by simp [carry]⟩
  | succ n ih =>
    obtain ⟨d, p, y⟩ := ih
    simp only [carry]
    generalize carry parts l n = s at *
    obtain ⟨p', n', y'⟩ := one_spec s.1 s.2.1 parts
    have hs : (s.1.map (·.id)).Nodup := locks_ids p ▸ hn
    refine ⟨?_, locks_trans p p', fun a m => ?_⟩
    · rw [List.flatten_append, List.reduceOption_append, List.nodup_append]
      refine ⟨d, ?_, fun x m z m' e => ?_⟩
      · simpa using nodup_parts _ fun i j x u v => (has_same hs (y' i x u).1 (y' j x v).1).1
      · subst e
        obtain ⟨a, ma, m⟩ := List.mem_flatten.1 (List.reduceOption_mem_iff.1 m)
        obtain ⟨i, e⟩ := List.getElem?_of_mem m
        simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at m'
        obtain ⟨j, e'⟩ := List.getElem?_of_mem (List.reduceOption_mem_iff.1 m')
        simpa using (has_same hs ((y a ma).2 i x e).2 (y' j x e').1).2
    · rcases List.mem_append.1 m with m | m
      · exact ⟨(y a m).1, fun i x e => ⟨((y a m).2 i x e).1, has_locked p' ((y a m).2 i x e).2⟩⟩
      · rw [List.mem_singleton.1 m]
        exact ⟨n', fun i x e => ⟨has_free p (y' i x e).1, (y' i x e).2⟩⟩

theorem mem_carriedAt {o : items.Order} {x : Ident × ℕ} : x ∈ carriedAt o ↔ ∃ a ∈ named o, a[x.2]? = some (some x.1) := by
  simp only [carriedAt, List.mem_flatMap, List.mem_filterMap, Option.map_eq_some_iff]
  refine exists_congr fun a => and_congr_right fun _ => ⟨?_, fun e => ⟨(some x.1, x.2), List.mem_zipIdx_iff_getElem?.2 e, x.1, rfl, rfl⟩⟩
  rintro ⟨y, m, z, e, rfl⟩
  rw [← e]; exact List.mem_zipIdx_iff_getElem?.1 m

theorem closeFlights_work : b.closeFlights.work = b.work := by
  unfold Board.closeFlights Board.closeIf; cases b.current <;> cases b.ahead <;> rfl

theorem cleared_spec (T : Tracked c b) : Follows c b b.cleared ∧ b.cleared.work = b.work := by
  unfold Board.cleared
  dsimp only
  split
  · exact ⟨via _ (closeFlights (still T rfl rfl rfl rfl rfl rfl)) rfl, closeFlights_work⟩
  · exact ⟨unread T rfl rfl rfl rfl rfl rfl, rfl⟩

theorem locks_spec (T : Tracked c b) {l : List Known} (p : List.Forall₂ Locks b.items l) : Follows c b { b with items := l } :=
  change T (by have := T.apart.1; simp only [Board.ids] at this ⊢; exact locks_ids p ▸ this)
    (fun h m => by
      obtain ⟨k, mk, rfl | ⟨-, rfl⟩⟩ := locks_back p h m
      · exact ⟨_, mk, rfl, rfl, rfl, fun _ x => x⟩
      · exact ⟨k, mk, rfl, rfl, rfl, by simp⟩)
    (List.Subperm.refl _) (fun h m a _ s => locks_keep p h m (by simp [s])) T.nonces.2
    (fun w hw => ⟨w, hw, rfl, fun h m s => locks_keep p h m (by simp [s])⟩) fun _ e => e

theorem shed_spec (T : Tracked c b) (hw : b.work = none) (n : ℕ) : Tracked c (b.shed c n) := by
  unfold Board.shed
  dsimp only
  split
  swap
  · exact T
  rename_i h
  obtain ⟨h1, h2, h3, -⟩ := h
  exact ⟨⟨T.apart.1.sublist ((List.take_sublist ..).map _), T.apart.2⟩, by simp [Board.pending, Board.flights, h1, h2, h3],
    ⟨fun x m => T.nonces.1 x (List.mem_of_mem_take m), T.nonces.2⟩, by simp [hw], fun e he x m => T.ended e he x (List.mem_of_mem_take m)⟩

theorem shed_ids (n : ℕ) : (b.shed c n).ids ⊆ b.ids := by
  unfold Board.shed
  dsimp only
  split
  exacts [List.map_subset _ (List.take_subset ..), fun _ m => m]

theorem request_spec (T : Tracked c b) (n : ℕ) : let r := carry (1 + c.group.profile.stages.val) b.cleared.items n
    Follows c b { b.cleared with items := r.1 } ∧
    ∀ w : coordinator.Work, named w.order = r.2.2 → Follows c b { b.cleared with items := r.1, work := some w } := by
  intro r
  have C := (cleared_spec T).1
  obtain ⟨d, p, y⟩ := carry_spec (1 + c.group.profile.stages.val) b.cleared.items n C.1.apart.1
  have F := Follows.trans C (locks_spec C.1 p)
  refine ⟨F, fun w e => ⟨⟨F.1.apart, F.1.finds, F.1.nonces, fun v hv => ?_, F.1.ended⟩, F.2⟩⟩
  cases hv
  refine ⟨fun a m => (y a (e ▸ m)).1, by rw [carried, e]; exact d, fun x m => ?_⟩
  obtain ⟨a, ma, i⟩ := mem_carriedAt.1 m
  exact ((y a (e ▸ ma)).2 _ _ i).2

theorem ask_spec (T : Tracked c b) : Follows c b (b.ask c).2 :=
  fewer T rfl (List.Subperm.refl _) T.nonces.2 (fun w h => ⟨w, h, rfl⟩) (by simp [Board.ask])

theorem discard_spec : Follows c b b.discard :=
  ⟨⟨by simp [Board.discard, Board.ids, Board.pending, Board.flights], by simp [Board.discard, Board.pending, Board.flights],
    by simp [Board.discard, Board.flights], by simp [Board.discard], by simp [Board.discard]⟩, by simp [Board.discard, Board.ids]⟩

theorem closeIf_spec (T : Tracked c b) (o : Option Live) (h : ∀ f ∈ o, ∀ a ∈ b.pending, a.1.key ≠ f.of.key) :
    Follows c b (b.closeIf o) ∧ (b.closeIf o).pending = b.pending ∧ (b.closeIf o).work = b.work ∧ (b.closeIf o).ended = b.ended := by
  cases o with
  | none => exact ⟨refl T, rfl, rfl, rfl⟩
  | some f => exact ⟨close T f (h f rfl), rfl, rfl, rfl⟩

theorem filter_sublist (o : Option Live) (p : Live → Bool) : (o.filter p).toList.Sublist o.toList := by
  cases o with
  | none => simp
  | some f => simp only [Option.filter]; split <;> simp

theorem takeBack_spec (T : Tracked c b) (g : Bytes) (names : List Ident) (e : b.ended = some (g, names)) (hw : b.work = none) :
    Follows c b (({ b with ended := none } : Board).takeBack g names) ∧ (({ b with ended := none } : Board).takeBack g names).work = none := by
  unfold Board.takeBack
  dsimp only
  obtain ⟨b₁, h₁⟩ : ∃ b₁, ({ b with
    ready := b.ready.filter (·.key.1 ≠ g), current := b.current.filter (·.of.key.1 ≠ g), ahead := b.ahead.filter (·.of.key.1 ≠ g) } : Board) = b₁ :=
    ⟨_, rfl⟩
  have fl : b₁.flights.Sublist b.flights := by subst h₁; exact (filter_sublist _ _).append (filter_sublist _ _)
  have F₁ : Follows c b b₁ := fewer T (by subst h₁; rfl) (by
      refine List.Sublist.subperm (List.Sublist.append ?_ (fl.map _))
      subst h₁; exact List.filter_sublist.map _) (fun f m => T.nonces.2 f (fl.subset m)) (by subst h₁; exact fun w h => ⟨w, h, rfl⟩)
    (by subst h₁; exact fun _ h => h)
  have other : ∀ a ∈ b₁.pending, a.1.key.1 ≠ g := by
    subst h₁
    intro a m
    rcases mem_pending.1 m with ⟨u, -⟩ | ⟨f, u, rfl⟩
    · simpa using (List.mem_filter.1 u).2
    · simp only [Board.flights, List.mem_append, Option.mem_toList, Option.filter_eq_some_iff] at u
      rcases u with u | u <;> simpa using u.2
  have mine : ∀ o : Option Live, ∀ f ∈ o.filter (·.of.key.1 = g), ∀ a ∈ b₁.pending, a.1.key ≠ f.of.key := fun o f m a ma i =>
    other a ma (by rw [i]; simpa using (Option.filter_eq_some_iff.1 m).2)
  obtain ⟨F₂, p₂, w₂, e₂⟩ := closeIf_spec F₁.1 _ (mine b.ahead)
  obtain ⟨F₃, p₃, w₃, e₃⟩ := closeIf_spec F₂.1 _ (p₂ ▸ mine b.current)
  generalize h₃ : (b₁.closeIf (b.ahead.filter (·.of.key.1 = g))).closeIf (b.current.filter (·.of.key.1 = g)) = b₃ at F₃ p₃ w₃ e₃
  have same : (({ b₁ with ended := none } : Board).closeIf (b.ahead.filter (·.of.key.1 = g))).closeIf (b.current.filter (·.of.key.1 = g)) =
      { b₃ with ended := none } := by
    subst h₃
    cases b.ahead.filter (·.of.key.1 = g) <;> cases b.current.filter (·.of.key.1 = g) <;> rfl
  have w : b₃.work = none := by rw [w₃, w₂, ← h₁]; exact hw
  have en : b₃.ended = some (g, names) := by rw [e₃, e₂, ← h₁]; exact e
  obtain ⟨l, d, q, nd, m⟩ := drops_spec names (({ b₃ with ended := none } : Board).listUnknown names) F₃.1.apart.1
  subst h₁
  rw [same, q]
  refine ⟨Follows.trans F₁ (Follows.trans F₂ (Follows.trans F₃ (change F₃.1 nd (fun h x => ⟨h, ((m h).1 x).1, rfl, rfl, rfl, fun _ y => y⟩)
    (List.Subperm.refl _) (fun h x a ma s => (m h).2 ⟨x, fun i => other a (p₂ ▸ p₃ ▸ ma) (F₃.1.ended _ en h x i _ s)⟩) F₃.1.nonces.2
    (fun v hv => ?_) (by simp [Board.listUnknown])))), w⟩
  rw [show _ = none from w] at hv; cases hv

theorem fail_spec (T : Tracked c b) : Follows c b b.fail := by
  unfold Board.fail
  have F : Follows c b { b.unapprove with work := none } := fewer T rfl (List.Subperm.refl _) T.nonces.2 (by simp) fun _ h => h
  dsimp only
  generalize h : b.ended.elim _ _ = b'
  have G : Follows c b b' ∧ b'.work = none := by
    subst h
    cases e : b.ended with
    | none => exact ⟨fewer T rfl (List.Subperm.refl _) T.nonces.2 (by simp) (by simp), rfl⟩
    | some x => exact ⟨via _ (takeBack_spec F.1 x.1 x.2 e rfl).1 rfl, (takeBack_spec F.1 x.1 x.2 e rfl).2⟩
  obtain ⟨l, d, q, nd, back, keep⟩ := sweep_spec b'.items.length 0 b' G.1.1.apart.1
  rw [q]
  refine Follows.trans G.1 (change G.1.1 nd (fun h x => ⟨h, back h x, rfl, rfl, rfl, fun _ y => y⟩) (List.Subperm.refl _)
    (fun h x a _ s => keep h x (by simp [s])) G.1.1.nonces.2 (fun v hv => ?_) fun _ y => y)
  rw [show _ = none from G.2] at hv; cases hv

end Refine.NunatakCores.Proof.Armed
