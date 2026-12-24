import Refine.Serac.Proof.Armed.Base
/-! # The steps of signing keep a board tracked -/
noncomputable section
namespace Refine.Serac.Proof.Armed
open Aeneas Aeneas.Std Rust serac Classical
open serac.coordinator (Coordinator Want)
open Refine.NunatakCores (Ident Stand Due out)
open Refine.NunatakCores.Proof.Armed (out_perm nodup_parts place_inj places_inj)
open Common (Bytes)

variable {c : Coordinator} {b : Board}

theorem mem_flights {x : Live} : x ∈ b.flights ↔ b.current = some x ∨ b.ahead = some x := by simp [Board.flights]
theorem mem_pending {a : Due × ℕ} : a ∈ b.pending ↔ (a.1 ∈ b.ready ∧ a.2 = 0) ∨ ∃ x ∈ b.flights, a = (x.of, x.sent) := by
  obtain ⟨x, y⟩ := a
  simp [Board.pending, eq_comm]

/-- The current attempt is taken out, and no other attempt has its key. -/
theorem takeCurrent {x : Live} (T : Tracked c b) (e : b.current = some x) :
    Goes c b { b with current := none } ∧ ∀ a ∈ ({ b with current := none } : Board).pending, a.1.key ≠ x.of.key := by
  have p : b.pending.Perm ((x.of, x.sent) :: ({ b with current := none } : Board).pending) := by
    simp only [Board.pending, Board.flights, e, Option.toList_some, Option.toList_none, List.nil_append, List.singleton_append, List.map_cons]
    exact List.perm_middle
  refine ⟨fewer T rfl rfl ((List.sublist_cons_self _ _).subperm.trans p.symm.subperm) ((loaded T).sub fun g m => ?_) fun w h => ⟨w, h, rfl⟩,
    fun a m i => ?_⟩
  · simp only [mem_flights] at m ⊢; exact .inr (by simpa using m)
  · have := (p.map (·.1.key)).nodup_iff.1 T.apart.2.2
    simp only [List.map_cons, List.nodup_cons] at this
    exact this.1 (i ▸ List.mem_map_of_mem m)

theorem takeAheadOut {x : Live} (T : Tracked c b) (e : b.ahead = some x) :
    Goes c b { b with ahead := none } ∧ ∀ a ∈ ({ b with ahead := none } : Board).pending, a.1.key ≠ x.of.key := by
  have p : b.pending.Perm ((x.of, x.sent) :: ({ b with ahead := none } : Board).pending) := by
    simp only [Board.pending, Board.flights, e, Option.toList_some, Option.toList_none, List.append_nil, List.map_append, List.map_cons, List.map_nil,
      ← List.append_assoc]
    exact List.perm_append_singleton _ _
  refine ⟨fewer T rfl rfl ((List.sublist_cons_self _ _).subperm.trans p.symm.subperm) ((loaded T).sub fun g m => ?_) fun w h => ⟨w, h, rfl⟩,
    fun a m i => ?_⟩
  · simp only [mem_flights] at m ⊢; exact .inl (by simpa using m)
  · have := (p.map (·.1.key)).nodup_iff.1 T.apart.2.2
    simp only [List.map_cons, List.nodup_cons] at this
    exact this.1 (i ▸ List.mem_map_of_mem m)

theorem closeAhead (T : Tracked c b) : Goes c b (({ b with ahead := none } : Board).closeIf b.ahead) := by
  cases e : b.ahead with
  | none => exact unread T ⟨rfl, rfl, rfl, rfl, e.symm, rfl⟩
  | some x => exact Goes.trans (takeAheadOut T e).1 (close (takeAheadOut T e).1.1 x (takeAheadOut T e).2)

theorem closeCurrent (T : Tracked c b) : Goes c b (({ b with current := none } : Board).closeIf b.current) := by
  cases e : b.current with
  | none => exact unread T ⟨rfl, rfl, rfl, e.symm, rfl, rfl⟩
  | some x => exact Goes.trans (takeCurrent T e).1 (close (takeCurrent T e).1.1 x (takeCurrent T e).2)

theorem closeFlights (T : Tracked c b) : Goes c b b.closeFlights := by
  have x := closeCurrent T
  refine Goes.trans x (Goes.trans (closeAhead x.1) (unread (closeAhead x.1).1 ?_))
  unfold Board.closeFlights Board.closeIf Board.cutIf
  cases b.current <;> cases b.ahead <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- What start gives: nothing, or the last ready attempt in flight. -/
theorem start_cases (M : Bytes × Bytes) (m : List Bytes) : ((b.start c M m).1 = none ∧ (b.start c M m).2.1 = b) ∨
    ∃ x, (b.start c M m).1 = some x ∧ x.sent = 0 ∧ b.ready = b.ready.dropLast ++ [x.of] ∧
      ∃ n, (b.start c M m).2.1 = { b with ready := b.ready.dropLast, counts := n } := by
  unfold Board.start
  split
  · exact .inl ⟨rfl, rfl⟩
  · rename_i a e
    exact .inr ⟨_, rfl, rfl, (List.dropLast_append_getLast? a e).symm, _, rfl⟩

theorem loaded_new (hn : 1 ≤ stages c.group.profile) {l : List Live} {x : Live} (s : x.sent = 0) (h : Loaded c l) {l' : List Live}
    (sub : ∀ y ∈ l', y = x ∨ y ∈ l) : Loaded c l' := fun k y m => by
  rcases sub y m with rfl | m
  · exact ⟨fun _ => by omega, fun _ => by omega⟩
  · exact h k y m

theorem opens_spec (hn : 1 ≤ stages c.group.profile) (T : Tracked c b) (e : b.current = none) (M : Bytes × Bytes) : Goes c b (b.opens c M).2 := by
  unfold Board.opens
  split
  · split
    exacts [refl T, unread T]
  dsimp only
  rcases start_cases (c := c) (b := (b.closed c).2) M (b.closed c).1 with ⟨x, y⟩ | ⟨f, x, s, r, n, y⟩
  · rw [x, y]; exact unread T ⟨rfl, rfl, rfl, e.symm, rfl, rfl⟩
  · rw [x, y]
    refine fewer T rfl rfl (List.Perm.subperm ?_) (loaded_new hn s (loaded T) fun g h => ?_) fun w h => ⟨w, h, rfl⟩
    · simp only [Board.pending, Board.flights, Board.closed, Board.tried, e] at r ⊢
      conv_rhs => rw [r]
      simp [s]
    · simp only [mem_flights] at h ⊢
      rcases h with h | h
      · exact .inl (Option.some.inj h).symm
      · exact .inr (.inr h)

theorem look_spec (hn : 1 ≤ stages c.group.profile) {o : Option Live} (T : Tracked c { b with current := o }) (M : Bytes × Bytes) (m : List Bytes) :
    Tracked c { (b.look c M m).1 with current := o } := by
  unfold Board.look
  split
  · rename_i h
    rcases start_cases (c := c) (b := b) M m with ⟨x, y⟩ | ⟨f, x, s, r, n, y⟩
    · simp only [x, y]; exact still T ⟨rfl, rfl, rfl, rfl, h.2.symm, rfl⟩
    · simp only [x, y]
      refine fewer' T rfl rfl (List.Perm.subperm ?_) (loaded_new hn s (loaded T) fun g i => ?_) fun w h => ⟨w, h, rfl⟩
      · simp only [Board.pending, Board.flights, h.2]
        conv_rhs => rw [r]
        simp only [Option.toList_some, Option.toList_none, List.append_nil, List.map_append, List.map_cons, List.map_nil, s, List.append_assoc]
        exact List.perm_append_comm.append_left _
      · simp only [mem_flights] at i ⊢
        rcases i with i | i
        · exact .inr (.inl i)
        · exact .inl (Option.some.inj i).symm
  · exact T

theorem look_frame (M : Bytes × Bytes) (m : List Bytes) :
    (b.look c M m).1.items = b.items ∧ (b.look c M m).1.pools = b.pools ∧ (b.look c M m).1.spent = b.spent := by
  unfold Board.look
  split
  · rcases start_cases (c := c) (b := b) M m with ⟨x, y⟩ | ⟨f, x, s, r, n, y⟩ <;> simp only [y, and_self]
  · exact ⟨rfl, rfl, rfl⟩

theorem kitsOf_cut (l r : List Stock) (s : Stock) : kitsOf (l ++ s :: r) = kitsOf l ++ (s.free.map (s.id, ·.1) ++ kitsOf r) := by simp [kitsOf]

/-- The kit that an attempt draws. -/
theorem nameKit_spec (hn : b.kits.Nodup) (x : Live) (m : List Bytes) (h : b.source x ≠ none) : ∃ P n s κ m',
    b.nameKit x m = ({ b with pools := P, lastKit := some (s.id, κ.1), counts := n }, { x with d := withKit x.d (s.id, κ.1), pool := s.id, kit := κ.2 }, m') ∧
    Less P b.pools ∧ s ∈ b.pools ∧ κ ∈ s.free ∧ (s.id, κ.1) ∉ kitsOf P ∧ ∀ h ∈ itemOf b.items x.of.names[0]!, ∀ g ∈ h.pool, s.id = g := by
  obtain ⟨i, e⟩ := Option.ne_none_iff_exists'.1 h
  obtain ⟨k, ek, es⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨s, hs, ne, names⟩ := lastOf_some es
  obtain ⟨F, κ, eF⟩ := (List.eq_nil_or_concat s.free).resolve_left ne
  rw [List.concat_eq_append] at eF
  obtain ⟨hi, es'⟩ := List.getElem?_eq_some_iff.1 hs
  have cut : b.pools = b.pools.take i ++ s :: b.pools.drop (i + 1) := by rw [← es', List.getElem_cons_drop, List.take_append_drop]
  have cut' : b.pools.set i { s with free := s.free.dropLast } = b.pools.take i ++ { s with free := F } :: b.pools.drop (i + 1) := by
    rw [List.set_eq_take_append_cons_drop, if_pos hi, eF, List.dropLast_concat]
  refine ⟨_, _, s, κ, _, by simp only [Board.nameKit, e, hs, Option.bind_some, eF, List.getLast?_concat, Option.map_some, Option.getD_some]; rfl,
    ⟨?_, fun s' m => ?_⟩, List.mem_of_getElem? hs, by simp [eF], ?_, fun h mh g mg => ?_⟩
  · rw [← eF, cut', kitsOf_cut]
    conv_rhs => rw [cut, kitsOf_cut, eF]
    exact (List.Sublist.refl _).append (((List.sublist_append_left _ _).map _).append (.refl _))
  · rcases List.mem_or_eq_of_mem_set m with m | rfl
    · exact ⟨s', m, rfl, fun _ x => x⟩
    · exact ⟨s, List.mem_of_getElem? hs, rfl, by simp [eF]⟩
  · have : (kitsOf b.pools).Nodup := hn
    rw [cut, kitsOf_cut, eF] at this
    rw [← eF, cut', kitsOf_cut]
    have p : (kitsOf (b.pools.take i) ++ ((F ++ [κ]).map (s.id, ·.1) ++ kitsOf (b.pools.drop (i + 1)))).Perm
        ((s.id, κ.1) :: (kitsOf (b.pools.take i) ++ (F.map (s.id, ·.1) ++ kitsOf (b.pools.drop (i + 1))))) := by
      simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc, List.singleton_append]
      exact (List.perm_middle.append_left _).trans List.perm_middle
    exact (List.nodup_cons.1 (p.nodup_iff.1 this)).1
  · rw [ek] at mh
    cases mh
    exact (names g mg).symm
theorem nameKit_none {x : Live} (h : b.source x = none) (m : List Bytes) : b.nameKit x m = (b, x, m) := by simp [Board.nameKit, h]

/-- The attempt in flight goes one step on, and at most the item of this step leaves. -/
theorem step_spec {x x' : Live} {b' : Board} (T : Tracked c { b with current := some x }) (of : x'.of = x.of) (sent : x'.sent = x.sent + 1)
    (nd : b'.ids.Nodup) (back : ∀ h ∈ b'.items, h ∈ b.items)
    (keep : ∀ h ∈ b.items, h.state ≠ .bound x.of.key ∨ h.part ≠ (x.sent + 1) % (stages c.group.profile + 1) → h ∈ b'.items)
    (pools : Less b'.pools b.pools) (e : b'.ready = b.ready ∧ b'.current = some x' ∧ b'.ahead = b.ahead ∧ b'.work = b.work)
    (load : Loaded c [x']) : Goes c b b' := by
  obtain ⟨e1, e2, e3, e4⟩ := e
  have fp : (x.of, x.sent) ∈ ({ b with current := some x } : Board).pending := mem_pending.2 (.inr ⟨x, by simp [Board.flights], rfl⟩)
  have keys := (takeCurrent T rfl).2
  refine via { b with current := some x } (shrink T nd (.of back) pools ?_ (fun a ha i hi si => ?_) (fun k y m => ?_) fun w hw =>
    ⟨w, e4 ▸ hw, rfl, fun h m s => keep h m (.inl (by simp [s]))⟩)
  · simpa [Board.keys, Board.pending, Board.flights, e1, e2, e3, of] using T.apart.2.2
  · by_cases e : a = (x.of, x.sent + 1)
    · subst e
      obtain ⟨h, m, z⟩ := T.finds _ fp i hi (by dsimp only at si ⊢; omega)
      refine ⟨h, keep h m (.inr ?_), z⟩
      rw [z.2.1]; dsimp only at si
      split at si
      · rw [Nat.mod_eq_of_lt (by omega)]; omega
      · rw [Nat.mod_eq_of_lt (by omega)]; omega
    · have ha' : a ∈ ({ b with current := none } : Board).pending := by
        simp only [Board.pending, Board.flights, List.mem_append, List.map_append, e1, e2, e3] at ha ⊢
        simpa [e, of, sent] using ha
      obtain ⟨h, m, z⟩ := (takeCurrent T rfl).1.1.finds a ha' i hi si
      exact ⟨h, keep h m (.inl (by rw [z.2.2]; simpa using keys a ha')), z⟩
  · rcases mem_flights.1 m with m | m
    · exact load k y (by simpa [e2, eq_comm] using m)
    · exact loaded T k y (mem_flights.2 (.inr (e3 ▸ m)))

end Refine.Serac.Proof.Armed
