import Refine.NunatakCores.Proof.Armed.Base
/-! # The steps of signing keep a board tracked -/
noncomputable section
namespace Refine.NunatakCores.Proof.Armed
open Aeneas Aeneas.Std Rust nunatak_cores Classical
open nunatak_cores.coordinator (Coordinator)
open Common (Bytes)

variable {c : Coordinator} {b : Board}

theorem mem_pending {a : Due × ℕ} : a ∈ b.pending ↔ (a.1 ∈ b.ready ∧ a.2 = 0) ∨ ∃ f ∈ b.flights, a = (f.of, f.sent) := by
  obtain ⟨x, y⟩ := a
  simp [Board.pending, eq_comm]

/-- The current attempt is taken out, and no other attempt has its key. -/
theorem takeCurrent {f : Live} (T : Tracked c b) (e : b.current = some f) :
    Follows c b { b with current := none } ∧ ∀ a ∈ ({ b with current := none } : Board).pending, a.1.key ≠ f.of.key := by
  have p : b.pending.Perm ((f.of, f.sent) :: ({ b with current := none } : Board).pending) := by
    simp only [Board.pending, Board.flights, e, Option.toList_some, Option.toList_none, List.nil_append, List.singleton_append, List.map_cons]
    exact List.perm_middle
  refine ⟨fewer T rfl ((List.sublist_cons_self _ _).subperm.trans p.symm.subperm) (fun g m => T.nonces.2 g ?_) (fun w h => ⟨w, h, rfl⟩) fun _ h => h,
    fun a m i => ?_⟩
  · simp only [Board.flights, List.mem_append] at m ⊢; simp at m; exact .inr (by simpa using m)
  · have := (p.map (·.1.key)).nodup_iff.1 T.apart.2
    simp only [List.map_cons, List.nodup_cons] at this
    exact this.1 (i ▸ List.mem_map_of_mem m)

theorem takeAheadOut {f : Live} (T : Tracked c b) (e : b.ahead = some f) :
    Follows c b { b with ahead := none } ∧ ∀ a ∈ ({ b with ahead := none } : Board).pending, a.1.key ≠ f.of.key := by
  have p : b.pending.Perm ((f.of, f.sent) :: ({ b with ahead := none } : Board).pending) := by
    simp only [Board.pending, Board.flights, e, Option.toList_some, Option.toList_none, List.append_nil, List.map_append, List.map_cons, List.map_nil,
      ← List.append_assoc]
    exact List.perm_append_singleton _ _
  refine ⟨fewer T rfl ((List.sublist_cons_self _ _).subperm.trans p.symm.subperm) (fun g m => T.nonces.2 g ?_) (fun w h => ⟨w, h, rfl⟩) fun _ h => h,
    fun a m i => ?_⟩
  · simp only [Board.flights, List.mem_append] at m ⊢; simp at m; exact .inl (by simpa using m)
  · have := (p.map (·.1.key)).nodup_iff.1 T.apart.2
    simp only [List.map_cons, List.nodup_cons] at this
    exact this.1 (i ▸ List.mem_map_of_mem m)

theorem dropCurrent (T : Tracked c b) : Follows c b { b with current := none } := by
  cases e : b.current with
  | none => exact unread T rfl rfl e.symm rfl rfl rfl
  | some f => exact (takeCurrent T e).1

theorem closeAhead (T : Tracked c b) : Follows c b (({ b with ahead := none } : Board).closeIf b.ahead) := by
  cases e : b.ahead with
  | none => exact unread T rfl rfl rfl e.symm rfl rfl
  | some f => exact Follows.trans (takeAheadOut T e).1 (close (takeAheadOut T e).1.1 f (takeAheadOut T e).2)

theorem closeCurrent (T : Tracked c b) : Follows c b (({ b with current := none } : Board).closeIf b.current) := by
  cases e : b.current with
  | none => exact unread T rfl rfl e.symm rfl rfl rfl
  | some f => exact Follows.trans (takeCurrent T e).1 (close (takeCurrent T e).1.1 f (takeCurrent T e).2)

theorem closeFlights (T : Tracked c b) : Follows c b b.closeFlights := by
  have x := closeCurrent T
  refine Follows.trans x (Follows.trans (closeAhead x.1) (unread (closeAhead x.1).1 ?_ ?_ ?_ ?_ ?_ ?_)) <;>
    (unfold Board.closeFlights Board.closeIf; cases b.current <;> cases b.ahead <;> rfl)

/-- What start gives: nothing, or the last ready attempt in flight. -/
theorem start_cases (mu : Bytes) (m : List Bytes) : ((b.start c mu m).1 = none ∧ (b.start c mu m).2.1 = b) ∨
    ∃ f, (b.start c mu m).1 = some f ∧ f.sent = 0 ∧ b.ready = (b.start c mu m).2.1.ready ++ [f.of] ∧
      ∃ n, (b.start c mu m).2.1 = { b with ready := b.ready.dropLast, macs := [], counts := n } := by
  unfold Board.start
  split
  · exact .inl ⟨rfl, rfl⟩
  · rename_i a e
    have := (Option.filter_eq_some_iff.1 e).1
    exact .inr ⟨_, rfl, rfl, (List.dropLast_append_getLast? a this).symm, _, rfl⟩

theorem startCurrent (T : Tracked c b) (e : b.current = none) (mu : Bytes) (m : List Bytes) :
    Follows c b { (b.start c mu m).2.1 with current := (b.start c mu m).1 } := by
  rcases start_cases (c := c) (b := b) mu m with ⟨x, y⟩ | ⟨f, x, s, r, n, y⟩
  · rw [x, y]; exact unread T rfl rfl e.symm rfl rfl rfl
  · rw [x]; rw [y] at r ⊢
    refine fewer T rfl (List.Perm.subperm ?_) (fun g h => ?_) (fun w h => ⟨w, h, rfl⟩) fun _ h => h
    · simp only [Board.pending, Board.flights, e] at r ⊢
      rw [r]; simp [s]
    · simp only [Board.flights, Option.toList_some, List.singleton_append, List.mem_cons] at h
      rcases h with rfl | h
      · omega
      · exact T.nonces.2 g (by simp only [Board.flights, List.mem_append]; exact .inr h)

theorem look_spec {o : Option Live} (T : Tracked c { b with current := o }) (mu : Bytes) (m : List Bytes) :
    Follows c b { (b.look c mu m).2 with current := o } := by
  unfold Board.look
  split
  · rename_i h
    rcases start_cases (c := c) (b := b) mu m with ⟨x, y⟩ | ⟨f, x, s, r, n, y⟩
    · simp only [x, y]; exact ⟨still T rfl rfl rfl h.2.symm rfl rfl, fun _ m => m⟩
    · simp only [x]; rw [y] at r ⊢
      refine ⟨fewer' T rfl (List.Perm.subperm ?_) (fun g i => ?_) (fun w h => ⟨w, h, rfl⟩) fun _ h => h, fun _ m => m⟩
      · simp only [Board.pending, Board.flights, h.2] at r ⊢
        rw [r]; simp only [List.dropLast_concat, Option.toList_some, Option.toList_none, List.append_nil, List.map_append, List.map_cons,
          List.map_nil, s, List.append_assoc]
        exact List.perm_append_comm.append_left _
      · simp only [Board.flights, Option.toList_some, List.mem_append, List.mem_singleton] at i
        rcases i with i | rfl
        · exact T.nonces.2 g (by simp only [Board.flights, List.mem_append]; exact .inl i)
        · omega
  · exact ⟨T, fun _ m => m⟩

theorem look_frame (mu : Bytes) (m : List Bytes) : (b.look c mu m).2.items = b.items ∧ (b.look c mu m).2.spent = b.spent := by
  unfold Board.look
  split
  · rcases start_cases (c := c) (b := b) mu m with ⟨x, y⟩ | ⟨f, x, s, r, n, y⟩ <;> simp only [y, and_self]
  · exact ⟨rfl, rfl⟩

/-- The item of the next step is taken out. -/
theorem spendNext {f : Live} (T : Tracked c { b with current := some f }) (hs : f.sent ≤ c.group.profile.stages.val) :
    let x := f.of.names[(f.sent + 1) % (c.group.profile.stages.val + 1)]!
    let r := b.spend x f.g
    x ∈ b.ids ∧ x ∉ r.1.ids ∧ r.1.spent = b.spent ++ [x] ∧
      Follows c b { r.1 with current := some { f with sent := f.sent + 1, common := [], g := r.2 } } := by
  intro x r
  set n := c.group.profile.stages.val with hn
  have fp : (f.of, f.sent) ∈ ({ b with current := some f } : Board).pending := mem_pending.2 (.inr ⟨f, by simp [Board.flights], rfl⟩)
  have lt : (f.sent + 1) % (n + 1) ≤ n := Nat.le_of_lt_succ (Nat.mod_lt _ (by omega))
  have md : (f.sent + 1) % (n + 1) = if f.sent = n then 0 else f.sent + 1 := by
    split
    · rename_i e; rw [e, Nat.mod_self]
    · exact Nat.mod_eq_of_lt (by omega)
  obtain ⟨k, mk, ik, pk, sk⟩ := T.finds _ fp _ lt (by rw [md]; dsimp only; by_cases e : f.sent = n <;> simp only [e, if_true, if_false, Nat.succ_ne_zero] <;> omega)
  obtain ⟨l, s, g, e, ⟨nd, w⟩, y⟩ := spend_spec b T.apart.1 x f.g
  obtain ⟨rfl, rfl⟩ := y k mk ik
  have e' : r = _ := e
  rw [e']
  have other : ∀ h ∈ b.items, h.part ≠ k.part ∨ h.state ≠ k.state → h ∈ l := fun h m d => (w h).2 ⟨m, fun i => by
    have := same_of_id T.apart.1 m mk (i.trans ik.symm)
    subst this; simp at d⟩
  have keys := (takeCurrent T rfl).2
  refine ⟨List.mem_map.2 ⟨k, mk, ik⟩, fun m => ?_, rfl, ⟨⟨nd, ?_⟩, fun a ha i hi si => ?_, ⟨fun h m => T.nonces.1 h ((w h).1 m).1, fun f' m s => ?_⟩,
    fun v hv => ?_, fun z hz h m => T.ended z hz h ((w h).1 m).1⟩, fun z m => ?_⟩
  · obtain ⟨h, m', i⟩ := List.mem_map.1 m
    exact ((w h).1 m').2 i
  · simpa [Board.pending, Board.flights] using T.apart.2
  · by_cases e : a = (f.of, f.sent + 1)
    · subst e
      obtain ⟨h, m, z⟩ := T.finds _ fp i hi (by dsimp only at si ⊢; omega)
      refine ⟨h, other h m (.inl ?_), z⟩
      rw [z.2.1, pk, md]; dsimp only at si
      split at si <;> split <;> omega
    · have ha' : a ∈ ({ b with current := none } : Board).pending := by
        simp only [Board.pending, Board.flights, List.mem_append, List.map_append] at ha ⊢
        simpa [e] using ha
      obtain ⟨h, m, z⟩ := (takeCurrent T rfl).1.1.finds a ha' i hi si
      exact ⟨h, other h m (.inr (by rw [z.2.2, sk]; simpa using keys a ha')), z⟩
  · simp only [Board.flights, Option.toList_some, List.singleton_append, List.mem_cons] at m
    rcases m with rfl | m
    · dsimp only at s ⊢
      exact T.nonces.1 k mk (by rw [pk, md, if_pos (by omega)])
    · exact T.nonces.2 f' (by simp only [Board.flights, List.mem_append]; exact .inr m) s
  · obtain ⟨p, q, u⟩ := T.work v hv
    refine ⟨p, q, fun z hz => ?_⟩
    obtain ⟨h, m, t⟩ := u z hz
    exact ⟨h, other h m (.inr (by rw [t.2.2, sk]; simp)), t⟩
  · obtain ⟨h, m', rfl⟩ := List.mem_map.1 m
    exact List.mem_map_of_mem ((w h).1 m').1

theorem advance_spec {f : Live} (T : Tracked c { b with current := some f }) (mu : Bytes) : Follows c b (b.advance c mu f).2 ∧
    (f.sent ≤ c.group.profile.stages.val → let x := f.of.names[(f.sent + 1) % (c.group.profile.stages.val + 1)]!
      x ∈ b.ids ∧ x ∉ (b.advance c mu f).2.ids ∧ (b.advance c mu f).2.spent = b.spent ++ [x]) := by
  unfold Board.advance Board.closed
  dsimp only
  split
  · rename_i h
    generalize hb : ({ b with closing := _, due := false, counts := _ } : Board) = b'
    have T' : Tracked c { b' with current := some f } := by subst hb; exact still T rfl rfl rfl rfl rfl rfl
    obtain ⟨x, y, z, F⟩ := spendNext T' (by omega)
    have i : b'.ids = b.ids := by rw [← hb]; rfl
    have s : b'.spent = b.spent := by rw [← hb]
    refine ⟨⟨(look_spec F.1 _ _).1, fun a m => i ▸ F.2 ((look_spec F.1 _ _).2 m)⟩, fun _ => ⟨i ▸ x, ?_, ?_⟩⟩
    · simp only [Board.ids, look_frame]; exact y
    · simp only [look_frame]; rw [← s]; exact z
  · rename_i h
    refine ⟨⟨⟨⟨T.apart.1, by simpa [Board.pending, Board.flights] using T.apart.2⟩, fun a ha i hi si => ?_, ⟨T.nonces.1, fun f' m s => ?_⟩,
      T.work, T.ended⟩, fun _ m => m⟩, fun _ => by omega⟩
    · by_cases e : a = (f.of, f.sent + 1)
      · subst e; dsimp only at si; split at si <;> omega
      · refine (takeCurrent T rfl).1.1.finds a ?_ i hi si
        simp only [Board.pending, Board.flights, List.mem_append, List.map_append] at ha ⊢
        simpa [e] using ha
    · simp only [Board.flights, Option.toList_some, List.singleton_append, List.mem_cons] at m
      rcases m with rfl | m
      · exact T.nonces.2 f (by simp [Board.flights]) (by omega)
      · exact T.nonces.2 f' (by simp only [Board.flights, List.mem_append]; exact .inr m) s

theorem goOn_spec (T : Tracked c b) : Follows c b (b.goOn c).2 := by
  unfold Board.goOn
  split
  · exact refl T
  · rename_i mu f _ e
    exact via _ (advance_spec (b := { b with current := none }) (still T rfl rfl e.symm rfl rfl rfl) mu).1 rfl
  · rename_i mu f _ e e'
    refine via _ (advance_spec (b := { b with ahead := none }) (fewer' T rfl ?_ (fun g m => T.nonces.2 g ?_) (fun w h => ⟨w, h, rfl⟩) fun _ h => h) mu).1 rfl
    · simp [Board.pending, Board.flights, e, e', List.Subperm.refl]
    · simpa [Board.flights, e, e'] using m
  · rename_i mu _ e e'
    unfold Board.opens
    dsimp only
    split
    · exact refl T
    · split
      · exact refl T
      · exact via _ (startCurrent (b := (b.closed c).2) (still T rfl rfl rfl rfl rfl rfl) e _ _) rfl

theorem resume_spec (T : Tracked c b) : Follows c b (b.resume c).2 := by
  unfold Board.resume
  split
  · have x := closeFlights T
    exact Follows.trans x (via _ (goOn_spec (still x.1 rfl rfl rfl rfl rfl rfl)) rfl)
  · exact goOn_spec T

theorem begin_spec (T : Tracked c b) (ctx M : Bytes) : Follows c b (b.begin c ctx M).2 := by
  unfold Board.begin
  split
  · exact refl T
  · have x := closeFlights T
    exact Follows.trans x (via _ (goOn_spec (still x.1 rfl rfl rfl rfl rfl rfl)) rfl)

theorem approve_spec (T : Tracked c b) (answers : List Bytes) : Follows c b (b.approve c answers).2 := by
  unfold Board.approve
  dsimp only
  split
  · exact via _ (resume_spec (still T rfl rfl rfl rfl rfl rfl)) rfl
  · exact refl T

theorem add_frame {g : key.Group} {f f' : Live} {answers : List Bytes} {i : ℕ} {p : Bool} (h : f.add g answers i = .ok (f', p)) :
    f'.of = f.of ∧ f'.sent = f.sent ∧ f'.g = f.g := by
  unfold Live.add at h
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at h
  repeat' split at h
  all_goals first | (cases h; done) | (cases h; exact ⟨rfl, rfl, rfl⟩)

theorem takeAhead_spec (T : Tracked c b) (answers : List Bytes) (i : ℕ) : Follows c b (b.takeAhead c answers i) ∧
    (b.takeAhead c answers i).current = b.current ∧ ∀ a ∈ (b.takeAhead c answers i).pending, a ∈ b.pending := by
  unfold Board.takeAhead
  split
  · exact ⟨refl T, rfl, fun _ m => m⟩
  · rename_i f e
    have e := (Option.filter_eq_some_iff.1 e).1
    split
    · rename_i f' h
      obtain ⟨x, y, z⟩ := add_frame h
      have p : ({ b with ahead := some f' } : Board).pending = b.pending := by simp [Board.pending, Board.flights, e, x, y]
      refine ⟨fewer T rfl (by rw [p]) (fun g m s => ?_) (fun w h => ⟨w, h, rfl⟩) fun _ h => h, rfl, fun a m => p ▸ m⟩
      simp only [Board.flights, Option.toList_some, List.mem_append, List.mem_singleton] at m
      rcases m with m | rfl
      · exact T.nonces.2 g (by simp only [Board.flights, List.mem_append]; exact .inl m) s
      · rw [z]; exact T.nonces.2 f (by simp [Board.flights, e]) (y ▸ s)
    · refine ⟨Follows.trans (takeAheadOut T e).1 (close (takeAheadOut T e).1.1 f (takeAheadOut T e).2), rfl, fun a m => ?_⟩
      simp only [Board.pending, Board.flights, Board.close, List.mem_append, List.map_append] at m ⊢
      simp only [Option.toList_none, List.map_nil, List.not_mem_nil, or_false] at m
      tauto

theorem takeAhead_current (answers : List Bytes) (i : ℕ) (o : Option Live) :
    ({ b.takeAhead c answers i with current := o } : Board) = ({ b with current := o } : Board).takeAhead c answers i := by
  unfold Board.takeAhead
  dsimp only
  split
  · rfl
  · split <;> rfl

theorem refuse_spec (T : Tracked c b) (f : Live) (h : ∀ a ∈ b.pending, a.1.key ≠ f.of.key) (e : seed_engine.Abort) : Follows c b (b.refuse f e).2 := by
  unfold Board.refuse
  have x : Follows c b (b.giveUp f) := via _ (close (b := b.listUnknown f.of.names) (still T rfl rfl rfl rfl rfl rfl) f h) rfl
  dsimp only
  split
  · exact Follows.trans x (Follows.trans (closeAhead x.1) (unread (closeAhead x.1).1 rfl rfl rfl rfl rfl rfl))
  · exact Follows.trans x (unread x.1 rfl rfl rfl rfl rfl rfl)

theorem answered_spec (T : Tracked c b) (answers : List Bytes) : Follows c b (b.answered c answers).2 := by
  unfold Board.answered
  split
  · rename_i mu f _ e
    obtain ⟨F, keys⟩ := takeCurrent T e
    dsimp only
    generalize (sentBytes c.group.profile f.sent + if b.due = true then 768 else 0) = len
    generalize (b.counts.blocks + if 0 < f.sent ∧ f.sent ≤ c.group.profile.stages.val then 1 else 0) = n₁
    generalize (b.counts.nonces + if c.group.profile.stages.val < f.sent then 1 else 0) = n₂
    split
    · exact Follows.trans F (refuse_spec F.1 f keys _)
    · split
      · split
        · exact ⟨still F.1 rfl rfl rfl rfl rfl rfl, fun _ m => m⟩
        · exact via _ (goOn_spec (still F.1 rfl rfl rfl rfl rfl rfl)) rfl
        · refine via _ (refuse_spec ?_ f ?_ _) ?_
          · exact still F.1 rfl rfl rfl rfl rfl rfl
          · exact keys
          · rfl
      · generalize hb : ({ b with current := none, counts := _ } : Board) = b'
        have T' : Tracked c b' := by subst hb; exact still F.1 rfl rfl rfl rfl rfl rfl
        have keys' : ∀ a ∈ b'.pending, a.1.key ≠ f.of.key := by subst hb; exact keys
        have i : b'.items = b.items := by subst hb; rfl
        split
        · rename_i f' passes h
          obtain ⟨x, y, z⟩ := add_frame h
          split
          · have T'' : Tracked c { b' with current := some f' } := by
              subst hb
              refine fewer' T rfl (by simp [Board.pending, Board.flights, e, x, y, List.Subperm.refl]) (fun g m s => ?_) (fun w h => ⟨w, h, rfl⟩) fun _ h => h
              simp only [Board.flights, Option.toList_some, List.singleton_append, List.mem_cons] at m
              rcases m with rfl | m
              · rw [z]; exact T.nonces.2 f (by simp [Board.flights, e]) (y ▸ s)
              · exact T.nonces.2 g (by simp only [Board.flights, List.mem_append]; exact .inr m) s
            rw [takeAhead_current]
            have A := (takeAhead_spec T'' answers (sentBytes c.group.profile f'.sent)).1
            exact via _ (Follows.trans A (goOn_spec A.1)) i
          · obtain ⟨A, -, s⟩ := takeAhead_spec T' answers (sentBytes c.group.profile f'.sent)
            have C := close A.1 f' fun a m => x ▸ keys' a (s a m)
            exact via _ (Follows.trans A (Follows.trans C (goOn_spec C.1))) i
        · exact via _ (refuse_spec T' f keys' _) i
  · exact dropCurrent T

theorem round_spec (T : Tracked c b) (answers : List Bytes) : Follows c b (b.round c answers).2 := by
  unfold Board.round
  dsimp only
  generalize b.closing.take _ = l
  have F : Follows c b (Board.answered c { b with closing := l } answers).2 :=
    via { b with closing := l } (answered_spec (b := { b with closing := l }) (still T rfl rfl rfl rfl rfl rfl) answers) rfl
  generalize Board.answered c _ _ = r at F ⊢
  split
  exacts [F, Follows.trans F (unread F.1 rfl rfl rfl rfl rfl rfl)]

end Refine.NunatakCores.Proof.Armed
