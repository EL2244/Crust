import Refine.Rime.Proof.Coordinator.Base
/-! # coordinator.rs: Begin -/
noncomputable section
namespace Rime.Tie.Coord
variable [Form]
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust rime Rime.Encoding Sess
variable {φ : Fns} {ρ : Row} {κ : Caps ρ.n} {O : Oracles φ κ}

theorem handle_of_spec (b : Slice U8) (j : U16) : coordinator.handle_of b j ⦃ r =>
    if b.val.length = 64 then ∃ a, r = .Ok a ∧ a.val = b.val else r = .Err (.Party j) ⦄ := by
  unfold coordinator.handle_of
  refine spec_bind (reader_new_spec _) fun r ⟨r0, r1⟩ => spec_bind (reader_array_spec _ r b (by omega)) ?_
  rintro ⟨x, r'⟩ ⟨e, h⟩
  have l : b.length = b.val.length := rfl
  have s : (64#usize).val = 64 := rfl
  split_ifs at h with c
  · obtain ⟨⟨a, rfl, ha⟩, h⟩ := h
    refine try_ok _ _ (spec_bind (reader_done_spec r' b) fun x hx => ?_)
    split_ifs at hx with c' <;> subst hx
    · refine try_ok _ _ ((spec_ok _).2 ?_)
      rw [if_pos (by omega)]
      exact ⟨_, rfl, by rw [ha, r0, List.drop_zero, List.take_of_length_le (by omega)]⟩
    · refine try_err _ _ ?_
      dsimp only; rw [Sess.residual, spec_ok, if_neg (by omega), e, r1]
  · rw [h.1]
    refine try_err _ _ ?_
    dsimp only; rw [Sess.residual, spec_ok, if_neg (by omega), r1]
theorem handles_of_spec (v : Slice (alloc.vec.Vec U8)) (l : Slice U16) (h : l.val.length ≤ v.val.length) :
    coordinator.handles_of v l ⦃ r => ∃ fine w, Verdict l.val.length (fun m => (v.val[m]!).val.length = 64) (fun m => .Party l.val[m]!) fine w ∧
      if fine then ∃ x, r = .Ok x ∧ Kept (fun m a => a.val = (v.val[m]!).val) l.val.length x.val else r = .Err w ⦄ := by
  unfold coordinator.handles_of coordinator.handles_of_loop
  refine spec_bind (try_loop _ _ (fun m => (v.val[m]!).val.length = 64) (fun m => .Party l.val[m]!)
    (fun i (x : alloc.vec.Vec (Array U8 64#usize)) => Kept (fun m a => a.val = (v.val[m]!).val) i x.val) _ _ (by simp [Kept]) ?_ ?_ ?_) ?_
  · intro i it it' s w hi e hs
    have hi : i.val < l.val.length := by simpa using hi
    unfold coordinator.handles_of_loop.body
    dsimp only; rw [show core.iter.range.IteratorRange.next _ it = _ from e]; simp only [bind_tc_ok, if_true]
    refine spec_bind (slice_index _ i (by omega)) fun a ha => spec_bind (slice_index _ i hi) fun j hj =>
      spec_bind (handle_of_spec _ j) fun x hx => ?_
    rw [deref_val, ha] at hx
    split_ifs at hx with c
    · obtain ⟨y, rfl, hy⟩ := hx
      exact spec_bind (alloc.vec.Vec.push_spec _ _ (by rw [hs.1]; scalar_tac)) fun s' h' => (spec_ok _).2
        (.inl ⟨c, _, rfl, h' ▸ hs.push hy⟩)
    · subst hx hj; exact (spec_ok _).2 (.inr ⟨c, _, rfl⟩)
  · intro i it it' s w e
    unfold coordinator.handles_of_loop.body
    dsimp only; rw [show core.iter.range.IteratorRange.next _ it = _ from e]; simp
  · rintro it it' ⟨s, f, w⟩ e
    unfold coordinator.handles_of_loop.body
    dsimp only; rw [show core.iter.range.IteratorRange.next _ it = _ from e]; simp
  · rintro ⟨s, f, w⟩ ⟨a, b⟩
    cases f
    · exact (spec_ok _).2 ⟨_, w, by simpa using a, by simp⟩
    · exact (spec_ok _).2 ⟨_, w, by simpa using a, by simpa using b⟩
theorem commit_requests_spec (hs : Slice (Array U8 64#usize)) (salts : Slice (Array U8 32#usize)) (tail : Slice U8)
    (ht : tail.val.length ≤ 2 ^ 20) (h : hs.val.length = salts.val.length) : coordinator.commit_requests hs salts tail ⦃ r =>
      owned r.val = List.zipWith (fun a s => bytes a.val ++ bytes s.val ++ bytes tail.val) hs.val salts.val ⦄ := by
  have := big
  unfold coordinator.commit_requests coordinator.commit_requests_loop
  refine spec_mono (push_loop _ _ (fun j x => x.val = (hs.val[j]!).val ++ (salts.val[j]!).val ++ tail.val) ?_ ?_) fun r ⟨a, b⟩ => ?_
  · intro i it it' s hi e hl
    have hi : i.val < hs.val.length := by simpa using hi
    unfold coordinator.commit_requests_loop.body
    dsimp only; rw [show core.iter.range.IteratorRange.next _ it = _ from e]; simp only [bind_tc_ok, Std.lift]
    refine spec_bind (slice_index _ i hi) fun a ha => spec_bind (slice_index _ i (by omega)) fun c hc =>
      spec_bind (pack_join_spec _ _ (by simp; omega)) fun v hv => spec_bind (pack_join_spec _ _ (by simp [hv]; omega)) fun u hu => ?_
    exact spec_bind (alloc.vec.Vec.push_spec _ _ (by scalar_tac)) fun s' h' => (spec_ok _).2 ⟨_, _, rfl, h', by simp [hu, hv, ha, hc]⟩
  · intro it it' x e
    unfold coordinator.commit_requests_loop.body
    dsimp only; rw [show core.iter.range.IteratorRange.next _ it = _ from e]; simp
  · have a : r.val.length = hs.val.length := by simpa using a
    refine List.ext_getElem (by simp [owned, a, h]) fun j h1 h2 => ?_
    have hj : j < hs.val.length := by simp at h2; omega
    have := b j (by simpa using hj)
    rw [getElem!_pos r.val j (by omega), getElem!_pos hs.val j hj, getElem!_pos salts.val j (by omega)] at this
    simp [owned, this]
theorem is_quorum_spec {row : params.Row} (hr : IsRow row ρ) (s : U16) (l : Slice U16)
    (hl : nats l.val = ((List.range 16).filter s.val.testBit).map (· + 1)) :
    coordinator.is_quorum row s l ⦃ r => r = true ↔ ∃ S : SignerSet (G φ κ), s.val = setNo S.1 ⦄ := by
  obtain ⟨t2, -, n5, -⟩ := sizes ρ hr.mem
  have key : ∀ S : SignerSet (G φ κ), s.val = setNo S.1 → AreParties l.val (listOf S.1) := fun S h => by
    rw [AreParties, hl, h, members_nums (show (G φ κ).n ≤ 16 from n5.trans (by omega))]
  unfold coordinator.is_quorum core.slice.Slice.is_empty
  simp only [bind_tc_ok]
  split_ifs with c
  · refine (spec_ok _).2 ⟨nofun, fun ⟨S, h⟩ => ?_⟩
    have := parties_len (key S h)
    have c : l.val.length = 0 := by simpa using c
    omega
  · have c : 0 < l.val.length := by simp at c; exact List.length_pos_iff.2 c
    refine spec_bind (slice_index _ _ c) fun j hj => spec_mono (quorum_spec _ _ _ _ (by rw [hr.n]; omega)) fun r h => h.trans ?_
    rw [hr.n, hr.t]
    refine ⟨fun ⟨a, b, _⟩ => ⟨⟨bitsOf ρ.n s.val, b⟩, (setNo_bitsOf a).symm⟩, fun ⟨S, e⟩ => ?_⟩
    have h0 : 0 < (listOf S.1).length := by rw [count]; omega
    have p : j.val = _ := hj ▸ party_at (key S e) h0
    refine ⟨e ▸ setNo_lt _, by rw [e, bitsOf_setNo]; exact S.2, by omega, ?_⟩
    rw [p, e, Nat.add_sub_cancel, testBit_setNo]
    exact ⟨_, mem_at h0⟩

variable {y : group.Group} {g : Group (G φ κ)}
theorem begin_any (hr : IsRow y.row ρ) (hg : dig y.gid = g.gid) (s : U16) (hds : Slice (alloc.vec.Vec U8)) (salts : Slice (Array U8 32#usize))
    (tail : SignerSet (G φ κ) → (Fin ρ.n → Dig) → Bytes) (hb : ∀ S hd (x : Slice (Array U8 64#usize)), s.val = setNo S.1 →
      x.val.map (bytes ·.val) = (listOf S.1).map (fun j => (hd j).bytes) →
      coordinator.binding y.row.bound s x ⦃ r => bytes r.val = tail S hd ∧ r.val.length ≤ 2 ^ 20 ⦄) :
    coordinator.Session.begin y s hds salts ⦃ r =>
    ((∀ S : SignerSet (G φ κ), s.val ≠ setNo S.1) → Refuses r .refused) ∧ ∀ S : SignerSet (G φ κ), s.val = setNo S.1 →
      if hds.length ≠ ρ.t ∨ salts.length ≠ ρ.t then Refuses r .refused else
      (judging (listOf S.1) hds.val fun j => (entry hds.val (listOf S.1) j).length ≠ 64).elim
        (Gives r fun z => owned z.2.val = List.zipWith (fun h s => bytes h.val ++ bytes s.val ++
            tail S fun j => fix 64 (entry hds.val (listOf S.1) j)) hds.val salts.val ∧
          IsDesk O g z.1 ⟨0, S, fun j => fix 64 (entry hds.val (listOf S.1) j), 0, 0, [], [], 0, 0, 0, fun _ => true, 0, 0⟩) (Refuses r) ⦄ := by
  obtain ⟨-, -, n5, -⟩ := sizes ρ hr.mem
  have no : Refuses (.Err .Refused : Res (coordinator.Session × alloc.vec.Vec (alloc.vec.Vec U8))) .refused := ⟨_, rfl, rfl⟩
  unfold coordinator.Session.begin
  refine spec_bind (members_spec s) fun l hl =>
    spec_bind (is_quorum_spec (φ := φ) (κ := κ) hr s _ (by rw [deref_val, hl])) fun q hq => ?_
  cases q
  · exact (spec_ok _).2 ⟨fun _ => no, fun S h => nomatch hq.2 ⟨S, h⟩⟩
  obtain ⟨S, hS⟩ := hq.1 rfl
  have hp : AreParties l.val (listOf S.1) := by rw [AreParties, hl, hS, members_nums (show (G φ κ).n ≤ 16 from n5.trans (by omega))]
  have ll := parties_len hp
  refine spec_mono (P₀ := fun r => if hds.length ≠ ρ.t ∨ salts.length ≠ ρ.t then Refuses r .refused else _) ?_ fun r h =>
    ⟨fun n => absurd hS (n S), fun S' e => by obtain rfl : S = S' := Subtype.ext (setNo_injective (hS.symm.trans e)); exact h⟩
  simp only [if_true]
  by_cases c1 : hds.length = ρ.t
  swap
  · rw [if_pos (by scalar_tac), spec_ok, if_pos (.inl c1)]; exact no
  by_cases c2 : salts.length = ρ.t
  swap
  · rw [if_neg (by scalar_tac), if_pos (by scalar_tac), spec_ok, if_pos (.inr c2)]; exact no
  rw [if_neg (by scalar_tac), if_neg (by scalar_tac)]
  simp only [if_neg (not_or.2 ⟨not_not.2 c1, not_not.2 c2⟩)]
  have c1 : hds.val.length = ρ.t := c1
  refine spec_bind (handles_of_spec hds _ (by rw [deref_val]; omega)) ?_
  rintro r ⟨fine, w, hv, h⟩
  rw [deref_val, ll] at hv h
  refine Rime.Tie.Heard.heard_bind ?_
  rw [hv.judging hp fun m hm => by rw [entry_at c1 hm, Rust.bytes_length, not_not]]
  cases fine
  · subst h
    refine try_err _ _ ?_
    dsimp only; rw [Sess.residual]; exact (spec_ok _).2 ⟨_, rfl, rfl⟩
  rw [if_pos rfl] at h
  rw [Verdict, if_pos rfl] at hv
  obtain ⟨x, rfl, hx⟩ := h
  refine try_ok _ _ ?_
  dsimp only
  have hh : x.val.map (bytes ·.val) = (listOf S.1).map fun j => B.bytes (fix 64 (entry hds.val (listOf S.1) j)) :=
    map_eq hx.1 fun m hm => by
      have hm' : m < ρ.t := count S ▸ hm
      rw [entry_at c1 hm, bytes_fix_self _ (by rw [Rust.bytes_length]; exact hv m hm'), hx.2 m hm']
  refine spec_bind (hb S (fun j => fix 64 (entry hds.val (listOf S.1) j)) _ hS (by rw [deref_val]; exact hh)) fun tl ⟨e1, e2⟩ =>
    spec_bind (commit_requests_spec _ salts _ (by rwa [deref_val]) (by rw [deref_val, hx.1]; exact c2.symm)) fun out ho =>
    (spec_ok _).2 ⟨_, rfl, ?_, ⟨rfl, by simp, hr.bound, hg, hS, hp, hh, by simp, by simp, by simp, by simp, by simp⟩⟩
  rw [ho, deref_val, deref_val, e1]
  refine List.ext_getElem (by simp [hx.1, c1]) fun j h1 h2 => ?_
  have hj : j < ρ.t := by simp [hx.1] at h1; omega
  have := hx.2 j hj
  rw [getElem!_pos x.val j (by rw [hx.1]; exact hj), getElem!_pos hds.val j (by omega)] at this
  simp [this]
theorem begin_spec [Free] (hr : IsRow y.row ρ) (hg : dig y.gid = g.gid) (s : U16) (hds : Slice (alloc.vec.Vec U8)) (salts : Slice (Array U8 32#usize)) :
    coordinator.Session.begin y s hds salts ⦃ r =>
    ((∀ S : SignerSet (G φ κ), s.val ≠ setNo S.1) → Refuses r .refused) ∧ ∀ S : SignerSet (G φ κ), s.val = setNo S.1 →
      if hds.length ≠ ρ.t ∨ salts.length ≠ ρ.t then Refuses r .refused else
      (judging (listOf S.1) hds.val fun j => (entry hds.val (listOf S.1) j).length ≠ 64).elim
        (Gives r fun z => owned z.2.val = List.zipWith (fun h s => bytes h.val ++ bytes s.val) hds.val salts.val ∧
          IsDesk O g z.1 ⟨0, S, fun j => fix 64 (entry hds.val (listOf S.1) j), 0, 0, [], [], 0, 0, 0, fun _ => true, 0, 0⟩) (Refuses r) ⦄ := by
  simpa only [List.append_nil] using begin_any (O := O) hr hg s hds salts (fun _ _ => []) fun S hd x _ _ => by
    rw [coordinator.binding, if_neg (by rw [hr.free]; nofun)]; exact (spec_ok _).2 ⟨rfl, by simp⟩
end Rime.Tie.Coord
