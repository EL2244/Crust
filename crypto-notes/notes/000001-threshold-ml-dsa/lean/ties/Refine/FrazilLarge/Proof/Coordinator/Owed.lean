import Refine.FrazilLarge.Proof.Coordinator.Base
/-! # What holders are owed -/
noncomputable section
namespace Refine.FrazilLarge.Desk
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust frazil_large Refine.SeedEngine Refine.LargeEngine Classical
open frazil_large.profile (Profile)
open frazil_large.items (Order Seat)
open frazil_large.key (Group)
open frazil_large.coordinator (Coordinator)
open large_engine.relay (Relay)
open seed_engine (Abort)
open Common (Bytes Vec)
open Refine.Frazil (Ident nameBytes)
open Refine.LargeEngine.Proof (bang nats_getD!)
open Refine.LargeEngine.Proof.Gauss (sget vget vput aget aput bang_set bang_replicate)
open View (vat vlend)
variable [W : Fact Words64] {c : Coordinator}

omit W in
theorem mapIdx_congr {α : Type} {l : List α} {f g : ℕ → α → α} (h : ∀ j, j < l.length → ∀ x, f j x = g j x) : l.mapIdx f = l.mapIdx g :=
  List.ext_getElem (by simp) fun j a _ => by simp only [List.getElem_mapIdx]; exact h j (by simpa using a) _
omit W in
theorem mapIdx_same {α : Type} (l : List α) : l.mapIdx (fun _ x => x) = l := List.ext_getElem (by simp) (by simp)
omit W in
/-- One more holder of a list with no repeats is changed. -/
theorem mapIdx_step {α : Type} (l : List α) (f : α → α) (m : List ℕ) {j : ℕ} (h : j < l.length) :
    (l.mapIdx fun i o => if i ∈ m then f o else o).set j (f l[j]) = l.mapIdx fun i o => if i ∈ m ++ [j] then f o else o := by
  refine List.ext_getElem (by simp) fun i a _ => ?_
  simp only [List.getElem_set, List.getElem_mapIdx, List.mem_append, List.mem_singleton]
  by_cases e : j = i
  · subst e; simp
  · simp [e, Ne.symm e]
omit W in
theorem not_mem_take {m : List ℕ} (h : m.Nodup) {i : ℕ} (hi : i < m.length) : m[i] ∉ m.take i := fun k => by
  obtain ⟨j, hj, e⟩ := List.getElem_of_mem k
  rw [List.getElem_take, List.Nodup.getElem_inj_iff h] at e
  simp at hj; omega
omit W in
theorem owned_set (v : alloc.vec.Vec (alloc.vec.Vec U8)) (j : Usize) (x : alloc.vec.Vec U8) :
    owned (v.set j x).val = (owned v.val).set j.val (bytes x.val) := by simp [owned, List.map_set]

theorem owe_spec (h : FitDesk c) (γ : Digest) (p : Profile) (hp : Part c.group.profile p) (room : ∀ o ∈ (board c).owed, o.length + 11 ≤ 2 ^ 38) :
    Coordinator.owe c γ p ⦃ c' => Moved c c' ((board c).owe (bytes γ.val) p) ⦄ := by
  have big := LargeEngine.Calls.wide
  have seated := hp.seated h.listed
  have ln := h.owed_length
  simp only [Coordinator.owe, lift, bind_tc_ok]
  refine spec_bind (bare_entry W.out _ _) fun d hd => ?_
  have hd : bytes d.val = entry 6 (bytes γ.val, 0) [] := by simpa [view.DROP, ident] using hd
  have ld : (entry 6 (bytes γ.val, 0) []).length = 11 := entry_length 6 ⟨γ, 0#usize⟩ []
  unfold Coordinator.owe_loop
  refine index_loop _ (fun k (s : Coordinator) => s = { c with owed := s.owed } ∧ owned s.owed.val =
    (owned c.owed.val).mapIdx fun j o => if j ∈ (membersOf p).take k then o ++ entry 6 (bytes γ.val, 0) [] else o) _ _ _ _ (by simp)
    ⟨rfl, by simp [mapIdx_same]⟩ ?_ ?_
  · rintro i it it' s hi e ⟨h1, h2⟩
    have li : i.val < (membersOf p).length := by simpa using hi
    have ls : s.owed.val.length = c.owed.val.length := by simpa using congrArg List.length h2
    simp only [Coordinator.owe_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    refine spec_bind (LargeEngine.Calls.Terms.number_spec p.terms i) fun j hj => ?_
    rw [← getElem_membersOf li] at hj
    have lj : j.val < c.owed.val.length := by rw [ln, hj]; exact hp.member_lt h.listed (List.getElem_mem li)
    have out := hj ▸ not_mem_take seated.nodup li
    have old : bytes (s.owed.val[j.val]'(by omega)).val = (owned c.owed.val)[j.val]'(by simpa using lj) := by
      simpa [owned, out] using List.getElem_of_eq h2 (i := j.val) (by simp; omega)
    have := room _ (List.getElem_mem (l := owned c.owed.val) (by simpa using lj))
    have l1 := congrArg List.length old
    have l2 := congrArg List.length hd
    rw [lend_eq _ j (by omega), bind_tc_ok, uncurry_apply_pair]
    refine spec_bind (extend_spec _ _ (by simp at l1 l2 ⊢; omega)) fun v hv => (spec_ok _).2 ⟨_, rfl, by rw [h1], ?_⟩
    rw [owned_set, h2, hv, bytes_append, deref_val, old, hd, take_succ _ li, ← hj]
    exact mapIdx_step _ (· ++ _) _ _
  · rintro it it' s e ⟨h1, h2⟩
    simp only [Coordinator.owe_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    rw [List.take_of_length_le (by simp)] at h2
    have eb : board s = (board c).owe (bytes γ.val) p := by rw [h1]; simp only [board, Board.owe, h2]
    refine (spec_ok _).2 ⟨_, rfl, ⟨by rw [h1]; exact h.fixed, ?_⟩, eb, by rw [h1], by rw [h1], by rw [h1], by rw [h1]⟩
    rw [eb, show s.group = c.group by rw [h1]]
    refine { h.fit with owed := ⟨by simpa [Board.owe] using h.fit.owed.1, fun o ho => ?_⟩ }
    obtain ⟨j, hj, rfl⟩ := List.mem_mapIdx.1 ho
    have := h.fit.owed.2 _ (List.getElem_mem hj)
    split
    · exact this.append (.one (by rw [ld, entry_kind]; rfl))
    · exact this
omit W in
theorem owe_owed {b : Board} {γ : Bytes} {p : Profile} {o : Bytes} (h : o ∈ (b.owe γ p).owed) : ∃ o' ∈ b.owed, o.length ≤ o'.length + 11 := by
  obtain ⟨j, hj, rfl⟩ := List.mem_mapIdx.1 h
  refine ⟨_, List.getElem_mem hj, ?_⟩
  split
  · simp [entry, nameBytes]; omega
  · omega

theorem owe_drop_spec (h : FitDesk c) (room : Room (board c)) (γ : Digest) :
    Coordinator.owe_drop c γ ⦃ c' => Went c c' ((board c).oweDrop (bytes γ.val)) ⦄ := by
  unfold Coordinator.owe_drop Coordinator.owe_drop_loop
  refine spec_bind (find_loop c.seats.val (fun x => bytes x.1.val = bytes γ.val) _ (fun k => (c.group, c.table, c.verifier, c.counts, c.schedule,
    c.attempts, c.coins, c.kits, c.owed, c.taken, c.next, c.seats, c.loads, c.work, c.task, c.run, c.without, k)) ?_ ?_) ?_
  · intro i hi
    obtain ⟨j, e, hj⟩ := succ_eq i hi c.seats.property
    simp only [Coordinator.owe_drop_loop.body, lt_len, hi, if_true, index_eq _ _ hi, bind_tc_ok, digest_ne, e, unpair]
    by_cases k : bytes c.seats.val[i.val].1.val = bytes γ.val <;> simp [k, hj, -bytes_inj]
  · intro i hi
    simp [Coordinator.owe_drop_loop.body, hi]
  rintro _ ⟨k, rfl, hk⟩
  have ek : (board c).seats.findIdx (·.1 = bytes γ.val) = k.val := by rw [hk]; simp only [board, List.findIdx_map]; rfl
  have ls : (board c).seats.length = c.seats.val.length := by simp [board]
  rw [Board.oweDrop, found, ek]
  simp only [uncurry_apply_pair, lt_len]
  split <;> rename_i lt
  · obtain ⟨w, e, hw⟩ := remove_eq c.seats k lt
    rw [dif_pos (by omega), e, bind_tc_ok]
    have mem := h.fit.parts.2.1 _ (List.getElem_mem (ls ▸ lt))
    have eb : board { c with seats := w } = { board c with seats := (board c).seats.eraseIdx k.val } := by simp only [board, hw, List.eraseIdx_map]
    have fit : FitDesk { c with seats := w } := ⟨h.fixed, eb ▸ { h.fit with
      parts := ⟨h.fit.parts.1, fun s hs => h.fit.parts.2.1 s (List.mem_of_mem_eraseIdx hs), h.fit.parts.2.2⟩ }⟩
    have es : (board c).seats[k.val].2.profile = c.seats.val[k.val].2.profile := by simp [board]
    refine spec_mono (owe_spec fit γ _ (es ▸ mem) fun o ho => by have := room.owed o ho; omega) fun c' hc => ⟨?_, ?_⟩
    · rw [Option.elim_some, es, ← eb]; exact hc
    · refine { room with owed := fun o ho => ?_ }
      obtain ⟨o', ho', le⟩ := owe_owed ho
      have := room.owed o' ho'
      simp only [Option.elim_some, Board.owe, List.length_eraseIdx_of_lt (ls ▸ lt)]; omega
  · rw [dif_neg (by omega)]
    exact (spec_ok _).2 ⟨.refl h, room⟩
omit W in
theorem drop_names_spec (v : alloc.vec.Vec view.Name) (γ : Digest) :
    coordinator.drop_names v γ ⦃ r => r.val.map ident = (v.val.map ident).filter (·.1 ≠ bytes γ.val) ⦄ := by
  unfold coordinator.drop_names coordinator.drop_names_loop
  refine sweep_loop (·.val) (fun x => (ident x).1 ≠ bytes γ.val) (fun _ => True) _ _ v trivial ?_ ?_
  · intro x i hi _
    obtain ⟨j, e, hj⟩ := succ_eq i hi x.property
    obtain ⟨w, e', hw⟩ := remove_eq x i hi
    simp only [coordinator.drop_names_loop.body, lt_len, hi, if_true, index_eq _ _ hi, bind_tc_ok, digest_eq, e, e', ident]
    by_cases k : bytes x.val[i.val].batch.val = bytes γ.val <;> simp [k, hj, hw, -bytes_inj]
  · intro x i hi _ e
    simp only [coordinator.drop_names_loop.body, lt_len, hi, if_false, spec_ok]
    exact ⟨_, rfl, by rw [e, List.filter_map]; rfl⟩
theorem forget_spec (h : FitDesk c) (room : Room (board c)) (γ : Digest) :
    Coordinator.forget c γ ⦃ c' => Went c c' ((board c).forget (bytes γ.val)) ⦄ := by
  unfold Coordinator.forget Coordinator.forget_loop
  refine spec_bind (sweep_loop (·.attempts.val) (fun x => (ident x.1).1 ≠ bytes γ.val) (fun s => s = { c with attempts := s.attempts }) _
    (fun r => ∃ v : alloc.vec.Vec _, v.val = c.attempts.val.filter (fun x => (ident x.1).1 ≠ bytes γ.val) ∧ r = (c.group, c.table, c.verifier, c.counts,
      c.schedule, v, c.coins, c.kits, c.owed, c.taken, c.next, c.seats, c.loads, c.work, c.task, c.run, c.without)) c rfl ?_ ?_) ?_
  · intro x i hi hx
    obtain ⟨j, e, hj⟩ := succ_eq i hi x.attempts.property
    obtain ⟨w, e', hw⟩ := remove_eq x.attempts i hi
    simp only [Coordinator.forget_loop.body, lt_len, hi, if_true, index_eq _ _ hi, bind_tc_ok, digest_eq, e, e', ident, unpair]
    by_cases k : bytes x.attempts.val[i.val].1.batch.val = bytes γ.val
    · simp only [k, decide_true, if_true, ne_eq, not_true, decide_false, Bool.false_eq_true, if_false, spec_ok]
      exact ⟨_, rfl, hw, by rw [hx]⟩
    · simp [k, hj, -bytes_inj]
  · intro x i hi hx e
    simp only [Coordinator.forget_loop.body, lt_len, hi, if_false, spec_ok]
    exact ⟨_, rfl, _, e, by rw [hx]⟩
  rintro _ ⟨v, hv, rfl⟩
  simp only [uncurry_apply_pair]
  refine spec_bind (drop_names_spec _ γ) fun v1 h1 => spec_bind (drop_names_spec _ γ) fun v2 h2 => ?_
  have eb : board { c with attempts := v, coins := v1, kits := v2 } = { board c with
      attempts := (board c).attempts.filter (·.1.1 ≠ bytes γ.val), coins := (board c).coins.filter (·.1 ≠ bytes γ.val)
      kits := (board c).kits.filter (·.1 ≠ bytes γ.val) } := by simp only [board, hv, h1, h2, List.filter_map]; rfl
  have fit : FitDesk { c with attempts := v, coins := v1, kits := v2 } :=
    ⟨h.fixed, eb ▸ { h.fit with attempts := fun x hx => h.fit.attempts x (List.mem_of_mem_filter hx) }⟩
  rw [Board.forget, ← eb]
  exact owe_drop_spec fit (eb ▸ { room with attempts := (Nat.add_le_add_right (List.length_filter_le ..) _).trans room.attempts }) γ
omit W in
theorem has_spec (c : Coordinator) (γ : Digest) : Coordinator.has c γ ⦃ r =>
    (r = true ↔ (∃ x ∈ (board c).attempts, x.1.1 = bytes γ.val) ∨ ∃ x ∈ (board c).kits, x.1 = bytes γ.val) ⦄ := by
  unfold Coordinator.has Coordinator.has_loop0 Coordinator.has_loop1
  refine spec_bind (any_loop c.attempts.val (fun x => (ident x.1).1 = bytes γ.val) _ _ (by simp) _ ?_ ?_) fun x hx => ?_
  · intro i hi it it' x e
    simp only [Coordinator.has_loop0.body, e, index_eq _ _ hi, digest_eq, bind_tc_ok, unpair]
    exact (spec_ok _).2 ⟨_, rfl, decide_eq_true_iff⟩
  · intro it it' x e
    simp [Coordinator.has_loop0.body, e]
  refine spec_mono (any_loop c.kits.val (fun x => (ident x).1 = bytes γ.val) _ _ (by simp) _ ?_ ?_) fun y hy => ?_
  · intro i hi it it' x e
    simp only [Coordinator.has_loop1.body, e, index_eq _ _ hi, digest_eq, bind_tc_ok, unpair]
    exact (spec_ok _).2 ⟨_, rfl, decide_eq_true_iff⟩
  · intro it it' x e
    simp [Coordinator.has_loop1.body, e]
  · rw [hy, hx]; simp [board, -bytes_inj]

omit W in
/-- One holder is paid. -/
theorem pay_spec (c : Coordinator) (j : Usize) (hj : j.val < c.owed.val.length) (ho : Entered (bytes c.owed.val[j.val].val)) :
    Coordinator.pay c j ⦃ v c' => c' = { c with owed := c'.owed } ∧
      bytes v.val = (bytes c.owed.val[j.val].val).take (ahead 1024 (bytes c.owed.val[j.val].val)) ∧
      owned c'.owed.val = (owned c.owed.val).set j.val ((bytes c.owed.val[j.val].val).drop (ahead 1024 (bytes c.owed.val[j.val].val))) ⦄ := by
  generalize hx : c.owed.val[j.val] = x at *
  have big := usize_big
  have le := (ho.ahead 1024).1
  unfold Coordinator.pay Coordinator.pay_loop
  refine spec_bind (Pₘ := fun r => ∃ k : Usize, k.val = ahead 1024 (bytes x.val) ∧ r = (c.group, c.table, c.verifier, c.counts,
      c.schedule, c.attempts, c.coins, c.kits, c.owed, c.taken, c.next, c.seats, c.loads, c.work, c.task, c.run, c.without, k)) ?_ ?_
  · refine loop.spec_decr_nat (fun s => 1024 - s.2.val) (fun s => s.2.val ≤ 1024 ∧ s.1.val ≤ 44 * s.2.val ∧
      s.1.val + ahead (1024 - s.2.val) ((bytes x.val).drop s.1.val) = ahead 1024 (bytes x.val)) _ _ _ ?_ (by simp)
    rintro ⟨a, n⟩ ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3
    have most : party.MOST_ENTRIES.val = 1024 := by simp [party.MOST_ENTRIES]
    simp only [Coordinator.pay_loop.body, index_eq _ _ hj, hx, bind_tc_ok, lt_len]
    split <;> rename_i lt
    · split <;> rename_i more
      · have more : n.val < 1024 := most ▸ more
        rw [show 1024 - n.val = 1023 - n.val + 1 by omega, ahead, if_neg (by simp; omega)] at h3
        have first : byteAt ((bytes x.val).drop a.val) 0 = x.val[a.val].val := by simp [byteAt, bytes, lt]
        have len : (if x.val[a.val] = view.SHOW then ok 44#usize else ok 11#usize : Result Usize) ⦃ r =>
            r.val = if x.val[a.val].val = 7 then 44 else 11 ⦄ := by
          by_cases k : x.val[a.val].val = 7 <;> simp [view.SHOW, UScalar.eq_equiv, k]
        rw [index_eq _ _ lt, bind_tc_ok]
        refine spec_bind len fun l hl => ?_
        simp only [first, ← hl, List.drop_drop] at h3
        have : l.val ≤ 44 := by split at hl <;> omega
        step as ⟨a', ha'⟩
        step as ⟨n', hn'⟩
        exact ⟨by omega, by omega, by rw [ha', hn', show 1024 - (n.val + 1) = 1023 - n.val by omega]; omega, by omega⟩
      · have : n.val = 1024 := by have : ¬ n.val < 1024 := most ▸ more; omega
        rw [this] at h3
        exact (spec_ok _).2 ⟨a, h3, rfl⟩
    · rw [List.drop_of_length_le (by simp; omega), ahead_nil] at h3
      exact (spec_ok _).2 ⟨a, h3, rfl⟩
  rintro _ ⟨k, hk, rfl⟩
  rw [bytes_length, ← hk] at le
  obtain ⟨u, w, e, hu, hw⟩ := split_eq core.core.clone.CloneGlobal x k le
  simp only [uncurry_apply_pair, lend_eq _ _ hj, hx, bind_tc_ok, e]
  rw [lend_eq _ j (by simpa using hj)]
  simp only [bind_tc_ok, uncurry_apply_pair, core.mem.replace, ← hk]
  refine (spec_ok _).2 ⟨rfl, by simp [hw, bytes_take], ?_⟩
  rw [owned_set, owned_set, List.set_set, hu, bytes_drop]
omit W in
theorem pay_take {b : Board} {l : List ℕ} (nodup : l.Nodup) {i : ℕ} (hi : i < l.length) (lt : l[i] < b.owed.length) :
    ((b.pay (l.take i)).2.owed[l[i]]'(by simpa [Board.pay] using lt)) = b.owed[l[i]] ∧
    (b.pay (l.take (i + 1))).1 = (b.pay (l.take i)).1 ++ [b.owed[l[i]].take (ahead 1024 b.owed[l[i]])] ∧
    (b.pay (l.take (i + 1))).2.owed = (b.pay (l.take i)).2.owed.set l[i] (b.owed[l[i]].drop (ahead 1024 b.owed[l[i]])) := by
  have out := not_mem_take nodup hi
  refine ⟨by simp [Board.pay, out], by simp only [Board.pay, take_succ _ hi, List.map_append, List.map_singleton, bang lt], ?_⟩
  simp only [Board.pay, take_succ _ hi]
  exact (mapIdx_step _ (fun o => o.drop (ahead 1024 o)) _ lt).symm
omit W in
theorem paid (h : FitDesk c) {s : Coordinator} {l : List ℕ} (h1 : s = { c with owed := s.owed }) (h2 : owned s.owed.val = ((board c).pay l).2.owed) :
    Moved c s ((board c).pay l).2 := by
  have eb : board s = ((board c).pay l).2 := by rw [h1]; simp only [board, h2]; rfl
  refine ⟨⟨by rw [h1]; exact h.fixed, ?_⟩, eb, by rw [h1], by rw [h1], by rw [h1], by rw [h1]⟩
  rw [eb, show s.group = c.group by rw [h1]]
  refine { h.fit with owed := ⟨by simpa [Board.pay] using h.fit.owed.1, fun o ho => ?_⟩ }
  obtain ⟨j, hj, rfl⟩ := List.mem_mapIdx.1 ho
  have := h.fit.owed.2 _ (List.getElem_mem hj)
  split
  exacts [(this.ahead _).2, this]
omit W in
/-- The next holder of a list is paid. -/
theorem pay_next (h : FitDesk c) {l : List ℕ} (nodup : l.Nodup) {i : ℕ} (hi : i < l.length) (j : Usize) (hj : j.val = l[i])
    (lt : j.val < c.owed.val.length) (s : Coordinator) (h1 : s = { c with owed := s.owed })
    (h2 : owned s.owed.val = ((board c).pay (l.take i)).2.owed) : Coordinator.pay s j ⦃ v s' => s' = { c with owed := s'.owed } ∧
      owned s'.owed.val = ((board c).pay (l.take (i + 1))).2.owed ∧ ((board c).pay (l.take (i + 1))).1 = ((board c).pay (l.take i)).1 ++ [bytes v.val] ∧
      ∃ o ∈ (board c).owed, v.val.length ≤ o.length ⦄ := by
  have lt' : l[i] < (board c).owed.length := by simpa [board, hj] using lt
  obtain ⟨e1, e2, e3⟩ := pay_take nodup hi lt'
  have ls : s.owed.val.length = c.owed.val.length := by simpa [Board.pay, board] using congrArg List.length h2
  have old : bytes (s.owed.val[j.val]'(by omega)).val = (board c).owed[l[i]] := by
    rw [← e1]; simpa [owned, hj] using List.getElem_of_eq h2 (i := j.val) (by simp; omega)
  refine spec_mono (pay_spec s j (by omega) (old ▸ h.fit.owed.2 _ (List.getElem_mem lt'))) ?_
  rintro ⟨v, s'⟩ ⟨k1, k2, k3⟩
  rw [old] at k2 k3
  refine ⟨by rw [k1, h1], by rw [k3, e3, h2, hj], by rw [e2, k2], _, List.getElem_mem lt', ?_⟩
  have := congrArg List.length k2
  simp at this; omega
theorem ask_spec (h : FitDesk c) : Coordinator.ask c ⦃ r c' =>
    owned r.val = ((board c).pay (membersOf c.next)).1 ∧ Moved c c' ((board c).pay (membersOf c.next)).2 ⦄ := by
  have part : Part c.group.profile c.next := h.fit.parts.1
  have seated := part.seated h.listed
  have sz := seated.sizes
  have := usize_big
  unfold Coordinator.ask Coordinator.ask_loop
  refine index_loop _ (fun k (s : Coordinator × alloc.vec.Vec (alloc.vec.Vec U8)) => s.1 = { c with owed := s.1.owed } ∧
    owned s.1.owed.val = ((board c).pay ((membersOf c.next).take k)).2.owed ∧ owned s.2.val = ((board c).pay ((membersOf c.next).take k)).1)
    _ _ _ _ (by simp) ⟨rfl, by simp [Board.pay, mapIdx_same, board], by simp [Board.pay, owned]⟩ ?_ ?_
  · rintro i it it' ⟨s, o⟩ hi e ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3
    have li : i.val < (membersOf c.next).length := by simpa using hi
    have lo : o.val.length = i.val := by simpa [Board.pay, hi.le] using congrArg List.length h3
    simp only [Coordinator.ask_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    refine spec_bind (LargeEngine.Calls.Terms.number_spec _ i) fun j hj => ?_
    rw [show s.next = c.next by rw [h1], ← getElem_membersOf li] at hj
    refine spec_bind (pay_next h seated.nodup li j hj (by rw [h.owed_length, hj]; exact part.member_lt h.listed (List.getElem_mem li)) s h1 h2) ?_
    rintro ⟨v, s'⟩ ⟨k1, k2, k3, -⟩
    obtain ⟨w, e', hw⟩ := push_eq o v (by omega)
    simp only [uncurry_apply_pair, e', bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, k1, k2, by rw [k3, ← h3, hw]; simp [owned]⟩
  · rintro it it' ⟨s, o⟩ e ⟨h1, h2, h3⟩
    simp only [Coordinator.ask_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    rw [List.take_of_length_le (by simp)] at h2 h3
    exact (spec_ok _).2 ⟨_, rfl, h3, paid h h1 h2⟩

end Refine.FrazilLarge.Desk
