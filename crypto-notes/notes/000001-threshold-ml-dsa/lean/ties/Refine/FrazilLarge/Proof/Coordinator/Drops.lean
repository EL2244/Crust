import Refine.FrazilLarge.Proof.Coordinator.Ends
/-! # Batches and loads that are dropped -/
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
theorem abandon_loads (g : Group) (b : Board) : (b.abandon g).loads = b.loads := by
  unfold Board.abandon
  cases b.run
  exacts [rfl, (ends_keeps ..).2]
omit W in
theorem fail_loads (b : Board) : b.fail.loads = b.loads := by
  unfold Board.fail
  cases b.work
  · rfl
  · simp only [Option.elim_some]; split <;> rfl
theorem works_on_spec (c : Coordinator) (γ : Digest) :
    Coordinator.works_on c γ ⦃ r => (r = true ↔ ∃ w ∈ (board c).work, Attempts w.2.1 ∧ bytes w.2.2.load.val = bytes γ.val) ⦄ := by
  unfold Coordinator.works_on
  rcases e : c.work with _ | w
  · simp [board, e]
  · simp only [unpair, digest_eq]
    refine spec_bind (Calls.Order.attempts_spec _) fun x hx => ?_
    split <;> rename_i k
    · simp [board, e, hx.1 k, -bytes_inj]
    · simp [board, e, mt hx.2 k]
theorem forget_loop (h : FitDesk c) (room : Room (board c)) (γ : Digest) (l : alloc.vec.Vec (Digest × Seat)) :
    Coordinator.unload_loop1 ⟨0#usize, l.len⟩ c γ l ⦃ c' => Went c c' (((l.val.map fun x => (bytes x.1.val, x.2)).filter
      (bytes ·.2.load.val = bytes γ.val)).foldl (fun b s => b.forget s.1) (board c)) ⦄ := by
  unfold Coordinator.unload_loop1
  refine index_loop _ (fun k s => Went c s ((((l.val.take k).map fun x => (bytes x.1.val, x.2)).filter
      (bytes ·.2.load.val = bytes γ.val)).foldl (fun b s => b.forget s.1) (board c))) _ _ _ _ (by simp) ⟨.refl h, room⟩ ?_ ?_
  · intro i it it' s hi e hs
    have hi : i.val < l.val.length := by simpa using hi
    simp only [Coordinator.unload_loop1.body, e, bind_tc_ok, unpair, index_eq _ _ hi, digest_eq, decide_eq_true_eq]
    rw [take_succ _ hi, List.map_append, List.filter_append, List.foldl_append, ← hs.1.board, List.map_singleton, List.filter_singleton]
    split <;> rename_i k
    · refine spec_bind (forget_spec hs.1.1 hs.room _) fun s' h' => (spec_ok _).2 ⟨_, rfl, ?_⟩
      rw [decide_eq_true k]; exact Went.after hs.1 h'
    · exact (spec_ok _).2 ⟨_, rfl, by rw [decide_eq_false k, hs.1.board]; exact hs⟩
  · intro it it' s e hs
    simp only [Coordinator.unload_loop1.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp)] at hs⟩
theorem unload_spec (h : FitDesk c) (room : Room (board c)) (γ : Digest) :
    Coordinator.unload c γ ⦃ c' => Went c c' ((board c).unload c.group (bytes γ.val)) ⦄ := by
  unfold Coordinator.unload Coordinator.unload_loop0
  refine spec_bind (find_loop c.loads.val (fun x => bytes x.1.val = bytes γ.val) _ (fun k => (c.group, c.table, c.verifier, c.counts, c.schedule,
    c.attempts, c.coins, c.kits, c.owed, c.taken, c.next, c.seats, c.loads, c.work, c.task, c.run, c.without, k)) ?_ ?_) ?_
  · intro i hi
    obtain ⟨j, e, hj⟩ := succ_eq i hi c.loads.property
    simp only [Coordinator.unload_loop0.body, lt_len, hi, if_true, index_eq _ _ hi, bind_tc_ok, digest_ne, e, unpair]
    by_cases k : bytes c.loads.val[i.val].1.val = bytes γ.val <;> simp [k, hj, -bytes_inj]
  · intro i hi
    simp [Coordinator.unload_loop0.body, hi]
  rintro _ ⟨k, rfl, hk⟩
  have ek : (board c).loads.findIdx (·.1 = bytes γ.val) = k.val := by rw [hk]; simp only [board, List.findIdx_map]; rfl
  have ls : (board c).loads.length = c.loads.val.length := by simp [board]
  have le : k.val ≤ c.loads.val.length := hk ▸ List.findIdx_le_length
  rw [Board.unload, found, ek]
  simp only [uncurry_apply_pair]
  split <;> rename_i lt
  · rw [dif_neg (by scalar_tac)]
    exact (spec_ok _).2 ⟨.refl h, room⟩
  have lt : k.val < (board c).loads.length := by scalar_tac
  rw [dif_pos lt, Option.elim_some]
  refine spec_bind (abandon_spec h room) fun c1 (h1 : Went c c1 ((board c).abandon c.group)) => spec_bind (works_on_spec c1 γ) fun x hx => ?_
  rw [← h1.1.board]
  refine spec_bind (Pₘ := fun c2 => Went c1 c2 (if ∃ w ∈ (board c1).work, Attempts w.2.1 ∧ bytes w.2.2.load.val = bytes γ.val then (board c1).fail
    else board c1)) ?_ fun c2 h2 => ?_
  · split <;> rename_i u
    · rw [if_pos (hx.1 u)]; exact fail_spec h1.1.1 h1.room
    · rw [if_neg (mt hx.2 u)]; exact (spec_ok _).2 ⟨.refl h1.1.1, h1.room⟩
  have same : (board c2).loads = (board c).loads := by
    rw [h2.1.board, ← abandon_loads c.group (board c), ← h1.1.board]
    split
    exacts [fail_loads _, rfl]
  dsimp only
  rw [← h2.1.board]
  have l2 : k.val < c2.loads.val.length := by rw [← same] at lt; simpa [board] using lt
  obtain ⟨w, e, hw⟩ := remove_eq c2.loads k l2
  have es : (board c).loads[k.val].2 = c2.loads.val[k.val].2 := by simp only [← same]; simp [board]
  have eb : board { c2 with loads := w } = { board c2 with loads := (board c2).loads.eraseIdx k.val } := by simp only [board, hw, List.eraseIdx_map]
  have f2 := h2.1.1
  have fit : FitDesk { c2 with loads := w } := ⟨f2.fixed, eb ▸ { f2.fit with
    parts := ⟨f2.fit.parts.1, f2.fit.parts.2.1, fun s hs => f2.fit.parts.2.2.1 s (List.mem_of_mem_eraseIdx hs), f2.fit.parts.2.2.2⟩ }⟩
  have part := f2.fit.parts.2.2.1 _ (List.getElem_mem (same ▸ lt))
  simp only [same, es] at part
  simp only [e, clone_eq, bind_tc_ok, unpair]
  refine spec_bind (owe_spec fit γ _ part fun o ho => by have := h2.room.owed o ho; rw [same] at this; omega) fun c3 h3 => ?_
  have r3 : Room (board c3) := by
    rw [h3.board, eb]
    refine { h2.room with owed := fun o ho => ?_ }
    obtain ⟨o', ho', le⟩ := owe_owed ho
    have := h2.room.owed o' ho'
    simp only [Board.owe, List.length_eraseIdx_of_lt (same ▸ lt)]; rw [same] at this ⊢; omega
  refine spec_mono (forget_loop h3.1 r3 γ c2.seats) fun c' h' => ?_
  rw [h3.board, eb, ← es] at h'
  exact Went.after ((h1.1.trans h2.1).trans h3) h'
theorem among_spec (p : Profile) (hp : Seated p) (n : Usize) (l : Slice Usize) :
    coordinator.among p n l ⦃ r => r.val = ((List.range n.val).filter fun j => j ∈ nats l.val ∧ j ∈ membersOf p).length ⦄ := by
  unfold coordinator.among coordinator.among_loop
  refine index_loop _ (fun k (o : Usize) => o.val = ((List.range k).filter fun j => j ∈ nats l.val ∧ j ∈ membersOf p).length)
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro j it it' o hj e h
    have le : o.val ≤ j.val := h ▸ (List.length_filter_le ..).trans (by simp)
    have mem : j ∈ l.val ↔ j.val ∈ nats l.val := by simp [nats, ← UScalar.eq_equiv]
    simp only [coordinator.among_loop.body, e, bind_tc_ok, uncurry_apply_pair, contains_eq core.cmp.PartialEqUsize (fun x y => by simp), lift]
    refine spec_bind (Pₘ := fun b => b = decide (j.val ∈ nats l.val ∧ j.val ∈ membersOf p)) ?_ ?_
    · split <;> rename_i k
      · refine spec_bind (Calls.Profile.rank_spec p j hp) fun r hr => (spec_ok _).2 ?_
        simp only [← rankOf_isSome, ← hr]; cases r <;> simp [← mem, show j ∈ l.val by simpa using k]
      · simp [← mem, show j ∉ l.val by simpa using k]
    rintro _ rfl
    have := flag_val (decide (j.val ∈ nats l.val ∧ j.val ∈ membersOf p))
    have := Bool.toNat_le (decide (j.val ∈ nats l.val ∧ j.val ∈ membersOf p))
    step as ⟨o', ho⟩
    refine ⟨_, rfl, ?_⟩
    rw [ho, h, flag_val, List.range_succ, List.filter_append, List.length_append, List.filter_singleton]
    cases decide (j.val ∈ nats l.val ∧ j.val ∈ membersOf p) <;> rfl
  · intro it it' o e h
    simp only [coordinator.among_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
/-- Fewer than T preparers are live. -/
abbrev Few (g : Group) (live : List ℕ) (p : Profile) : Prop :=
  ((List.range g.profile.terms.n.val).filter fun j => j ∈ live ∧ j ∈ membersOf p).length < p.t.val
theorem prune_spec (h : FitDesk c) (room : Room (board c)) (l : Slice Usize) :
    Coordinator.prune c l ⦃ c' => Went c c' ((board c).prune c.group (nats l.val)) ⦄ := by
  have big := LargeEngine.Calls.wide
  unfold Coordinator.prune
  refine spec_bind (abandon_spec h room) fun c1 h1 => ?_
  have f1 := h1.1.1
  have sz := f1.listed.sizes
  obtain ⟨z, hz⟩ := List.exists_mem_of_length_pos (l := (board c1).owed) (by rw [f1.fit.owed.1]; omega)
  have cap := h1.room.owed z hz
  have ls : (board c1).seats.length = c1.seats.val.length := by simp [board]
  have ll : (board c1).loads.length = c1.loads.val.length := by simp [board]
  simp only [clone_eq, bind_tc_ok]
  step as ⟨n, hn⟩
  have hn : n.val = c1.seats.val.length + c1.loads.val.length := by simpa using hn
  unfold Coordinator.prune_loop
  refine index_loop _ (fun k s => Went c1 s ((((board c1).loads.take (k - c1.seats.val.length)).filter (Few c.group (nats l.val) ·.2)).foldl
    (fun b x => b.unload c.group x.1) ((((board c1).seats.take k).filter (Few c.group (nats l.val) ·.2.profile)).foldl (fun b x => b.forget x.1) (board c1))))
    _ _ _ _ (by simp) (by simpa using ⟨.refl f1, h1.room⟩) ?_ ?_
  · intro k it it' s hk e hs
    have group : s.group = c.group := hs.1.group.trans h1.1.group
    simp only [Coordinator.prune_loop.body, e, bind_tc_ok, uncurry_apply_pair, lt_len]
    by_cases u : k.val < c1.seats.val.length
    · have part := f1.fit.parts.2.1 _ (List.getElem_mem (ls ▸ u))
      have ek : (board c1).seats[k.val] = (bytes c1.seats.val[k.val].1.val, c1.seats.val[k.val].2) := by simp [board]
      simp only [u, if_true, index_eq _ _ u, bind_tc_ok, unpair]
      rw [ek] at part
      rw [show k.val - c1.seats.val.length = 0 by omega] at hs
      rw [show k.val + 1 - c1.seats.val.length = 0 by omega, take_succ _ (ls ▸ u), List.filter_append, List.foldl_append, ek, List.filter_singleton]
      simp only [List.take_zero, List.filter_nil, List.foldl_nil] at hs ⊢
      refine spec_bind (among_spec _ (part.seated f1.listed) _ l) fun x hx => ?_
      rw [group] at hx
      rw [← hs.1.board]
      split <;> rename_i few
      · refine spec_bind (forget_spec hs.1.1 hs.room _) fun s' h' => (spec_ok _).2 ⟨_, rfl, ?_⟩
        rw [decide_eq_true (show Few _ _ _ from hx.symm.trans_lt few)]; exact Went.after hs.1 h'
      · exact (spec_ok _).2 ⟨_, rfl, by rw [decide_eq_false (show ¬ Few _ _ _ from fun u => few (hx.trans_lt u)), hs.1.board]; exact hs⟩
    · obtain ⟨j, ej, hj, -⟩ := spec_imp_exists (Usize.sub_spec (x := k) (y := c1.seats.len) (by simp; omega))
      have hj : j.val = k.val - c1.seats.val.length := by simpa using hj
      have lj : j.val < c1.loads.val.length := by omega
      have part := f1.fit.parts.2.2.1 _ (List.getElem_mem (ll ▸ lj))
      have ek : (board c1).loads[j.val] = (bytes c1.loads.val[j.val].1.val, c1.loads.val[j.val].2) := by simp [board]
      simp only [u, if_false, ej, index_eq _ _ lj, bind_tc_ok, unpair]
      rw [ek] at part
      rw [← hj, List.take_of_length_le (l := (board c1).seats) (by omega)] at hs
      rw [show k.val + 1 - c1.seats.val.length = j.val + 1 by omega, List.take_of_length_le (l := (board c1).seats) (by omega), take_succ _ (ll ▸ lj),
        List.filter_append, List.foldl_append, ek, List.filter_singleton, ← hs.1.board]
      refine spec_bind (among_spec _ (part.seated f1.listed) _ l) fun x hx => ?_
      rw [group] at hx
      split <;> rename_i few
      · refine spec_bind (unload_spec hs.1.1 hs.room _) fun s' h' => (spec_ok _).2 ⟨_, rfl, ?_⟩
        rw [decide_eq_true (show Few _ _ _ from hx.symm.trans_lt few), ← group]; exact Went.after hs.1 h'
      · exact (spec_ok _).2 ⟨_, rfl, by rw [decide_eq_false (show ¬ Few _ _ _ from fun u => few (hx.trans_lt u)), hs.1.board]; exact hs⟩
  · intro it it' s e hs
    simp only [Coordinator.prune_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega), h1.1.board] at hs
    exact (spec_ok _).2 ⟨_, rfl, Went.after h1.1 hs⟩

end Refine.FrazilLarge.Desk
