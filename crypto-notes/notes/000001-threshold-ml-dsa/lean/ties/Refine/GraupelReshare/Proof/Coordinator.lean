import Refine.GraupelReshare.Proof.LeadCapsules
import Refine.Graupel.Proof.Keys
/-! # The coordinator of a resharing -/
noncomputable section
namespace Refine.GraupelReshare
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Common Rust _root_.Graupel Graupel.Reshare Refine.Graupel Refine.GraupelFhe Finset
open Refine.Graupel.Coord Relay
namespace Lead
variable {C : Setting} {st : graupel_reshare.Coordinator} {q : Request C.L}
theorem greeting_parts {n : Digest} {y x : Bytes} (h : x = List.ofFn n ++ y) : x.take 64 = List.ofFn n ∧ x.drop 64 = y := by
  subst h; exact ⟨List.take_left' (by simp), List.drop_left' (by simp)⟩
theorem on_peers {k : Number} {c : Number → Option Capsule} : On (q.Keyed k) c ↔ On (· ∈ peers q k) c := by
  simp only [On, mem_peers]
/-- What a reading of the messages says of each message. -/
theorem Greets.at {x : Replies} {u caps} (h : Greets x q u caps) {k : Number} (hk : k ∈ members q) :
    ∃ n, u k = some n ∧ at' x.val (place (members q) k) = List.ofFn n ++ row (entries (caps k)) := by
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 ((h.1 k).2 hk)
  have := (from_iff.1 h.2.2).2 k hk
  rw [hn] at this
  exact ⟨n, hn, Option.some.inj this⟩
theorem greetings_spec (h : C.Leads st q) (x : Replies) : @graupel_reshare.Coordinator.greetings C.X st x ⦃ out =>
    ((∀ u caps, ¬ Greets x q u caps) → out = (.Err .Malformed, st)) ∧ ∀ u caps, Greets x q u caps → ∃ y id,
      out = (.Ok y, { st with id }) ∧ dig id = C.F.hash (.inr (.run (dig st.task) u)) ∧ To y (members q) fun k =>
        row (entries u) ++ row (entries fun j => if q.Keyed k j then caps j k else none) ⦄ := by
  have hs := sizes h; have hm := card_members (q := q) (C.sizes q.new).2.2; have e := h.2.2.2.2.1; have e' := h.2.2.2.1
  have := usize_big
  unfold graupel_reshare.Coordinator.greetings graupel_reshare.CAPSULE graupel_reshare.NONCE
  step as ⟨all, ha⟩
  step as ⟨i, hi⟩
  step as ⟨a, ha'⟩
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  step as ⟨b, hb⟩
  have due : ∀ k ∈ members q, (if place (members q) k < st.old.val then a.val else b.val) = 64 + 1568 * #(peers q k) := fun k hk => by
    rw [card_peers h hk]; split <;> omega
  refine spec_bind (sized_spec x st.old a st.new b (by omega)) ?_
  rintro r rfl
  split
  swap
  · rename_i c
    simp only [branch_err, bind_tc_ok, residual_err]
    refine ok_of ⟨fun _ => rfl, fun u caps hg => (c ⟨by have := (from_iff.1 hg.2.2).1; omega, fun k hk => ?_⟩).elim⟩
    obtain ⟨f, hf, rfl⟩ := exists_place (S := members q) (k := k) (by have := (from_iff.1 hg.2.2).1; omega)
    obtain ⟨n, -, e⟩ := hg.at hf
    rw [due f hf, e, List.length_append, row_on_length (on_peers.1 (hg.2.1 f))]; simp
  rename_i c
  have hl : x.length = #(members q) := by omega
  have sz : ∀ j ∈ members q, (at' x.val (place (members q) j)).length = 64 + 1568 * #(peers q j) := fun j hj =>
    (c.2 _ (hl ▸ place_lt hj)).trans (due j hj)
  obtain ⟨u, caps, hg⟩ : ∃ u caps, Greets x q u caps := by
    have : ∀ k, ∃ t : Number → Option Capsule, On (· ∈ peers q k) t ∧
        (k ∈ members q → row (entries t) = (at' x.val (place (members q) k)).drop 64) := fun k => by
      by_cases hk : k ∈ members q
      · obtain ⟨t, a, b⟩ := exists_on (m := 1568) (peers q k) _ (show ((at' x.val (place (members q) k)).drop 64).length = _ by
          rw [List.length_drop, sz k hk]; omega)
        exact ⟨t, a, fun _ => b⟩
      · exact ⟨fun j => if j ∈ peers q k then some 0 else none, fun j => by dsimp only; split <;> simp_all, fun c => absurd c hk⟩
    choose t h1 h2 using this
    refine ⟨fun k => if k ∈ members q then some (fix 64 ((at' x.val (place (members q) k)).take 64)) else none, t,
      fun k => by dsimp only; split <;> simp_all, fun k => on_peers.2 (h1 k), from_iff.2 ⟨hl, fun k hk => ?_⟩⟩
    dsimp only
    rw [if_pos hk, Option.bind_some, said, h2 k hk, ofFn_fix _ _ (by rw [List.length_take, sz k hk]; omega), List.take_append_drop]
  have nonces : ∀ {u caps}, Greets x q u caps → (List.range #(members q)).flatMap (fun f => (at' x.val f).take 64) = row (entries u) :=
    fun {u caps} hg => by
      rw [row_by_place (members q) u _ fun j hj => by
        obtain ⟨n, h1, h2⟩ := hg.at hj
        rw [h1, (greeting_parts h2).1]; rfl]
      refine congrArg (fun l => row (entries l)) (funext fun j => ?_)
      split
      · rfl
      · exact (Option.not_isSome_iff_eq_none.1 (mt (hg.1 j).1 ‹_›)).symm
  simp only [branch_ok, bind_tc_ok]
  have first : graupel_reshare.Coordinator.greetings_loop0 ⟨0#usize, all⟩ x (.new U8) ⦃ v =>
      bytes v.val = (List.range #(members q)).flatMap fun f => (at' x.val f).take 64 ⦄ := by
    unfold graupel_reshare.Coordinator.greetings_loop0
    refine spec_mono (append_loop _ (fun f => (at' x.val f).take 64) 64 _ _ (fun _ => by simp) ?_ ?_)
      fun v hv => by rw [hv, show all.val = #(members q) by omega]; rfl
    · intro k it it' v hk hn hv
      obtain ⟨j, hj, e⟩ := exists_place (S := members q) (k := k.val) (by omega)
      have hk' : k.val < x.val.length := by simp only [Slice.length] at hl; omega
      have hv2 : v.val.length ≤ 64 * 256 := by
        have : v.val.length ≤ 0 + 64 * k.val := hv
        omega
      simp only [graupel_reshare.Coordinator.greetings_loop0.body, hn, bind_tc_ok, graupel_reshare.NONCE]
      step as ⟨y, hy⟩
      have e1 : at' x.val k.val = bytes y.val := by rw [at', getElem!_pos x.val k.val hk', hy]
      have e2 := sz j hj
      rw [e, e1, bytes_length] at e2
      step as ⟨z, hz⟩
      have : z.val.length ≤ 64 := by rw [hz]; simp
      step as ⟨v', hv'⟩
      exact ⟨_, rfl, by rw [‹v'.val = _›, bytes_append, hz, e1, ← bytes_take]; simp [List.slice]⟩
    · intro it it' v hn; simp [graupel_reshare.Coordinator.greetings_loop0.body, hn]
  refine spec_bind first fun v hv => ?_
  have hu := hv.trans (nonces hg)
  have hvl : v.val.length ≤ 2 ^ 16 := by
    rw [← bytes_length, hu, row_on_length hg.1]; omega
  have olds : ({j | (u (oldNo j)).isSome} : Finset Party) = q.signers :=
    Finset.ext fun j => by rw [mem_filter, and_iff_right (mem_univ _)]; exact (hg.1 _).trans old_mem
  refine spec_bind (C.hashes.run st.task st.signers.deref v.deref u (C.L.n q.new) (fun i => (hg.1 _).trans new_mem)
    (by rw [olds]; simpa [alloc.vec.Vec.deref] using h.2.2.1) (by simpa [alloc.vec.Vec.deref] using hu)) fun d hd => ?_
  let G (n : ℕ) : Bytes := ((members q).sort[n]?).elim [] fun k => bytes v.val ++ (peers q k).sort.flatMap fun j =>
    cutAt ((at' x.val (place (members q) j)).drop 64) 1568 (place (peers q j) k)
  have second := push_loop (fun (it, r) => graupel_reshare.Coordinator.greetings_loop1.body st.task d st.view st.signers st.old st.new
      st.threshold st.group st.keyed x v it r) (fun y => bytes y.val) G 0#usize all (by simp)
    (fun k it it' r _ hk hn hr => by
      obtain ⟨j, hj, e⟩ := exists_place (S := members q) (k := k.val) (by omega)
      simp only [graupel_reshare.Coordinator.greetings_loop1.body, hn, bind_tc_ok]
      step with capsules_to_spec h x { st with id := d } rfl rfl v.deref k j hj e.symm
        (by simpa [alloc.vec.Vec.deref] using hvl) hl sz as ⟨y, hy⟩
      step as ⟨r', hr'⟩
      refine ⟨_, _, rfl, hr', ?_⟩
      simp only [G, show k.val - (0#usize).val = place (members q) j by simp [e], sort_place hj, Option.elim_some]
      simpa [alloc.vec.Vec.deref] using hy)
    fun it it' r hn => by simp [graupel_reshare.Coordinator.greetings_loop1.body, hn]
  unfold graupel_reshare.Coordinator.greetings_loop1
  refine spec_bind second fun y hy => ok_of ⟨fun no => (no u caps hg).elim, fun u' caps' hg' => ⟨y, d, rfl, ?_,
    to_of hy (by simp; omega) fun k hk => ?_⟩⟩
  · obtain rfl : u' = u := entries_inj hg'.1 hg.1 (row_inj (by decide) ((nonces hg').symm.trans (nonces hg)))
    exact hd
  · simp only [G, sort_place hk, Option.elim_some]
    rw [hv, nonces hg']
    congr 1
    have := row_by_place (peers q k) (fun j => caps' j k) (fun n => ((peers q k).sort[n]?).elim [] fun j =>
      cutAt ((at' x.val (place (members q) j)).drop 64) 1568 (place (peers q j) k)) fun j hj => by
        obtain ⟨n, -, h2⟩ := hg'.at (peers_sub (mem_peers.1 hj))
        simp only [sort_place hj, Option.elim_some]
        rw [(greeting_parts h2).2, cut_row (on_peers.1 (hg'.2.1 j)) (mem_peers.2 (keyed_symm hk (mem_peers.1 hj)))]
    simp only [mem_peers] at this
    rw [← this, List.flatMap_def, List.flatMap_def, sort_eq_range _ (fun j =>
      cutAt ((at' x.val (place (members q) j)).drop 64) 1568 (place (peers q j) k)) _ fun j hj => by
        simp only [sort_place hj, Option.elim_some]]

theorem request_spec (k id old new) (signers : Slice U8) (a b : C.L.Place) (hk : Named C.X.toExt k id) (ho : Seats C.ek old a)
    (hn : Seats C.ek new b) (hs : signers.length ≤ 2 ^ 16) : @graupel_reshare.request C.X k old new signers ⦃ y =>
      bytes y.val = List.ofFn id ++ List.ofFn (C.named a) ++ List.ofFn (C.named b) ++ bytes signers.val ⦄ := by
  have := usize_big
  unfold graupel_reshare.request graupel.key.GroupKey.id
  simp only [bind_assoc_eq]
  step as ⟨v, hv⟩
  refine spec_bind (hk v.deref (by simpa [alloc.vec.Vec.deref] using hv)) fun d hd => ?_
  step as ⟨s, e⟩
  step as ⟨o, eo⟩
  step with committee_hash_spec C old a ho as ⟨d1, h1⟩
  step as ⟨s1, e1⟩
  step as ⟨o1, eo1⟩
  step with committee_hash_spec C new b hn as ⟨d2, h2⟩
  step as ⟨s2, e2⟩
  step as ⟨o2, eo2⟩
  have : o2.val.length = 192 := by simp [*]
  step as ⟨o3, eo3⟩
  rw [eo3, eo2, eo1, eo, e, e1, e2, ← hd, ← h1, ← h2]
  have a (z : Str 64#usize) : List.ofFn (dig z) = bytes z.val := ofFn_fixed 64 z.val (by simp)
  simp only [bytes_append, to_slice_val, a]
theorem start_spec (k id old new) (signers : Slice U8) (a b : C.L.Place) (hk : Named C.X.toExt k id) (ho : Seats C.ek old a)
    (hn : Seats C.ek new b) (hs : signers.length ≤ 2 ^ 16) :
    @graupel_reshare.Coordinator.start C.X k old new signers ⦃ out => match out with
      | .Ok (st, m) => ∃ S, bytes signers.val = numbers S ∧ C.Admitted k id ⟨a, id, S, b⟩ ∧ C.Leads st ⟨a, id, S, b⟩ ∧
          st.group = k ∧ bytes m.val = taskOf C.named ⟨a, id, S, b⟩
      | .Err e => e = .BadTask ∧ ∀ S, bytes signers.val = numbers S → ¬ C.Admitted k id ⟨a, id, S, b⟩ ⦄ := by
  have := usize_big
  unfold graupel_reshare.Coordinator.start
  refine spec_bind (request_spec k id old new signers a b hk ho hn hs) fun v hv => ?_
  refine spec_bind (task_decode_spec C k id old new v.deref a b hk ho hn) ?_
  have hv' : bytes v.deref.val = bytes v.val := by simp [alloc.vec.Vec.deref]
  rintro (y | e) hy
  swap
  · simp only [branch_err, bind_tc_ok, residual_err]
    exact ok_of ⟨hy.1, fun S hS => hy.2 id S (by rw [hv', hv, hS]; rfl)⟩
  obtain ⟨S, h1, h2, rfl, rfl, h5, h6⟩ := hy
  have hS : bytes signers.val = numbers S := by
    rw [hv', hv, taskOf] at h1; exact List.append_cancel_left h1
  have hsz := C.sizes b
  have hm := card_members (q := ⟨a, id, S, b⟩) hsz.2.2
  have l1 : y.signers.val.length = #S := by rw [← bytes_length, h5, numbers_length]
  have l2 : y.new.keys.val.length = C.L.n b := by
    have := congrArg List.length hn.2.2
    rwa [List.length_map, List.length_map, List.length_range] at this
  have := card_le S
  simp only [branch_ok, bind_tc_ok]
  step as ⟨n, hn'⟩
  have hn2 : n.val = #(members (⟨a, id, S, b⟩ : Request C.L)) := by rw [hm, hn']; simp [l1, l2]
  let G (n : ℕ) : List ℕ := ((members (⟨a, id, S, b⟩ : Request C.L)).sort[n]?).elim [] fun k =>
    ({j | (⟨a, id, S, b⟩ : Request C.L).Keyed k j} : Finset Number).sort.map (place (members (⟨a, id, S, b⟩ : Request C.L)))
  have main := push_loop (fun (it, r) => graupel_reshare.Coordinator.start_loop.body y.id y.old y.new.threshold y.new.order
      y.new.keys y.signers it r) (fun y => nats y.val) G 0#usize n (by simp)
    (fun k it it' r _ hk hn' hr => by
      obtain ⟨j, hj, e⟩ := exists_place (S := members (⟨a, id, S, b⟩ : Request C.L)) (k := k.val) (by omega)
      simp only [graupel_reshare.Coordinator.start_loop.body, hn', bind_tc_ok]
      refine spec_bind (keyed_spec C y k ⟨a, id, S, b⟩ j hn h5 hj e.symm) fun w hw => ?_
      have : r.val.length < Usize.max := by dsimp only at hm; omega
      step as ⟨r', hr'⟩
      refine ⟨_, _, rfl, hr', ?_⟩
      simp only [G, show k.val - (0#usize).val = place (members (⟨a, id, S, b⟩ : Request C.L)) j from e.symm,
        sort_place hj, Option.elim_some, hw])
    fun it it' r hn => by simp [graupel_reshare.Coordinator.start_loop.body, hn]
  unfold graupel_reshare.Coordinator.start_loop
  refine spec_bind main fun w hw => ?_
  step as ⟨t, ht⟩
  simp only [graupel.key.GroupKey.Insts.CoreCloneClone.clone, array_clone, bind_tc_ok, lift, core.clone.impls.CloneU8.clone]
  refine ok_of ⟨S, hS, h2, ⟨h2.1, h6, h5, by simp [l1], by simp [l2], by rw [ht, ← hn.1]; scalar_tac, ?_⟩, rfl, hv'.symm.trans h1⟩
  rw [hw, show n.val - (0#usize).val = _ from hn2]
  exact sort_eq_range _ _ G fun j hj => by simp only [G, sort_place hj, Option.elim_some]
end Lead

theorem coordinates (C : Setting) : C.Coordinates := by
  refine ⟨fun s => ?_, committee_hash_spec C, Lead.request_spec, Lead.start_spec, fun st q x h => ⟨Lead.greetings_spec h x,
    Lead.joined_spec h x, Lead.dealt_spec h x, Lead.fresh_spec h x, ?_, Lead.lists_spec h x⟩⟩
  · unfold graupel_reshare.kem_public_key
    refine spec_bind (C.kems.public_key s) fun v hv => ?_
    step*
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro _ (rfl | rfl) <;> exact Lead.weighed_spec h x
end Refine.GraupelReshare
