import Refine.ChainRelay.Proof.AskerGive
/-! Remembered parts, the joining of a certificate, and the open ask that an answer meets. -/
namespace Refine.ChainRelay
open Aeneas Aeneas.Std Aeneas.Std.WP Result chain_relay Rust Refine.Maps
variable {L H : Type} {LI : layout.Layout L} {HI : ext.Hash H} {C : Spec.Conf} {r : core.Relay L H} {s : Spec.State}
  (now : core.time.Duration)

/-- Parts with their digests. -/
def toParts (l : List (Slice U8 × alloc.vec.Vec U8)) : List (Spec.Bytes × Spec.Bytes) := l.map fun x => (x.1.val, x.2.val)

theorem onPeer_self (s : Spec.State) (p : ℕ) : s.onPeer p (fun x => x) = s := by
  have : (fun x : Spec.Peer => x) = id := rfl
  simp [Spec.State.onPeer, this]
theorem peer_out {p : ℕ} (h : s.peers.length ≤ p) : s.peer p = {} := by
  simp [Spec.State.peer, List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

/-- The digest that is kept beside the vote does not show in the state. -/
theorem part_spec [Ext] (h : Rep LI HI C r s) (subject : Slice U8) (j : U32) : core.Relay.part LI HI r subject j ⦃ x =>
    x.1.map (fun y => (y.1.val, y.2.val)) = Spec.part s subject.val j.val ∧ Rep LI HI C x.2 s ⦄ := by
  unfold core.Relay.part Spec.part
  simp only [lift_eq, bind_tc_ok]
  split
  next c =>
    have : s.peers.length ≤ j.val := by rw [h.peers_len]; simpa using c
    exact (spec_ok _).2 ⟨by simp [peer_out this], h⟩
  next c =>
    have hp : j.val < r.peers.val.length := by simpa using c
    have hq : (place j).val < r.peers.val.length := by simpa using hp
    have ep : s.peer j.val = toPeer C r.peers.val[(place j).val] := by rw [h.peer hp]; simp
    rw [idx_eq _ _ hq, bind_tc_ok, ep]
    refine spec_bind (voted_spec C _ subject) fun o ho => ?_
    cases o with
    | none =>
      simp only [branch_none, bind_tc_ok, from_residual_eq, spec_ok]
      exact ⟨by rw [find_of_none ho.symm]; rfl, h⟩
    | some k =>
      have hk : k.val < r.peers.val[(place j).val].votes.val.length := by simpa [toPeer] using findIdx_lt ho.symm
      rw [find_of_findIdx ho.symm]
      simp only [branch_some, bind_tc_ok, idx_mut_eq _ _ hq, idx_mut_eq _ _ hk, Std.uncurry_apply_pair, vec_clone]
      refine spec_bind (Pₘ := fun d => d.val = (toVote C r.peers.val[(place j).val].votes.val[k.val]).digest) ?_
        fun d hd => ?_
      · unfold toVote
        cases r.peers.val[(place j).val].votes.val[k.val].digest with
        | none => exact spec_bind (bytes_deref_spec _) fun x e => e ▸ part_digest_spec h.fixed.hash _
        | some d => exact (spec_ok _).2 rfl
      refine spec_bind (bytes_clone_spec _) fun b hb => (spec_ok _).2 ⟨?_, ?_⟩
      · simp [toPeer, hb, hd, toVote]
      · refine (h.onPeer hp (by simp; rfl) (fun x => x) ?_).to (onPeer_self _ _)
        rw [ep]
        simp only [toPeer, alloc.vec.Vec.set_val_eq, map_set', place_val]
        congr 1
        simp only [place_val] at hd hk
        rw [show toVote C { r.peers.val[j.val].votes.val[k.val] with digest := some d } =
          (r.peers.val[j.val].votes.val.map (toVote C))[k.val]'(by simpa using hk) by simp [toVote] at hd ⊢; exact hd,
          List.set_getElem_self]

theorem flatten_le {α : Type} {l : List (List α)} {c : ℕ} (h : ∀ x ∈ l, x.length ≤ c) : l.flatten.length ≤ l.length * c := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have := h x (by simp)
    have := ih fun y hy => h y (by simp [hy])
    simp only [List.flatten_cons, List.length_append, List.length_cons, Nat.succ_mul]; omega

/-- A loop that appends g of each item. -/
theorem append_loop {T : Type} (l : Slice T) (g : T → List U8)
    (body : Span × alloc.vec.Vec U8 → Result (ControlFlow (Span × alloc.vec.Vec U8) (alloc.vec.Vec U8)))
    (out : alloc.vec.Vec U8) (hl : out.val.length + (l.val.map g).flatten.length ≤ Usize.max)
    (hs : ∀ (i : Usize) it it' (x : alloc.vec.Vec U8) (hi : i.val < l.val.length), nextOf it = .ok (some i, it') →
      x.val.length + (g l.val[i.val]).length ≤ Usize.max →
      body (it, x) ⦃ y => ∃ z, y = .cont (it', z) ∧ z.val = x.val ++ g l.val[i.val] ⦄)
    (hd : ∀ it it' x, nextOf it = .ok (none, it') → body (it, x) ⦃ y => y = .done x ⦄) :
    loop body (⟨0#usize, l.len⟩, out) ⦃ v => v.val = out.val ++ (l.val.map g).flatten ⦄ := by
  refine index_loop _ (fun k x => x.val = out.val ++ ((l.val.take k).map g).flatten) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' x hi e hx
    have hi : i.val < l.val.length := by simpa using hi
    have e1 : ((l.val.take (i.val + 1)).map g).flatten = ((l.val.take i.val).map g).flatten ++ g l.val[i.val] := by
      rw [List.take_succ_eq_append_getElem hi]; simp only [List.map_append, List.flatten_append]; simp
    have le : ((l.val.take (i.val + 1)).map g).flatten.length ≤ (l.val.map g).flatten.length := by
      conv_rhs => rw [← List.take_append_drop (i.val + 1) l.val, List.map_append, List.flatten_append, List.length_append]
      omega
    rw [e1, List.length_append] at le
    refine spec_mono (hs i it it' x hi e (by rw [hx, List.length_append]; omega)) fun y ⟨z, a, b⟩ => ⟨z, a, ?_⟩
    rw [b, hx, e1, List.append_assoc]
  · intro it it' x e hx
    exact spec_mono (hd it it' x e) fun y hy => ⟨x, hy, by simpa using hx⟩

theorem join_spec [Ext] (h : Rep LI HI C r s) (o : core.Offer) (ho : (toOffer o).Ok C)
    (parts : Slice (Slice U8 × alloc.vec.Vec U8)) (hl : parts.val.length ≤ 2 ^ 17)
    (hp : ∀ x ∈ toParts parts.val, x.1.length < 2 ^ 32 ∧ x.2.length ≤ 2 ^ 16) :
    core.join LI HI r.layout r.n o parts ⦃ x => x.map (·.val) = Spec.rebuild C (toOffer o) (toParts parts.val) ⦄ := by
  have mx := h.max
  obtain ⟨-, ⟨-, -, -, o1, o2⟩, o3, o4, -⟩ := ho
  simp only [toOffer, toShape] at o1 o2 o3 o4
  have e1 : (toParts parts.val).map (·.1) = parts.val.map (·.1.val) := by simp [toParts]
  have e2 : (toParts parts.val).map (·.2) = parts.val.map (·.2.val) := by simp [toParts]
  have l1 : (parts.val.map (·.1.val)).flatten.length ≤ 2 ^ 17 * 2 ^ 32 :=
    (flatten_le (c := 2 ^ 32) fun x hx => by
      rw [← e1] at hx; obtain ⟨y, a, rfl⟩ := List.mem_map.1 hx; exact (hp y a).1.le).trans (by simp; omega)
  have l2 : (parts.val.map (·.2.val)).flatten.length ≤ 2 ^ 17 * 2 ^ 16 :=
    (flatten_le (c := 2 ^ 16) fun x hx => by
      rw [← e2] at hx; obtain ⟨y, a, rfl⟩ := List.mem_map.1 hx; exact (hp y a).2).trans (by simp; omega)
  unfold core.join Spec.rebuild Spec.assemble core.join_loop0 core.join_loop1
  simp only [bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref, bind_tc_ok, e1, e2, to_vec_eq, same_eq]
  refine spec_bind (append_loop parts (·.2.val) _ _ (by simp only [alloc.vec.Vec.new]; simp; simp at l2; omega) ?_ ?_)
    fun all hall => ?_
  · intro i it it' x hi e hx
    simp only [core.join_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair, sidx_eq _ _ hi]
    generalize parts.val[i.val] = y at hx
    exact spec_bind (extend_spec _ _ (by simpa using hx)) fun z hz => (spec_ok _).2 ⟨z, rfl, by simpa using hz⟩
  · intro it it' x e
    simp [core.join_loop0.body, e]
  refine spec_bind (list_digest_spec h.fixed.hash _ _ _ (parts.val.map (·.2.val)) (by simpa using hall)) fun d hd => ?_
  simp only [deref_val, hd, decide_eq_true_eq]
  split
  next c =>
    rw [if_pos (by exact c)]
    step as ⟨x, hx, _⟩
    refine spec_bind (extend_spec _ _ (by simp [hx]; omega)) fun a ha => ?_
    have la : a.val.length ≤ 2 ^ 33 := by simp [ha, hx]; omega
    refine spec_bind (append_loop parts (·.1.val) _ _ (by omega) ?_ ?_) fun b hb => ?_
    · intro i it it' x hi e hx
      simp only [core.join_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair, sidx_eq _ _ hi]
      generalize parts.val[i.val] = y at hx
      refine spec_bind (bytes_deref_spec _) fun w ew => ?_
      subst ew
      exact spec_bind (extend_spec _ _ (by simpa using hx)) fun z hz => (spec_ok _).2 ⟨z, rfl, hz⟩
    · intro it it' x e
      simp [core.join_loop1.body, e]
    have lb : b.val.length ≤ 2 ^ 33 + 2 ^ 49 := by rw [hb, List.length_append]; omega
    refine spec_bind (bytes_len_spec _) fun n hn => ?_
    step as ⟨t, ht⟩
    step as ⟨y, hy, _⟩
    have ly : y.val.length ≤ 2 ^ 32 := by simp [hy]; omega
    refine spec_bind (extend_spec _ _ (by omega)) fun all2 h2 => ?_
    refine spec_bind (bytes_len_spec _) fun n2 hn2 => ?_
    have eall : all2.val = o.subject.val ++ (o.frame.val.take o.shape.head.val ++ (parts.val.map (·.1.val)).flatten ++
        o.frame.val.drop (o.frame.val.length - o.shape.tail.val)) := by simp [h2, hb, ha, hx, hy, ht, hn]
    have : n2.val ≤ all2.val.length := by simp [eall, hn2]
    step as ⟨body, hbody, _⟩
    have eb : body.val = o.frame.val.take o.shape.head.val ++ (parts.val.map (·.1.val)).flatten ++
        o.frame.val.drop (o.frame.val.length - o.shape.tail.val) := by simp [hbody, eall, hn2]
    have lbody : body.val.length ≤ 2 ^ 50 := by rw [eb]; simp only [List.length_append, List.length_take, List.length_drop]; omega
    refine spec_bind (h.fixed.serves.restore body lbody) fun q hq => ?_
    simp only [toOffer, toShape, ← eb]
    match q, hq with
    | none, hq => simp [Ordered] at hq; simp [hq]
    | some c, hq =>
      simp only [branch_some, bind_tc_ok]
      refine spec_bind (other_spec hq rfl) fun a ha => ?_
      rcases a with _ | z
      · simp only [bind_tc_ok]
        exact spec_bind (bytes_from_vec_spec _) fun m hm => (spec_ok _).2 (by rw [ha]; simp [hm, eall, eb])
      · have : z.val.length ≤ 2 ^ 60 := h.fixed.fits.layout.restore _ _ ha lbody
        refine spec_bind (extend_spec _ _ (by simp; omega)) fun u hu => ?_
        exact spec_bind (bytes_from_vec_spec _) fun m hm => (spec_ok _).2 (by rw [ha]; simp [hm, hu])
  next c => rw [if_neg (by exact c)]; simp

/-- The offer that an open ask names. -/
theorem openAsk_lt {p : ℕ} {d : Spec.Bytes} {w k : ℕ} (e : Spec.openAsk s p d = some (w, k)) :
    w < s.wants.length ∧ k < (s.want w).offers.length ∧ ((s.want w).offer k).peer = p := by
  obtain ⟨slot, -, e⟩ := List.exists_of_findSome?_eq_some e
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at e
  obtain ⟨w', a, k', b, rfl, rfl⟩ := e
  obtain ⟨hk, hp, -⟩ := List.findIdx?_eq_some_iff_getElem.1 b
  refine ⟨findIdx_lt a, hk, ?_⟩
  simp only [decide_eq_true_eq] at hp
  simp [Spec.Want.offer, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, hp.1]

theorem open_in_spec [Ext] (h : Rep LI HI C r s) (up : Spec.Rising s) (x : wire.Slot) (p : U32) (d : Slice U8) :
    core.Relay.open_in LI HI r x p d ⦃ o => o.map (fun y => (y.1.val, y.2.val)) = (do
      let w ← s.wanted (toSlot x)
      let k ← (s.want w).offers.findIdx? fun o => o.peer = p.val ∧ o.opened.isSome ∧ o.digest = d.val
      some (w, k)) ⦄ := by
  unfold core.Relay.open_in
  refine spec_bind (wanted_spec h up x) fun o ho => ?_
  rw [← ho]
  cases o with
  | none => simp
  | some w =>
    have hw : w.val < r.wants.val.length := by rw [← h.wants_len]; exact findIdx_lt ho.symm
    simp only [branch_some, bind_tc_ok, idx_eq _ _ hw, iter_eq, Option.map_some, Option.bind_eq_bind, Option.bind_some,
      h.want hw]
    refine spec_bind (position_spec _ _ (fun o => decide ((toOffer o).peer = p.val ∧ (toOffer o).opened.isSome ∧
      (toOffer o).digest = d.val)) _ fun o _ => ?_) fun ⟨k, _⟩ hk => ?_
    · by_cases c : o.peer.val = p.val <;> cases e : o.open <;>
        simp [core.Relay.open_in.closure.Insts.CoreOpsFunctionFnMutTupleSharedOfferBool.call_mut,
          core.Relay.open_in.closure.Insts.CoreOpsFunctionFnTupleSharedOfferBool.call, same_eq, toOffer, peer_eq, c, e,
          core.option.Option.is_some]
    rw [deref_val] at hk
    rw [show (toWant r.wants.val[w.val]).offers = r.wants.val[w.val].offers.val.map toOffer from rfl, List.findIdx?_map]
    erw [← hk]
    cases k <;> simp

theorem open_ask_spec [Ext] (h : Rep LI HI C r s) (up : Spec.Rising s) (p : U32) (d : Slice U8) :
    core.Relay.open_ask LI HI r p d ⦃ o =>
    o.map (fun y => (y.1.val, y.2.val)) = Spec.openAsk s p.val d.val ⦄ := by
  unfold core.Relay.open_ask Spec.openAsk
  have eg : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice core.PeerState) r.peers.deref (place p) =
      ok r.peers.val[p.val]? := by simp [core.slice.Slice.get, core.slice.index.Usize.get]
  simp only [lift_eq, bind_tc_ok, eg]
  by_cases hp : p.val < r.peers.val.length
  swap
  · rw [List.getElem?_eq_none (by omega), peer_out (by rw [h.peers_len]; omega)]; simp
  rw [List.getElem?_eq_getElem hp, h.peer hp]
  simp only [branch_some, bind_tc_ok, toPeer]
  generalize r.peers.val[p.val].announced = l
  unfold core.Relay.open_ask_loop
  refine index_loop _ (fun k o => o.map (fun y => (y.1.val, y.2.val)) = ((l.val.take k).map toSlot).findSome? fun slot => do
      let w ← s.wanted slot
      let k ← (s.want w).offers.findIdx? fun o => o.peer = p.val ∧ o.opened.isSome ∧ o.digest = d.val
      some (w, k)) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' o hi e ho
    have hi : i.val < l.val.length := by simpa using hi
    rw [List.take_succ_eq_append_getElem hi, List.map_append, List.findSome?_append, ← ho]
    simp only [core.Relay.open_ask_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, idx_eq _ _ hi]
    cases o with
    | none => exact spec_bind (open_in_spec h up _ p d) fun y hy => (spec_ok _).2 ⟨_, rfl, by simpa using hy⟩
    | some _ => exact (spec_ok _).2 ⟨_, rfl, rfl⟩
  · intro it it' o e ho
    simp only [core.Relay.open_ask_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, by simpa using ho⟩

end Refine.ChainRelay
