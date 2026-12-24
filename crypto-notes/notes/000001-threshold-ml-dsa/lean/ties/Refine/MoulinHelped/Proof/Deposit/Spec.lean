import Refine.MoulinHelped.Proof.Deal.Spec
import Refine.MoulinHelped.Proof.Deposit.Of
open Common Refine.Moulin MoulinMajority MoulinHelped
/-! # The deposit at a holder -/
noncomputable section
namespace Refine.Helped.Short
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_core moulin_majority moulin_helped
open Moulin.Engine (nth)
open Refine.Helped.Sign (AttemptIs Loaded ReadyAs)
open Refine.Helped.Sign (ReadyIn rested)
variable {G : Setup} {X : Tables} {b : sign.Batch} {H : Here G} {keep : OutputShares} {p : ReadyBatch}

/-- The batch of majority Moulin at a holder, before the deposit. -/
structure Batched (X : Tables) (b : sign.Batch) (H : Here G) (keep : OutputShares) (p : ReadyBatch) : Prop where
  ready : ∃ pub, ReadyAs .live pub b H keep p
  extra : HoldsBoth b.extra H.l.task.macCount (keep .macKeys)
  void : ∀ τ < H.l.task.attempts, p.image τ = none → keep (.nonce τ) = 0 ∧ keep (.cross τ) = 0 ∧ keep (.noise τ) = 0
  pad : keep .pad = padOver H.l.party H.l.task.parties H.own.streams .online
  named : H.NamedAt X .online
  last : H.l.n = 19 ∧ H.l.attempts = 0
/-- The pad and the term stand under names that a ready batch of majority Moulin does not read. -/
theorem ready_part {role pub} (h : ReadyAs role pub b H keep p) (x z : Vals) {c : channel.Channel} {e} (hc : ChannelIs role false 0 c (rested H)) :
    ReadyAs role pub { b with ch := c, extra := e } H (Function.update (Function.update keep .pad x) .part z) p := by
  have u (n) (hn : n ≠ .part ∧ n ≠ .pad) : Function.update (Function.update keep .pad x) .part z n = keep n :=
    (Function.update_of_ne hn.1 ..).trans (Function.update_of_ne hn.2 ..)
  refine ⟨⟨hc, h.task, h.past, h.keyed, h.key, h.table, h.params, h.difference, u .key ⟨nofun, nofun⟩ ▸ h.gram, u .key ⟨nofun, nofun⟩ ▸ h.s1⟩, h.count, h.beyond, fun τ w => ?_⟩
  have := h.attempts τ w
  generalize p.image τ = y at this ⊢; generalize b.attempts.val[τ] = a at this ⊢
  cases this with
  | none => exact .none
  | some a => exact .some ⟨a.image, a.shared, by unfold Gate.gateOf; rw [u (.nonce τ) ⟨nofun, nofun⟩, u (.cross τ) ⟨nofun, nofun⟩]; exact a.statistic,
      u (.noise τ) ⟨nofun, nofun⟩ ▸ a.coin, u (.nonce τ) ⟨nofun, nofun⟩ ▸ a.mask⟩
theorem last_fields (h : Loaded .live b H keep p) (hn : H.l.n = 19 ∧ H.l.attempts = 0) : H.l.fields = [termField H.l.task] := by
  obtain ⟨S, K, T, e⟩ := h.task
  rw [Link.fields, if_pos hn.2, hn.1, e]; rfl
theorem label_mask' : Labels deposit.MASK "mask" := by unfold deposit.MASK; exact names_toStr _ _
/-- The context of the deposit's pad, and the points after the deposit. -/
def depositContext (X : Tables) (H : Here G) (p : ReadyBatch) : Bytes :=
  List.ofFn (X.hashOf "mask" [H.l.sid, MoulinHelped.pack [(false, 2816)] (ofP fun n => slot p.maskedKey (n / 256) (n % 256))])
def afterDeposit (X : Tables) (H : Here G) (keep : OutputShares) (p : ReadyBatch) : OutputShares :=
  let keep := Function.update keep .pad (keep .pad + (H.padsOnAt X H.l.task.parties (depositContext X H p) - H.padsOnAt X H.l.task.parties H.l.sid))
  Function.update keep .part (depositShare H.l.task H.l.party p keep)
/-- The pad that the points hold is the pad on the session identifier. -/
theorem pad_rid (sd : Sound H.l.task) (hN : H.NamedAt X .online) (hm : H.l.party ∈ H.l.task.parties) :
    padOver H.l.party H.l.task.parties H.own.streams .online = H.padsOnAt X H.l.task.parties H.l.sid := by
  funext i
  rw [padOver, if_pos hm, Here.padsOnAt, List.filter_eq_self.2 fun _ _ => decide_eq_true hm, ← List.sum_toFinset _ (sort_nodup _ _), sort_toFinset,
    Finset.sum_apply, Finset.sum_apply]
  refine sum_congr rfl fun j hj => ?_
  have n := hN j ((sd.nodup.mem_erase_iff).2 ⟨ne_of_mem_erase hj, mem_partiesOf.2 (.inl (mem_of_mem_erase hj))⟩)
  by_cases c : H.l.party < j
  · simp only [if_pos c, one_mul, funext fun k => (n k).1, nth, Here.arcAt, if_true, drawnOf]
    split <;> rfl
  · simp only [if_neg c, Pi.neg_apply, neg_mul, one_mul, funext fun k => (n k).2, nth, Here.arcAt, if_true, drawnOf]
    split
    exacts [rfl, rfl]
theorem deposited_pad (t : MoulinHelped.Task G) (x : Vals) : depositProducts t p (Function.update keep .pad x) = depositProducts t p keep := by
  have u (n) (hn : n ≠ .pad) : Function.update keep .pad x n = keep n := Function.update_of_ne hn ..
  unfold depositProducts attemptProducts macTimes macOf imaged authenticated
  simp only [u .macKeys nofun, u .key nofun, fun τ => u (.cross τ) nofun, fun τ => u (.nonce τ) nofun, fun τ => u (.noise τ) nofun]
theorem context_spec (h : Loaded .live b H keep p) (hn : H.l.n ≠ 0) :
    deposit.deposit_context (X := X.ext) b ⦃ r => bytes r.val = depositContext X H p ⦄ := by
  have mx := h.ch.group.sound.max
  have df : Tags.Holds fpLaws b.difference.val 2816 fun n => slot p.maskedKey (n / 256) (n % 256) :=
    holds_p.2 ((Sign.below_tab.1 h.difference).congr fun i hi => dif_pos hi)
  unfold deposit.deposit_context
  simp only [Std.lift, bind_tc_ok]
  refine spec_bind (Side.write_spec (h := false) side_p (z := ofP fun n => slot p.maskedKey (n / 256) (n % 256)) (n := 2816)
    (by rw [deref_val]; exact (holds_in (b := false) (L := fpLaws)).1 df) (by omega)) fun v ev => ?_
  refine spec_mono (X.hash_spec label_mask' _) fun r e => ?_
  have s : bytes b.ch.session.val = H.l.sid := h.ch.session hn
  simp [e, depositContext, parts, s, ev]
theorem term_message {s f} (fs : H.l.fields = [.sum s f]) (hn : H.l.task.receivers = ∅) (y : Message G) :
    H.messageAt X y = if H.l.party ∈ s then MoulinHelped.pack f y.sum else [] := by
  rw [Here.messageAt, fs]
  split <;> simp [Field.senders, Here.entryAt, Here.tagsAt, *]
set_option maxHeartbeats 400000 in
/-- The deposit gives a ready batch, and a helper's term as its message. -/
theorem deposit_spec (h : Batched X b H keep p) {signers : Slice U8} (hs : nats signers.val = (H.l.task.signers.sort (· ≤ ·)).map G.point) :
    deposit.Ready.deposit (X := X.ext) b signers ⦃ r => let keep' := afterDeposit X H keep p
      bytes r.2.val = (if H.l.party ∈ H.l.task.signers then [] else H.messageAt X { sum := keep' .part }) ∧
      let o := additiveShares H.l.task H.l.party keep'
      ∃ pub, ReadyIn .live pub (GuardIs H.l.task o) r.1 H keep' p ∧
        if H.l.party ∈ H.l.task.signers then Signer .live r.1 H keep' o p ∧ r.1.guards.val ≠ [] else
          NoGuards r.1 ∧ r.1.batch.ch.listed.val = [] ∧ nats r.1.signers.val = placesOf H.l.task (H.l.task.signers.sort (· ≤ ·)) ⦄ := by
  obtain ⟨⟨pub, hb⟩, hx, void, pad, named, last⟩ := h
  have hc := hb.ch
  have sd : Sound H.l.task := hc.group.sound
  have mx := sd.max; have pl := hb.toLoaded.plain; have h32 := pl.2.2.1; have kl := Task.keepers_le sd.setup sd.task; have old := hb.toLoaded.old
  let x0 := keep .pad + (H.padsOnAt X H.l.task.parties (depositContext X H p) - H.padsOnAt X H.l.task.parties H.l.sid)
  have ex : x0 = H.padsOnAt X H.l.task.parties (depositContext X H p) := by simp only [x0]; rw [pad, pad_rid sd named old, add_sub_cancel]
  let z := depositShare H.l.task H.l.party p (Function.update keep .pad x0)
  let n : ℕ × ℕ := (512 + 2788 * H.l.task.attempts, (8 + 8 * #H.l.task.signers) * H.l.task.attempts)
  have n2 : n.2 ≤ 1032 * 32 := Nat.mul_le_mul (by omega) h32
  have n1 : n.1 ≤ 512 + 2788 * 32 := by simp only [n]; omega
  let H' := (rested H).sending { sum := z } ∅ false false .other
  have fs : H'.l.fields = [termField H.l.task] := last_fields (H := H') (b := b) (keep := keep) (p := p)
    ⟨hc.congr rfl rfl rfl rfl rfl rfl rfl fun _ => rfl, hb.task, hb.past, hb.keyed, hb.key, hb.table, hb.params, hb.difference, hb.gram, hb.s1⟩ last
  unfold deposit.Ready.deposit afterDeposit
  refine spec_bind (context_spec hb.toLoaded (by omega)) fun cx hcx => ?_
  refine spec_bind (field_spec (l := H'.l) hc.group pl.2.1 hb.count h32 hs) fun f hf => spec_bind (signers_places hc.group hs) fun ps ⟨hp, lp⟩ => ?_
  replace hp : nats ps.val = placesOf H.l.task (H.l.task.signers.sort (· ≤ ·)) := hp
  replace lp : ps.val.length = #H.l.task.signers := lp
  step as ⟨i1, e1⟩
  step as ⟨w, ew⟩
  refine spec_bind (products_spec hb hx void (by scalar_tac)) ?_
  rintro ⟨u, v⟩ ⟨U, V⟩
  obtain ⟨x, y, ee⟩ : ∃ x y, b.extra = (x, y) := ⟨_, _, rfl⟩
  rw [ee] at hx
  simp only [ee, core.mem.take, Pair.Insts.CoreDefaultDefault.default, secret.Secret.Insts.CoreDefaultDefault.default,
    alloc.vec.Vec.Insts.CoreDefaultDefault.default, bind_tc_ok, uncurry_apply_pair, secret_deref_mut, secret_deref, Std.lift, alloc.vec.Vec.deref_mut]
  refine spec_bind hc.group.dealers_spec fun dl hdl => spec_bind hc.group.olds_spec fun ol hol => ?_
  have ds : H.l.task.dealers ⊆ H.l.task.partyList := fun _ a => mem_olds.2 (dealers_subset _ (List.mem_toFinset.2 a))
  refine spec_bind (weigh_spec (b := false) hc (dealers_nodup _) ds (by rw [deref_val]; exact hdl) (v := alloc.vec.Vec.slice u) U) fun u1 U1 => ?_
  refine spec_bind (weigh_spec (b := true) hc (dealers_nodup _) ds (by rw [deref_val]; exact hdl) (v := alloc.vec.Vec.slice v) V) fun v1 V1 => ?_
  have keyed : (rested H).l.n ≠ 0 ∧ (rested H).Keyed := ⟨by show H.l.n ≠ 0; omega, hb.keyed rfl⟩
  let y0 : Vals := weightIn H.l.task.dealers.toFinset H.l.party • depositProducts H.l.task p keep
  refine spec_bind (hc.mask_holds keyed.2 (b := false) (L := fpLaws) side_p (s := H.l.task.parties) subset_rfl old hcx (by rw [deref_val]; exact hol)
    (z := y0) (n := n.1) ((holds_in (b := false) (L := fpLaws)).1 U1) (by omega)) fun u2 U2 => ?_
  refine spec_bind (hc.mask_holds keyed.2 (b := true) (L := fqLaws) side_q (s := H.l.task.parties) subset_rfl old hcx (by rw [deref_val]; exact hol)
    (z := y0) (n := n.2) ((holds_in (b := true) (L := fqLaws)).1 V1) (by omega)) fun v2 V2 => ?_
  replace U2 : HoldsIn fpLaws false u2.val n.1 z := U2.congr fun k hk => by simp only [z, depositShare, cut, deposited_pad, Function.update_self, ex]; rw [if_pos hk]; rfl
  replace V2 : HoldsIn fqLaws true v2.val n.2 z := V2.congr fun k hk => by simp only [z, depositShare, cut, deposited_pad, Function.update_self, ex]; rw [if_pos hk]; rfl
  have ks : H.l.task.signers.sort (· ≤ ·) ⊆ H.l.task.partyList := fun _ a => mem_olds.2 (H.l.task.keepers_old ((mem_sort _).1 a))
  refine spec_bind (hc.among (ls := H.l.task.signers.sort (· ≤ ·)) (fun _ a => List.mem_append_left _ (ks a)) (by rw [deref_val]; exact hp)) fun c ec => ?_
  replace ec : c = true ↔ H.l.party ∈ H.l.task.signers := by rw [ec]; simp [rested]
  split <;> rename_i k
  · replace k := ec.1 k
    refine spec_bind (weigh_spec (b := false) hc (sort_nodup _ _) ks (by rw [deref_val]; exact hp) (v := alloc.vec.Vec.slice x) (of_p hx.1)) fun x1 X1 => ?_
    refine spec_bind (weigh_spec (b := true) hc (sort_nodup _ _) ks (by rw [deref_val]; exact hp) (v := alloc.vec.Vec.slice y) (of_q hx.2)) fun y1 Y1 => ?_
    rw [sort_toFinset] at X1 Y1
    have o1 : additiveShares H.l.task H.l.party (Function.update (Function.update keep .pad x0) .part z) .macKeys = weightIn H.l.task.signers H.l.party • keep .macKeys := by
      rw [additiveShares, if_neg nofun, Function.update_of_ne (show Output.macKeys ≠ Output.part from nofun),
        Function.update_of_ne (show Output.macKeys ≠ Output.pad from nofun)]
    have o2 : additiveShares H.l.task H.l.party (Function.update (Function.update keep .pad x0) .part z) .part = z := by rw [additiveShares, if_pos rfl, Function.update_self]
    refine spec_bind (of_spec (o := additiveShares H.l.task H.l.party (Function.update (Function.update keep .pad x0) .part z)) (ready_part hb x0 z hc) lp (by rw [o1]; exact ⟨X1, Y1⟩)
      (by rw [o2]; exact ⟨(holds_in (b := false) (L := fpLaws)).2 U2, (holds_in (b := true) (L := fqLaws)).2 V2⟩) fun _ => ⟨rfl, rfl⟩) fun r ⟨_, a2, a3, a4, a5, a6⟩ => (spec_ok _).2 ⟨by rw [if_pos k]; rfl, pub, a3, ?_⟩
    rw [if_pos k]
    exact ⟨⟨a3.batch.toLoaded, a2 ▸ hp, ⟨_, k⟩, .inr ⟨rfl, k⟩, fun x c => if_neg c, a5, a6, a3.live⟩, a4⟩
  replace k := mt ec.2 k
  refine spec_bind (entry_spec (b := false) (L := fpLaws) side_p (n := n.1) (show HoldsIn fpLaws false (alloc.vec.Vec.deref ⟨u2⟩).val n.1 z by rw [deref_val]; exact U2) (by omega)) fun t1 T1 => ?_
  refine spec_bind (entry_spec (b := true) (L := fqLaws) side_q (n := n.2) (show HoldsIn fqLaws true (alloc.vec.Vec.deref ⟨v2⟩).val n.2 z by rw [deref_val]; exact V2) (by omega)) fun t2 T2 => ?_
  have l1 := congrArg List.length T1; have l2 := congrArg List.length T2
  rw [bytes_length, Byte.pack_length] at l1 l2
  simp only [Form.size, width, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at l1 l2
  refine spec_bind (Sign.extend_secret _ (fun _ => rfl) t1 _ (by rw [deref_val]; simp at l1 l2; omega)) fun t3 T3 => spec_bind (single_spec f _) fun g ⟨g1, g2⟩ => ?_
  have hm : MessageIs X .live H' H'.l.last g := by
    refine ⟨?_, ?_⟩
    · rw [FieldsAre, g1, fs]; exact .cons hf .nil
    · rw [g2, fs]
      refine .cons (fun _ _ => ?_) .nil
      rw [T3, bytes_append, deref_val, T1, T2, ← pack_pair]
      exact (if_pos pl.2.1).symm
  have fl : Flies .live H' := ⟨roundOk_session sd last.2 (.inl pl.2.1), by rw [fs]; simp [termField, isTagged], by rw [fs]; simp [termField, isTagged],
    by rw [fs]; simp [termField]⟩
  refine spec_bind ((hc.sending ..).send_spec fl (fun _ => sized_of_values (by rw [fs]; simp [termField])) hm) ?_
  rintro ⟨m, c⟩ ⟨em, rfl⟩
  simp only [uncurry_apply_pair, close_eq, deal_none, secret_new, bind_tc_ok]
  refine (spec_ok _).2 ⟨?_, pub, ⟨ready_part hb x0 z (hc.fields ..), rfl, .inl rfl, fun _ => ⟨rfl, rfl⟩⟩, ?_⟩
  · rw [if_neg k, em, Function.update_self, term_message (last_fields hb.toLoaded last) pl.2.1]
    exact term_message fs pl.2.1 _
  · rw [if_neg k]; exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, hp⟩
end Refine.Helped.Short
