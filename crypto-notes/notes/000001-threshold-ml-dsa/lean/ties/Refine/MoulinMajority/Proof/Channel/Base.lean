import Refine.MoulinMajority.Proof.Labels
import Refine.MoulinMajority.Proof.Wire.Landed
import Refine.MoulinMajority.Statement.Values
import Rust.MoulinMajority.Funs.Channel
open Common
/-! # The small calls of channel.rs -/
noncomputable section
namespace Refine.Moulin
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_core moulin_majority
open Moulin.Engine (nth)
variable {G : MoulinMajority.Setup} (X : Tables) {g : group.Group} {t : MoulinMajority.Task G} {role : Role} {early : Bool} {skew : ℕ} {ch : channel.Channel} {H H' : Here G}
  {F : Type} {I : field.Scalar F} {b : Bool} {L : Laws I (MoulinMajority.modulus b)}

theorem entry_spec (S : Side L b) {v : Slice F} {n : ℕ} {z : MoulinMajority.Vals} (h : HoldsIn L b v.val n z) (hn : 44 * n ≤ Usize.max) :
    channel.entry I v ⦃ r => bytes (show alloc.vec.Vec U8 from r).val = MoulinMajority.pack [(b, n)] z ⦄ := by
  unfold channel.entry
  exact spec_bind (S.write_spec h hn) fun _ e => (spec_ok _).2 e
theorem empty_eq : channel.empty = ok (alloc.vec.Vec.new U8) := rfl
@[step] theorem single_spec (c : wire.Field) (e : alloc.vec.Vec U8) : channel.single c e ⦃ r => r.1.val = [c] ∧ r.2.val = [e] ⦄ := by
  unfold channel.single
  step as ⟨a, ha⟩
  step as ⟨c', hc⟩
  exact ⟨ha, hc⟩
/-- The stream of a seed, for the read number n of the call. -/
theorem source_spec (seed : Array U8 64#usize) (n : U64) :
    channel.source (X := X.ext) seed n ⦃ r => Opens r (X.gOf "source" [bytes seed.val, [], MoulinMajority.le 8 n.val]) ⦄ := by
  unfold channel.source
  simp only [Std.lift, bind_tc_ok]
  refine spec_mono (X.g_spec label_source _) fun r e => ?_
  simpa [parts, u64_to_le, show (Std.Array.empty U8).val = [] from rfl] using e
theorem hash_hashed {l : Str} {s : String} (h : Labels l s) (p : Slice (Slice U8)) :
    hash.hash (X := X.core) l p ⦃ r => bytes r.val = hashed X s (parts p.val) ⦄ :=
  spec_mono (X.hash_spec h p) fun _ e => e ▸ bytes_arr ..
@[step] theorem same_spec (a c : Slice U8) : channel.same a c ⦃ r => r = true ↔ bytes a.val = bytes c.val ⦄ := by
  unfold channel.same channel.same_loop
  step as ⟨d, hd⟩
  step as ⟨n, hn⟩
  have hn : n.val = min a.val.length c.val.length := by rw [hn]; simp
  refine spec_bind (index_loop _ (fun k (x : U8) => x.val = 0 ↔ a.val.length = c.val.length ∧ a.val.take k = c.val.take k)
    (fun x => x.val = 0 ↔ a.val = c.val) 0#usize n d (by simp) ?_ ?_ ?_) fun x hx => ?_
  · by_cases e : a.val.length = c.val.length
    · have : (a.len != c.len) = false := by simp [UScalar.eq_equiv, e]
      simp [hd, this, e]
    · have : (a.len != c.len) = true := by simp [e]
      simp [hd, this, e]
  · intro i it it' x hi e h
    have h1 : i.val < a.val.length := by omega
    have h2 : i.val < c.val.length := by omega
    simp only [channel.same_loop.body, e, bind_tc_ok]
    step as ⟨y, hy⟩
    step as ⟨z, hz⟩
    simp only [Std.lift, bind_tc_ok, spec_ok]
    refine ⟨_, rfl, ?_⟩
    have o : (x ||| (y ^^^ z)).val = 0 ↔ x.val = 0 ∧ y = z := by
      rw [UScalar.val_or, Nat.or_eq_zero_iff, UScalar.val_xor, Nat.xor_eq_zero_iff, UScalar.eq_equiv]
    rw [o, h, List.take_succ_eq_append_getElem h1, List.take_succ_eq_append_getElem h2, ← hy, ← hz, and_assoc]
    refine and_congr_right fun e => ⟨fun ⟨u, v⟩ => by rw [u, v], fun u => ?_⟩
    simpa using List.append_inj' u rfl
  · intro it it' x e h
    simp only [channel.same_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, h.trans ⟨fun ⟨u, v⟩ => ?_, fun u => by simp [u]⟩⟩
    rwa [List.take_of_length_le (by omega), List.take_of_length_le (by omega)] at v
  · step as ⟨y, hy⟩
    step as ⟨z, hz⟩
    rw [hz, hy, bytes_inj, ← hx]; simp [UScalar.eq_equiv]
@[step] theorem lower_first_spec (a c : Usize) : channel.lower_first a c ⦃ r => r.val = if a.val < c.val then [a, c] else [c, a] ⦄ := by
  unfold channel.lower_first
  split
  · rw [spec_ok, if_pos (by scalar_tac)]; rfl
  · rw [spec_ok, if_neg (by scalar_tac)]; rfl
theorem require_eq (p : Bool) (a : Abort) : moulin_majority.require p a = ok (if p then .Ok () else .Err a) := by cases p <;> rfl

variable {X}
/-- ChannelIs reads these parts of the state alone. -/
theorem ChannelIs.congr (h : ChannelIs role early skew ch H) (ht : H'.l.task = H.l.task) (hs : H'.l.party = H.l.party) (hn : H'.l.n = H.l.n)
    (hr : H'.l.sid = H.l.sid) (hd : H'.l.digest = H.l.digest) (h0 : H'.l.start = H.l.start) (hk : H'.keys = H.keys)
    (hu : early → H'.runs = H.runs) : ChannelIs role early skew ch H' :=
  ⟨ht ▸ h.group, by rw [ht, hs]; exact h.member, by rw [ht, hs]; exact h.me, by rw [hn, hr]; exact h.session, by rw [hn, hd]; exact h.view,
    by rw [hn, h0]; exact h.round, h.small, by rw [ht, hs, hk]; exact h.keys, by rw [ht, hs, hk]; exact h.own,
    fun a e => by rw [ht, hs, hu e]; exact h.runs a e, h.erased, h.tail⟩
theorem ChannelIs.sending (h : ChannelIs role early skew ch H) (y e a s p) : ChannelIs role early skew ch (H.sending y e a s p) := h.congr rfl rfl rfl rfl rfl rfl rfl fun _ => rfl
theorem afterAt_eq (x : MoulinMajority.Cut G) (common : Bytes) (hn : H.l.n ≠ 0) (o : Host) :
    (H.afterAt X o x common).keys = H.keys ∧ (H.afterAt X o x common).runs = H.runs ∧ (H.afterAt X o x common).named = H.named ∧
      ∃ k, (H.afterAt X o x common).l = { H.linkAt X x common with taken := k } := by
  unfold Here.afterAt Here.tailAt
  simp only [show (H.landingAt X x common).n = H.l.n from rfl, if_neg hn]
  exact ⟨trivial, trivial, trivial, _, rfl⟩
theorem afterAt_link (x : MoulinMajority.Cut G) (common : Bytes) (o : Host) : ∃ k, (H.afterAt X o x common).l = { H.linkAt X x common with taken := k } := by
  unfold Here.afterAt Here.tailAt
  dsimp only
  split <;> exact ⟨_, rfl⟩
/-- The tail of a reply past the first changes nothing that the channel holds. -/
theorem ChannelIs.afterAt {x : MoulinMajority.Cut G} {common : Bytes} (h : ChannelIs role early skew ch { H with l := H.linkAt X x common })
    (hn : H.l.n ≠ 0) (o : Host) : ChannelIs role early skew ch (H.afterAt X o x common) := by
  obtain ⟨a, c, -, k, e⟩ := afterAt_eq (X := X) x common hn o
  exact h.congr (by rw [e]) (by rw [e]) (by rw [e]) (by rw [e]) (by rw [e]) (by rw [e]) a fun _ => c
theorem ChannelIs.fields (h : ChannelIs role early skew ch H) (fs ls) : ChannelIs role early skew { ch with fields := fs, listed := ls } H := ⟨h.group, h.member, h.me, h.session, h.view, h.round, h.small, h.keys, h.own, h.runs, h.erased, h.tail⟩
theorem ChannelIs.is_party (h : ChannelIs role early skew ch H) : ch.is_party ⦃ r => r = decide (role ≠ .follower) ⦄ := by
  unfold channel.Channel.is_party
  refine spec_bind h.group.size_spec fun n hn => (spec_ok _).2 ?_
  have := h.me; have := placeOf_lt h.member
  by_cases r : role = .follower
  · rw [if_pos r] at *; simp [*, UScalar.lt_equiv]
  · rw [if_neg r] at *; simp [*, UScalar.lt_equiv]
theorem ChannelIs.among (h : ChannelIs role early skew ch H) {ps : Slice Usize} {ls : List (MoulinMajority.Party G)} (hl : ls ⊆ partyList H.l.task)
    (e : nats ps.val = placesOf H.l.task ls) : ch.among ps ⦃ r => r = decide (role ≠ .follower ∧ H.l.party ∈ ls) ⦄ := by
  unfold channel.Channel.among
  refine spec_mono (has_spec _ _) fun r u => ?_
  rw [e, h.me] at u
  by_cases c : role = .follower
  · rw [if_pos c] at u; simpa [c, size_not_mem hl] using u
  · rw [if_neg c, placeOf_mem h.member] at u; cases r <;> simp_all
theorem ChannelIs.me_eq (h : ChannelIs role early skew ch H) (hr : role ≠ .follower) : ch.me.val = placeOf H.l.task H.l.party := by rw [h.me, if_neg hr]
theorem arcAt_congr (ht : H'.l.task = H.l.task) (hs : H'.l.party = H.l.party) (hr : H'.l.sid = H.l.sid) (hk : H'.keys = H.keys)
    (hu : H'.runs = H.runs) : H'.arcAt X = H.arcAt X := by
  funext o i j u n
  simp only [Here.arcAt, MoulinMajority.Link.streamId, ht, hs, hr, hk, hu]
/-- The streams of a state are those of its keys after the first reply, and they stand while the keys do. -/
theorem named_first {x : MoulinMajority.Cut G} {common : Bytes} (s : Sound H.l.task) (h0 : H.l.n = 0) (o : Host) : (H.afterAt X o x common).Named X := by
  intro j hj u n
  have _ := s
  let H1 := Here.keyedAt X { H with l := H.linkAt X x common } o.seed x
  have e : H.afterAt X o x common = { H1 with
      l := (H.afterAt X o x common).l, handed := (H.afterAt X o x common).handed, dith := (H.afterAt X o x common).dith
      wide := (H.afterAt X o x common).wide, past := (H.afterAt X o x common).past
      named := fun j => if j ∈ (H1.l.task.partyList ++ H1.l.task.receiverList).erase H1.l.party then some (H1.arcAt X j H1.l.party j, H1.arcAt X j j H1.l.party) else none } := by
    unfold Here.afterAt Here.tailAt
    simp only [show (H.landingAt X x common).n = H.l.n from rfl, if_pos h0]
    rfl
  obtain ⟨k, el⟩ := afterAt_link (X := X) (H := H) x common o
  rw [arcAt_congr (H := H1) (by rw [el]; rfl) (by rw [el]; rfl) (by rw [el]; rfl) (by rw [e]) (by rw [e])]
  rw [el] at hj ⊢
  rw [e]
  simp only [Here.own]
  rw [if_pos (show j ∈ (H1.l.task.partyList ++ H1.l.task.receiverList).erase H1.l.party from hj)]
  exact ⟨rfl, rfl⟩
theorem Here.Named.congr (h : H.Named X) (ht : H'.l.task = H.l.task) (hs : H'.l.party = H.l.party) (hr : H'.l.sid = H.l.sid) (hk : H'.keys = H.keys)
    (hu : H'.runs = H.runs) (hm : H'.named = H.named) : H'.Named X := by
  intro j hj u n
  rw [arcAt_congr ht hs hr hk hu, hs]
  rw [ht, hs] at hj
  simpa only [Here.own, hm] using h j hj u n
theorem Here.Named.afterAt {x : MoulinMajority.Cut G} {common : Bytes} (h : H.Named X) (hn : H.l.n ≠ 0) (o : Host) : (H.afterAt X o x common).Named X := by
  obtain ⟨a, c, d, k, e⟩ := afterAt_eq (X := X) x common hn o
  exact h.congr (by rw [e]; rfl) (by rw [e]; rfl) (by rw [e]; exact if_neg hn) a c d

theorem channel_new (g : group.Group) (me : Usize) (keys : alloc.vec.Vec U8) : channel.Channel.new g me keys = ok
    { group := g, me, session := Array.repeat 64#usize 0#u8, view := Array.repeat 64#usize 0#u8, round := 1#usize, pair_keys := keys
      tail := alloc.vec.Vec.new _
      session_keys := alloc.vec.Vec.new _
      fields := alloc.vec.Vec.new _, listed := alloc.vec.Vec.new _ } := by
  simp [channel.Channel.new]
/-- A new channel, before the first message. -/
theorem new_live (hg : GroupIs g H.l.task) (hs : H.l.party ∈ partyList H.l.task) {me : Usize} (e : me.val = placeOf H.l.task H.l.party)
    (h0 : H.l.n = 0 ∧ H.l.start = 0) {keys : alloc.vec.Vec U8} (hl : keys.val.length = 64 * (partyList H.l.task).length)
    (hk : ∀ j ∈ partyList H.l.task, j ≠ H.l.party → H.keys j ≠ [] → blockAt 64 (placeOf H.l.task j) (bytes keys.val) = H.keys j)
    (ho : H.keys H.l.party = [] → blockAt 64 (placeOf H.l.task H.l.party) (bytes keys.val) = List.replicate 64 0) :
    channel.Channel.new g me keys ⦃ r => ChannelIs .live false 0 r H ∧ Closed r ⦄ := by
  rw [channel_new, spec_ok]
  exact ⟨⟨hg, hs, e, fun u => absurd h0.1 u, fun u => absurd h0.1 u, by simp [h0.1, h0.2], by simp, ⟨hl, hk⟩, fun _ => ho, by simp,
    fun _ => rfl, rfl⟩, rfl⟩
theorem follower_spec (hg : GroupIs g H.l.task) (hs : H.l.party ∈ partyList H.l.task) (h0 : H.l.n = 0 ∧ H.l.start = 0) :
    channel.Channel.follower g ⦃ r => ChannelIs .follower false 0 r H ∧ Closed r ⦄ := by
  unfold channel.Channel.follower
  refine spec_bind hg.size_spec fun n hn => ?_
  rw [secret_new, bind_tc_ok, channel_new, spec_ok]
  exact ⟨⟨hg, hs, hn, fun u => absurd h0.1 u, fun u => absurd h0.1 u, by simp [h0.1, h0.2], by simp, rfl, by simp, by simp,
    fun _ => rfl, rfl⟩, rfl⟩
theorem key_val : committee.KEY.val = 64 := by simp [committee.KEY]
theorem blockAt_slice (v : List U8) (p : ℕ) : bytes (v.slice (64 * p) (64 * (p + 1))) = blockAt 64 p (bytes v) := by
  rw [bytes_slice, blockAt]; congr 1; omega
theorem blockAt_set (v s : List U8) (hs : s.length = 64) {p : ℕ} (hp : 64 * (p + 1) ≤ v.length) (k : ℕ) :
    blockAt 64 k (bytes (v.setSlice! (64 * p) s)) = if k = p then bytes s else blockAt 64 k (bytes v) := by
  unfold blockAt
  rw [← bytes_drop, ← bytes_take, ← bytes_drop, ← bytes_take]
  split
  · subst k; congr 1
    refine List.ext_getElem (by simp; omega) fun i h1 h2 => ?_
    simp [List.setSlice!, show min (64 * p) v.length = 64 * p by omega, show min s.length (v.length - 64 * p) = 64 by omega,
      show i < 64 by omega, h2]
  · congr 1
    refine List.ext_getElem (by simp) fun i h1 h2 => ?_
    have : i < 64 := by simp at h2; omega
    simp only [List.setSlice!, List.getElem_take, List.getElem_drop, List.getElem_append, List.length_append, List.length_take,
      show min (64 * p) v.length = 64 * p by omega, show min s.length (v.length - 64 * p) = 64 by omega]
    split_ifs <;> first | rfl | omega | (congr 1; omega)
/-- Writing one key for each partner at its place. -/
theorem write_keys {t : MoulinMajority.Task G} {i : MoulinMajority.Party G} {partners : alloc.vec.Vec Usize} (hp : nats partners.val = placesOf t (t.partners i))
    (y : MoulinMajority.Party G → Bytes) {keys : alloc.vec.Vec U8} (hl : keys.val.length = 64 * (partyList t).length) (body)
    (hs : ∀ (k : Usize) it it' (z : alloc.vec.Vec U8) (hk : k.val < (t.partners i).length), nextOf it = ok (some k, it') →
      z.val.length = 64 * (partyList t).length → ∀ hq : k.val < partners.val.length, partners.val[k.val].val < (partyList t).length →
      body (it, z) ⦃ r => ∃ (z' : alloc.vec.Vec U8) (w : List U8), r = .cont (it', z') ∧ w.length = 64 ∧ bytes w = y (t.partners i)[k.val] ∧
        z'.val = z.val.setSlice! (64 * partners.val[k.val].val) w ⦄)
    (hd : ∀ it it' z, nextOf it = ok (none, it') → body (it, z) ⦃ r => r = .done z ⦄) :
    loop body (⟨0#usize, partners.len⟩, keys) ⦃ (r : alloc.vec.Vec U8) => r.val.length = 64 * (partyList t).length ∧
      ∀ j ∈ t.partners i, blockAt 64 (placeOf t j) (bytes r.val) = y j ⦄ := by
  have n : partners.val.length = (t.partners i).length := by simpa [placesOf] using congrArg List.length hp
  refine index_loop _ (fun k (z : alloc.vec.Vec U8) => z.val.length = 64 * (partyList t).length ∧
    ∀ j ∈ (t.partners i).take k, blockAt 64 (placeOf t j) (bytes z.val) = y j) _ 0#usize partners.len _ (by simp) ⟨hl, by simp⟩ ?_ ?_
  · rintro k it it' z hk e ⟨h1, h2⟩
    have hq : k.val < partners.val.length := by simpa using hk
    have ey : partners.val[k.val].val = placeOf t (t.partners i)[k.val] := by
      have := congrArg (·[k.val]?) hp
      simpa only [nats_at hq, placesOf, List.getElem?_map, List.getElem?_eq_getElem (n ▸ hq), Option.map_some, Option.some.injEq] using this
    have m := partners_sub (List.getElem_mem (n ▸ hq))
    have lt := placeOf_lt m
    refine spec_mono (hs k it it' z (n ▸ hq) e h1 hq (ey ▸ lt)) ?_
    rintro _ ⟨z', w, rfl, w1, w2, w3⟩
    refine ⟨_, rfl, by simp [w3, h1], fun j hj => ?_⟩
    rw [w3, blockAt_set _ _ w1 (by omega), ey]
    rw [List.take_succ_eq_append_getElem (n ▸ hq), List.mem_append, List.mem_singleton] at hj
    split
    · rw [w2, placeOf_inj m (Eq.symm ‹_›)]
    · exact h2 j (hj.resolve_right fun u => ‹¬ _› (by rw [u]))
  · rintro it it' z e ⟨h1, h2⟩
    refine spec_mono (hd it it' z e) ?_
    rintro _ rfl
    exact ⟨_, rfl, h1, by rwa [List.take_of_length_le (by simp [n])] at h2⟩
theorem replay_spec (hg : GroupIs g H.l.task) (hs : H.l.party ∈ partyList H.l.task) {me : Usize} (e : me.val = placeOf H.l.task H.l.party)
    (h0 : H.l.n = 0 ∧ H.l.start = 0) {shown : Slice U8} (hl : 64 * (H.l.task.partners H.l.party).length ≤ shown.val.length)
    (hk : ∀ k (hk : k < (H.l.task.partners H.l.party).length), H.runs (H.l.task.partners H.l.party)[k] = blockAt 64 k (bytes shown.val)) :
    channel.Channel.replay g me shown ⦃ r => ChannelIs .replay true 0 r H ∧ Closed r ⦄ := by
  have mx := hg.sound.max; have := hg.sound.size_le; have kv := key_val
  unfold channel.Channel.replay channel.Channel.replay_loop
  refine spec_bind (hg.partners_spec hs e) fun p hp => spec_bind hg.size_spec fun n hn => ?_
  step as ⟨m, hm⟩
  step as ⟨v, hv, lv⟩
  simp only [secret_new, bind_tc_ok]
  refine spec_bind (write_keys hp H.runs (by rw [← hn, ← kv, ← hm]; simpa using lv) _ ?_ ?_) fun k ⟨k1, k2⟩ => ?_
  · intro k it it' z hk' w lz hq lt
    simp only [channel.Channel.replay_loop.body, w, secret_deref_mut, bind_tc_ok]
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    step as ⟨i4, hi4⟩
    step as ⟨s, back, hs1, l1, hb⟩
    step as ⟨i5, hi5⟩
    step as ⟨i6, hi6⟩
    step as ⟨i7, hi7⟩
    step as ⟨s1, hs2, l2⟩
    rw [kv] at hi1 hi4 hi5 hi7
    have l3 : s1.val.length = 64 := by scalar_tac
    have l4 : s.length = s1.length := by scalar_tac
    step as ⟨s2, hs3⟩
    refine ⟨back s2, s1.val, rfl, l3, ?_, by rw [hb, hs3, hi1, hi]; simp [alloc.vec.Vec.setSlice!]; rfl⟩
    rw [hk _ hk', hs2, hi5, hi7, hi6, blockAt_slice]
  · intro it it' z w
    simp only [channel.Channel.replay_loop.body, w, bind_tc_ok]; exact (spec_ok _).2 rfl
  · rw [channel_new, bind_tc_ok, spec_ok]
    exact ⟨⟨hg, hs, e, fun u => absurd h0.1 u, fun u => absurd h0.1 u, by simp [h0.1, h0.2], by simp, rfl, by simp, fun _ _ => ⟨k1, k2⟩,
      by simp, rfl⟩, rfl⟩
/-- The copy that a finished batch keeps counts its rounds anew. -/
theorem ChannelIs.rest_spec (h : ChannelIs role early skew ch H) :
    ch.rest ⦃ r => ChannelIs role false 0 r { H with l := { H.l with start := H.l.n } } ∧ Closed r ⦄ := by
  unfold channel.Channel.rest
  simp only [group_clone, secret_deref, secret_new, bind_tc_ok, to_vec_eq, channel_new]
  exact (spec_ok _).2 ⟨⟨h.group, h.member, h.me, h.session, h.view, by simp; omega, by simp, by simpa using h.keys, by simpa using h.own, by simp,
    fun _ => rfl, rfl⟩, rfl⟩
theorem ChannelIs.branch_spec (h : ChannelIs role early skew ch H) (hn : H.l.n ≠ 0) (ts m : Slice U8) {kind : Slice U8} (hk : kind.val = []) :
    channel.Channel.branch (X := X.ext) ch ts m kind ⦃ r => ChannelIs role false 0 r
      { H with l := { H.l with start := H.l.n, digest := hashed X "sign" [H.l.digest, bytes ts.val, bytes m.val] } } ∧ Closed r ⦄ := by
  unfold channel.Channel.branch
  refine spec_bind (Pₘ := fun r : channel.Channel => _ ∧ Closed r) h.rest_spec fun r ⟨h1, h2⟩ => ?_
  step as ⟨c, hc⟩
  rw [if_pos (by simp [hc, hk])]
  simp only [Std.lift, bind_tc_ok]
  refine spec_bind (hash_hashed X label_sign _) fun a ha => (spec_ok _).2 ⟨?_, h2⟩
  exact ⟨h1.group, h1.member, h1.me, h1.session, fun _ => by simp [ha, parts, h.view hn], h1.round, h1.small, h1.keys, h1.own,
    h1.runs, h1.erased, h1.tail⟩
theorem erase_eq (ch : channel.Channel) : ch.erase_session_keys = ok { ch with session_keys := alloc.vec.Vec.new U8 } := by
  simp [channel.Channel.erase_session_keys]
theorem ChannelIs.erase (h : ChannelIs role early skew ch H) :
    ChannelIs role false skew { ch with session_keys := alloc.vec.Vec.new U8 } H := ⟨h.group, h.member, h.me, h.session, h.view, h.round, h.small, h.keys, h.own, by simp, fun _ => rfl, h.tail⟩
theorem close_eq (ch : channel.Channel) : ch.close = ok { ch with fields := alloc.vec.Vec.new _, listed := alloc.vec.Vec.new _ } := rfl
theorem pair_block {keys : alloc.vec.Vec U8} (hk : ch.pair_keys = keys) {p : Usize} {n : ℕ} (hl : keys.val.length = 64 * n) (hp : p.val < n) :
    ch.pair_key p ⦃ r => bytes r.val = blockAt 64 p.val (bytes keys.val) ∧ r.val.length = 64 ⦄ := by
  have kv := key_val; have := keys.property
  unfold channel.Channel.pair_key
  simp only [secret_deref, bind_tc_ok, hk]
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  step as ⟨s, hs, ls⟩
  exact ⟨by rw [hs, hi, hi2, hi1, kv, blockAt_slice], by scalar_tac⟩
theorem blockAt_append {a c : Bytes} {n k : ℕ} (ha : a.length = 64 * n) (hc : c.length = 64) :
    blockAt 64 k (a ++ c) = if k < n then blockAt 64 k a else if k = n then c else [] := by
  unfold blockAt
  split
  · rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega)]
  · split
    · subst k; rw [← ha, List.drop_left, List.take_of_length_le hc.le]
    · rw [List.drop_of_length_le (by simp; omega)]; rfl
theorem parties_after (hnew : t.receivers = ∅) : partyList t.afterCommit = t.partyList.take #t.signers ∧ partyList t = t.partyList := by
  rw [← keepers_sort]
  rcases t with _ | ⟨S, key, K, _ | k, w⟩ | _ <;> simp_all [partyList, MoulinMajority.Task.afterCommit, MoulinMajority.Task.receiverList, MoulinMajority.Task.receivers, MoulinMajority.Task.partyList, MoulinMajority.Task.signers, MoulinMajority.Task.parties]
/-- Past the commit point of a packed batch the channel holds the holders alone. The state H' counts skew replies fewer, and skew is 0 or 1. -/
theorem ChannelIs.narrow_spec (h : ChannelIs role false 0 ch H) (_hk : role ≠ .follower → H.l.party ∈ H.l.task.signers)
    (ht : H'.l.task = H.l.task.afterCommit) (hs : H'.l.party ∈ partyList H'.l.task) (hs' : role ≠ .follower → H'.l.party = H.l.party)
    (hn : H'.l.n + skew = H.l.n) (_hz : H'.l.n ≠ 0) (h1 : skew ≤ 1) (hr : H'.l.sid = H.l.sid) (hd : H'.l.digest = H.l.digest)
    (h0 : H'.l.start = H.l.start) (he : H'.keys = H.keys) (hnew : H.l.task.receivers = ∅) :
    ch.narrow ⦃ r => ChannelIs role false skew r H' ∧ r.fields = ch.fields ∧ r.listed = ch.listed ⦄ := by
  obtain ⟨sa, so⟩ := parties_after hnew
  have S := h.group.sound
  have kg := S.keepers_ge; have ol := S.olds_le; have mx := S.max
  have hh : nats ch.group.holders.val = List.range #H.l.task.signers := by
    rw [h.group.holders, keepers_sort, placesOf, List.map_take, ← placesOf, S.places_olds, List.take_range, min_eq_left kg.2]
  have hl : ch.group.holders.val.length = #H.l.task.signers := by simpa using congrArg List.length hh
  have la : (partyList H'.l.task).length = #H.l.task.signers := by rw [ht, sa, List.length_take, min_eq_left kg.2]
  have pl (j) (hj : j ∈ partyList H'.l.task) : placeOf H'.l.task j = placeOf H.l.task j ∧ j ∈ partyList H.l.task := by
    rw [placeOf, placeOf, so, ht, sa] at *
    exact ⟨by conv_rhs => rw [← List.take_append_drop (#H.l.task.signers) H.l.task.partyList, List.idxOf_append_of_mem hj], List.mem_of_mem_take hj⟩
  unfold channel.Channel.narrow channel.Channel.narrow_loop
  simp only [secret_new, secret_deref, bind_tc_ok]
  step as ⟨c, hc⟩
  refine spec_bind (Pₘ := fun n : Usize => n.val = if role = .live then #H.l.task.signers else 0) ?_ fun n hn' => ?_
  · have := h.keys
    split_ifs at this ⊢ with a e e <;> simp_all
  refine spec_bind (index_loop _ (fun k (z : alloc.vec.Vec U8) => z.val.length = 64 * k ∧
      ∀ m < k, blockAt 64 m (bytes z.val) = blockAt 64 m (bytes (show alloc.vec.Vec U8 from ch.pair_keys).val))
    (fun z : alloc.vec.Vec U8 => z.val.length = 64 * n.val ∧
      ∀ m < n.val, blockAt 64 m (bytes z.val) = blockAt 64 m (bytes (show alloc.vec.Vec U8 from ch.pair_keys).val))
    0#usize n _ (by simp) (by simp) ?_ ?_) fun z ⟨z1, z2⟩ => ?_
  · rintro i it it' z hi w ⟨h1, h2⟩
    have r : role = .live := by_contra fun r => by rw [if_neg r] at hn'; omega
    rw [if_pos r] at hn'
    have k := h.keys
    rw [if_pos r, so] at k
    have hi' : i.val < ch.group.holders.val.length := by omega
    have ey : ch.group.holders.val[i.val].val = i.val := by
      have := congrArg (·[i.val]?) hh
      simpa [nats_at hi', show i.val < #H.l.task.signers by omega] using this
    simp only [channel.Channel.narrow_loop.body, w, bind_tc_ok]
    step as ⟨p, hp⟩
    refine spec_bind (pair_block (keys := ch.pair_keys) rfl k.1 (by rw [hp, ey]; omega)) fun s ⟨s1, s2⟩ => ?_
    refine spec_bind (Code.secret_extend_spec z s (by omega)) fun z' hz => (spec_ok _).2 ⟨_, rfl, by rw [hz]; simp; omega, fun m hm => ?_⟩
    rw [hz, bytes_append, blockAt_append (n := i.val) (by simpa) (by simpa)]
    split
    · exact h2 m ‹_›
    · rw [if_pos (by omega), s1, hp, ey, show m = i.val by omega]
  · intro it it' z w hz
    simp only [channel.Channel.narrow_loop.body, w, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hz⟩
  refine spec_bind (position_spec _ _ (by rw [deref_val, hh]; exact List.nodup_range)) fun p hp =>
    spec_bind h.group.committed_spec fun g hg => (spec_ok _).2 ⟨?_, rfl, rfl⟩
  rw [deref_val, hh, h.me] at hp
  refine ⟨ht ▸ hg, hs, ?_, fun _ => hr ▸ h.session (by omega), fun _ => hd ▸ h.view (by omega), by have := h.round; dsimp only; omega, h1, ?_, ?_,
    by simp, fun _ => h.erased (.inr (by simp)), h.tail⟩
  · dsimp only
    rw [hp]
    split
    · rw [la, List.idxOf_eq_length (by rw [so]; simp; omega)]; simp
    · have := placeOf_lt hs
      rw [← hs' ‹_›, ← (pl _ hs).1]
      have := (List.nodup_range (n := #H.l.task.signers)).idxOf_getElem (placeOf H'.l.task H'.l.party) (by simpa [la] using this)
      rwa [List.getElem_range] at this
  · dsimp only
    have k := h.keys
    split
    · rename_i r
      rw [if_pos r] at k hn'
      refine ⟨by rw [z1, hn', la], fun j hj a c => ?_⟩
      rw [z2 _ (by rw [hn', ← la]; exact placeOf_lt hj), (pl j hj).1, he]
      exact k.2 j (pl j hj).2 (by rwa [← hs' (by simp [r])]) (he ▸ c)
    · rename_i r
      rw [if_neg r] at hn'
      exact List.length_eq_zero_iff.1 (by omega)
  · intro r c
    rw [if_pos r] at hn'
    have e := hs' (by simp [r])
    dsimp only
    rw [z2 _ (by rw [hn', ← la]; exact placeOf_lt hs), (pl _ hs).1, e]
    exact h.own r (by rw [← e, ← he]; exact c)
end Refine.Moulin
