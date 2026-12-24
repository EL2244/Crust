import Refine.MoulinHelpedSealed.Layer.Main
import Refine.MoulinHelped.Proof.Task.Places
/-! # A batch that starts is seated -/
noncomputable section
namespace Refine.HelpedLayer
open Rust hiding le span_loop slice_eq array_eq
open MoulinHelped hiding inner
open Classical Common MoulinMajority Refine.Moulin Refine.Helped Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_core moulin_majority
def piece (n k : ℕ) (y : Bytes) : Bytes := (y.drop (n * k)).take n
section
variable {G : Setup} (R : Reading G) (i : Party G) (keys : Party G → Dig) (hedge : Dig)
/-- The share is that of party i, and it lists the pair key for each party at that party's index. -/
def Owns (share : committee.Share) (L : List (Party G)) : Prop :=
  i ∈ L ∧ share.index.val = G.point i ∧ (∀ j ∈ L, G.point j = G.point i → j = i) ∧
  ∀ j ∈ L, 1 ≤ G.point j ∧ piece 64 (G.point j - 1) (bytes (show Octets from share.pair_keys).val) = List.ofFn (keys j)
/-- The group of a batch lists the parties L, of which those in H hold outputs. -/
def Batched (g : group.Group) (L H : List (Party G)) : Prop := Grouped R g L [] ∧ g.kind ≠ .Reshare ∧
  g.holders.val.map (fun x => L[x.val]?) = H.map some ∧ H.Pairwise (· < ·) ∧ (g.k.val = 0 → H = L)
/-- A sealed batch that starts on a share sends the model's nonce u. Its channel is seated under the share's pair keys. -/
def Seats : Prop := letI := R.X.ext; ∀ (P : Type) (I : prepare.Program P) share (task : committee.Task) x s L H (key : Slice U8) z m,
  Batched R task.group L H → Owns i keys share L → SourceIs x hedge s → share.public.committee.key share.index = .ok key → bytes key.val = R.key i →
  R.purpose = [kindByte task.group.kind, 0] →
  sealed.party.Prepare.start_on I share task x = .ok (.Ok (z, m)) → let u := R.asks i keys hedge (.nonce s)
  bytes m.val = List.ofFn u ∧ Among R i keys z.inner L H ∧ z.inner.early.ch.round.val = 1 ∧ Waits z.layer none ∧ z.failed = false
end
variable {G : Setup} {R : Reading G} {i : Party G} {keys : Party G → Dig} {hedge : Dig} {olds : List (Party G)} {g : group.Group}

theorem met_by {α : Type} {x : Result α} {P : α → Prop} {a} (h : x ⦃ P ⦄) (e : x = ok a) : P a := by rw [e] at h; exact (spec_ok _).1 h
theorem flat_of_blocks {α : Type} (f : α → Dig) : ∀ (l : List α) (y : Bytes), y.length = 64 * l.length →
    (∀ p (hp : p < l.length), blockAt 64 p y = List.ofFn (f l[p])) → y = l.flatMap fun j => List.ofFn (f j)
  | [], y, h, _ => List.eq_nil_of_length_eq_zero h
  | a :: l, y, h, u => by
    rw [List.flatMap_cons, ← flat_of_blocks f l (y.drop 64) (by simp at h ⊢; omega) fun p hp => by
      have := u (p + 1) (by simpa); rwa [blockAt, Nat.mul_succ, Nat.add_comm, ← List.drop_drop] at this]
    exact (List.take_append_drop 64 y).symm.trans (congrArg (· ++ _) (u 0 (by simp)))
theorem own_place (h : Grouped R g olds []) {share : committee.Share} (o : Owns i keys share olds) :
    prepare.place_of g share.index ⦃ r => olds[r.val]? = some i ⦄ := by
  obtain ⟨m, e, one, -⟩ := o
  have hl := h.lengths.1
  have pt (k : ℕ) (hk : k < olds.length) : (g.old.val[k]'(hl ▸ hk)).val = G.point olds[k] := by simpa [nats, hk, hl] using congrArg (·[k]?) h.old
  unfold prepare.place_of prepare.place_of_loop
  refine index_loop _ (fun k (p : Usize) => i ∈ olds.take k → olds[p.val]? = some i) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro k it it' p hk u h1
    have hk : k.val < olds.length := by simpa [hl] using hk
    simp only [prepare.place_of_loop.body, u, bind_tc_ok]
    step as ⟨x, hx⟩
    have hx : x.val = G.point olds[k.val] := by rw [hx]; exact pt _ hk
    split
    · obtain rfl : x = share.index := ‹_›
      exact (spec_ok _).2 ⟨_, rfl, fun _ => by rw [List.getElem?_eq_getElem hk, one _ (List.getElem_mem hk) (hx.symm.trans e)]⟩
    · refine (spec_ok _).2 ⟨_, rfl, fun c => h1 ?_⟩
      rw [List.take_add_one, List.getElem?_eq_getElem hk, List.mem_append] at c
      exact c.resolve_right fun c => ‹¬ x = share.index› (UScalar.eq_of_val_eq (by rw [hx, e, show i = olds[k.val] by simpa using c]))
  · intro it it' p u h1
    simp only [prepare.place_of_loop.body, u, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h1 (by rwa [List.take_of_length_le (by simp [hl])])⟩
theorem keys_by_place (h : Grouped R g olds []) {share : committee.Share} (o : Owns i keys share olds) :
    prepare.placed share g ⦃ r => bytes (show Octets from r).val = olds.flatMap fun j => List.ofFn (keys j) ⦄ := by
  obtain ⟨hl, -, few⟩ := h.lengths
  have mx : 2 ^ 32 - 1 ≤ Usize.max := by scalar_tac
  have pt (k : ℕ) (hk : k < olds.length) : (g.old.val[k]'(hl ▸ hk)).val = G.point olds[k] := by simpa [nats, hk, hl] using congrArg (·[k]?) h.old
  unfold prepare.placed prepare.placed_loop committee.KEY
  refine spec_bind h.size_spec fun n hn => ?_
  rw [List.append_nil] at hn
  step as ⟨m, hm⟩
  step as ⟨z, hz⟩
  simp only [secret_new, bind_tc_ok]
  refine index_loop _ (fun k (r : Octets) => r.val.length = 64 * olds.length ∧
    ∀ p (hp : p < olds.length), p < k → blockAt 64 p (bytes r.val) = List.ofFn (keys olds[p])) _ _ _ _ (by simp) ⟨by scalar_tac, by simp⟩ ?_ ?_
  · rintro k it it' r hk e ⟨h1, h2⟩
    have hk : k.val < olds.length := by simpa [hl] using hk
    obtain ⟨hp, hb⟩ := o.2.2.2 _ (List.getElem_mem hk)
    have room : 64 * G.point olds[k.val] ≤ share.pair_keys.val.length := by
      have := congrArg List.length hb
      simp only [piece, List.length_take, List.length_drop, bytes_length, List.length_ofFn] at this; omega
    simp only [prepare.placed_loop.body, e, bind_tc_ok, secret_deref, secret_deref_mut, uncurry_apply_pair, committee.KEY, Std.lift]
    step as ⟨a, ha⟩
    have ha : (UScalar.cast .Usize a).val = G.point olds[k.val] := by rw [← pt _ hk, ← ha]; scalar_tac
    have := share.pair_keys.property
    step as ⟨i3, h3⟩
    step as ⟨at', hat⟩
    step as ⟨i4, h4⟩
    step as ⟨i5, h5⟩
    step as ⟨i6, h6⟩
    step as ⟨sl, back, hsl, hlen, hback⟩
    step as ⟨i7, h7⟩
    step as ⟨s1, hs1, hl1⟩
    have hsame : sl.length = s1.length := by omega
    step as ⟨s2, hs2⟩
    have hb' : (back s2).val = r.val.setSlice! (64 * k.val) s1.val := by rw [hback, hs2, h4]; exact alloc.vec.Vec.from_val ..
    refine ⟨_, rfl, by rw [hb']; simpa using h1, fun p hp' lt => ?_⟩
    rw [hb', block_written (w := 64) (by scalar_tac) (by omega)]
    split
    · subst p
      rw [hs1, List.slice, bytes_take, bytes_drop, show i7.val - at'.val = 64 by omega, hat, h3, ha]; exact hb
    · exact h2 p hp' (by omega)
  · rintro it it' r e ⟨h1, h2⟩
    simp only [prepare.placed_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, flat_of_blocks keys _ _ (by simpa using h1) fun p hp => h2 p hp (by simpa [hl] using hp)⟩
/-- A message of one field with no tags is its entry. -/
theorem send_one [X : moulin_majority.Ext] (ch : channel.Channel) {fields : alloc.vec.Vec wire.Field} {entries : alloc.vec.Vec Octets} {f e} {form : alloc.vec.Vec
    pack.Vector} {v}
    (hf : fields.val = [f]) (he : entries.val = [e]) (plain : f.route = .List ∨ f.route = .Tell) (sender : ch.me.val ∈ nats f.from.val)
    (entry : f.entry.val[ch.me.val]? = some form) (one : form.val = [v]) (size : OctetsIs v e.val.length) (short : e.val.length ≤ 2 ^ 20) :
    ch.send (fields, entries) ⦃ r => r.1.val = e.val ∧ r.2 = { ch with fields := fields, listed := entries } ⦄ := by
  have mx : 2 ^ 32 - 1 ≤ Usize.max := by scalar_tac
  obtain ⟨lt, at'⟩ := List.getElem?_eq_some_iff.1 entry
  have has : group.has f.from.deref ch.me = ok true := by
    obtain ⟨b, u, hb⟩ := spec_imp_exists (has_spec f.from.deref ch.me)
    rw [u, hb.2 (by rwa [show f.from.deref.val = f.from.val from Slice.from_val ..])]
  have sent : f.sent ch.me ⦃ r => r.val = [v] ⦄ := by
    unfold wire.Field.sent wire.Field.sent_loop
    rw [route_eq, bind_tc_ok, if_neg (by rcases plain with c | c <;> simp [c])]
    simp only [bind_tc_ok, has, if_true]
    refine index_loop _ (fun k (r : alloc.vec.Vec pack.Vector) => r.val = List.replicate k v) _ 0#usize 1#usize _ (by simp) rfl ?_ ?_
    · intro k it it' r hk u h
      have z : k.val = 0 := by scalar_tac
      simp only [wire.Field.sent_loop.body, u, bind_tc_ok]
      step as ⟨w, hw⟩
      have : w.deref.val = [v] := by rw [show w.deref.val = w.val from Slice.from_val .., hw, at', one]
      exact spec_bind (forms_extend _ _ (by rw [h, this, z]; simp; omega)) fun o ho => (spec_ok _).2 ⟨_, rfl, by rw [ho, h, this, z]; rfl⟩
    · intro it it' r u h
      simp only [wire.Field.sent_loop.body, u, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, h⟩
  have tags : f.tags ch.me = ok 0#usize := by
    unfold wire.Field.tags wire.Field.tagged
    rcases plain with c | c <;> simp [route_eq, c]
  unfold channel.Channel.send channel.Channel.send_loop
  simp only [secret_new, secret_deref, bind_tc_ok, uncurry_apply_pair]
  refine spec_bind (index_loop _ (fun k (r : Octets) => r.val = if k = 0 then [] else e.val) (fun r => r.1 = ch ∧ r.2.val = e.val) 0#usize fields.len _
      (by simp) rfl ?_ ?_) ?_
  · intro k it it' r hk u h
    have z : k.val = 0 := by simp [hf] at hk; omega
    have f0 : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice wire.Field) fields k = ok f := by
      obtain ⟨x, u, hx⟩ := spec_imp_exists (alloc.vec.Vec.index_usize_spec fields k (by simp [hf, z]))
      rw [alloc.vec.Vec.index_slice_index, u, hx]; simp [hf, z]
    have e0 : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (secret.Secret Octets)) entries k = ok e := by
      obtain ⟨x, u, hx⟩ := spec_imp_exists (alloc.vec.Vec.index_usize_spec entries k (by simp [he, z]))
      erw [alloc.vec.Vec.index_slice_index, u, hx]; simp [he, z]
    simp only [channel.Channel.send_loop.body, u, bind_tc_ok, uncurry_apply_pair, f0, e0, channel.Channel.among, has, if_true, secret_deref, tags]
    refine spec_bind sent fun w hw => ?_
    have hw : w.deref.val = [v] := by rw [← hw]; exact Slice.from_val ..
    refine spec_bind (Bits.wire_len_spec _ (by rw [hw]; simp [size.1, size.2.1]; omega) (by rw [hw]; simp [Bits.lenAll, octets_lenOf size])) fun n hn => ?_
    rw [hw] at hn; simp only [Bits.lenAll, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, octets_lenOf size] at hn
    rw [massert, if_pos (by scalar_tac), bind_tc_ok]
    rw [if_pos z] at h
    refine spec_bind (Code.secret_extend_spec r e.deref (by simp [h, alloc.vec.Vec.deref])) fun o ho => ?_
    rw [if_neg (by simp)]
    exact (spec_ok _).2 ⟨_, rfl, by rw [if_neg (by omega), ho, h]; exact Slice.from_val ..⟩
  · intro it it' r u h
    simp only [channel.Channel.send_loop.body, u, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, rfl, by simpa [hf] using h⟩
  rintro ⟨c, r⟩ ⟨rfl, h⟩
  simp only [uncurry_apply_pair]
  exact spec_bind (to_vec' _ (fun _ => rfl) _) fun o ho => (spec_ok _).2 ⟨by rw [ho, ← h]; exact Slice.from_val .., rfl⟩
theorem nonces_field (h : Grouped R g olds []) : prepare.nonces g ⦃ f => f.route = .List ∧ nats f.from.val = List.range olds.length ∧
    ∃ v, OctetsIs v 64 ∧ f.entry.val.map (·.val) = List.replicate olds.length [v] ⦄ := by
  have few := h.few; rw [List.append_nil] at few
  unfold prepare.nonces wire.Field.plain wire.Field.new wire.Field.new_loop
  refine spec_bind h.size_spec fun n hn => spec_bind (span_spec _ _ (by simp)) fun l hl => spec_bind (octets_spec _) fun v hv => ?_
  simp only [Std.lift, bind_tc_ok]
  refine spec_bind h.size_spec fun n' hn' => ?_
  rw [List.append_nil] at hn hn'
  refine spec_bind (index_loop _ (fun k (s : alloc.vec.Vec (alloc.vec.Vec pack.Vector) × alloc.vec.Vec (alloc.vec.Vec Usize) × alloc.vec.Vec (alloc.vec.Vec
      pack.Vector)) =>
      s.1.val.map (·.val) = List.replicate k [v] ∧ s.2.1.val.length = k ∧ s.2.2.val.length = k) (fun s => s.1.val.map (·.val) = List.replicate olds.length [v])
    0#usize n' _ (by simp) (by simp) ?_ ?_) ?_
  · rintro k it it' ⟨a, b, c⟩ hk e ⟨h1, h2, h3⟩
    have l1 := congrArg List.length h1
    simp at l1 h2 h3
    simp only [wire.Field.new_loop.body, e, bind_tc_ok]
    refine spec_bind (to_vec' _ vector_clone _) fun w hw => ?_
    step as ⟨a', ha⟩; step as ⟨u, _⟩; step as ⟨b', hb⟩; step as ⟨c', hc⟩
    exact ⟨_, rfl, by simp [ha, hw, h1, List.replicate_succ'], by simp [hb, h2], by simp [hc, h3]⟩
  · rintro it it' ⟨a, b, c⟩ e hs
    simp only [wire.Field.new_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hn' ▸ hs.1⟩
  · rintro ⟨a, b, c⟩ h1
    step as ⟨w, _⟩
    refine spec_bind (to_vec' _ (fun _ => rfl) _) fun u hu => (spec_ok _).2 ⟨rfl, ?_, v, key_val ▸ hv, h1⟩
    rw [hu, show l.deref.val = l.val from Slice.from_val .., hl, hn, List.range_eq_range']; rfl
theorem new_sends {P : Type} (I : prepare.Program P) {t : committee.Task} {ch : channel.Channel} (h : Grouped R t.group olds []) (me : ch.me.val < olds.length)
    (on : t.sealed = true) {k} {nonce : Slice U8} (hn : nonce.val.length = 64) {seeds p m}
    (e : prepare.Prepare.new (X := R.X.ext) I t ch k nonce seeds = ok (p, m)) : m.val = nonce.val ∧ p.early.task.sealed = true ∧ p.stage matches .Early _ ∧
      p.early.ch.fields.val ≠ [] ∧ p.early.ch = { ch with fields := p.early.ch.fields, listed := p.early.ch.listed } := by
  unfold prepare.Prepare.new at e
  simp only [secret_deref, secret_new, bind_tc_ok, on, if_true, uncurry_apply_pair] at e
  obtain ⟨_, -, e⟩ := of_bind e; obtain ⟨c, -, e⟩ := of_bind e; obtain ⟨f, ef, e⟩ := of_bind e; obtain ⟨v, ev, e⟩ := of_bind e
  obtain ⟨⟨fields, entries⟩, es, e⟩ := of_bind e
  obtain ⟨r, o, w, hw, en⟩ := met_by (nonces_field h) ef
  have hv := met_by (to_vec' _ (fun _ => rfl) nonce) ev
  obtain ⟨s1, s2⟩ := met_by (single_spec f v) es
  simp only [uncurry_apply_pair] at e
  iterate 5 obtain ⟨_, -, e⟩ := of_bind e
  obtain ⟨⟨y, c⟩, u, e⟩ := of_bind e
  cases Result.ok_injective e
  have lt : ch.me.val < f.entry.val.length := by have := congrArg List.length en; simp at this; omega
  obtain ⟨a, rfl⟩ := met_by (send_one (X := R.X.ext) ch s1 s2 (.inl r) (by rw [o]; simpa) (List.getElem?_eq_getElem lt)
    (v := w) (by have := List.getElem_of_eq en (i := ch.me.val) (by simpa); rwa [List.getElem_map, List.getElem_replicate] at this) (by rwa [hv, hn])
        (by rw [hv, hn]; decide)) u
  exact ⟨a.trans hv, rfl, rfl, by simp [show fields.val = _ from s1], rfl⟩
theorem seats_claim : Seats R i keys hedge := by
  intro P I share task x s L H key z m ⟨hl, kind, holders, rising, plain⟩ own src ek bk pur e
  have gr : Grouped R task.group L [] := hl
  unfold sealed.party.Prepare.start_on at e
  simp only [ek, bind_tc_ok] at e
  obtain ⟨drawn, ed, e⟩ := of_bind e; obtain ⟨t', et, e⟩ := of_bind e; obtain ⟨q, eq, e⟩ := of_bind e
  have hd := met_by (draw_spec (keys := keys) task.group.kind false key src bk (by simpa using pur)) ed
  unfold sealed.sealed_task at et
  obtain ⟨_, -, et⟩ := of_bind et; obtain ⟨parts, -, et⟩ := of_bind et
  cases Result.ok_injective et
  rcases q with ⟨p, m'⟩ | a <;> simp only [go_on, go_off, go_back, bind_tc_ok, uncurry_apply_pair, sealed.party.Layer.new, empty_eq] at e <;> cases
      Result.ok_injective e
  unfold prepare.Prepare.start_sealed at eq
  obtain ⟨me, em, eq⟩ := of_bind eq; obtain ⟨_, -, eq⟩ := of_bind eq; obtain ⟨b, -, eq⟩ := of_bind eq
  cases b <;> simp only [req_true, req_false, go_on, go_off, go_back, bind_tc_ok, group_clone, secret_deref, secret_new, empty_eq] at eq
  · cases Result.ok_injective eq
  obtain ⟨held, eh, eq⟩ := of_bind eq; obtain ⟨ch, ec, eq⟩ := of_bind eq; obtain ⟨_, -, eq⟩ := of_bind eq; obtain ⟨nonce, en, eq⟩ := of_bind eq
  obtain ⟨⟨p, y⟩, ep, eq⟩ := of_bind eq
  simp only [uncurry_apply_pair] at eq
  iterate 5 obtain ⟨_, -, eq⟩ := of_bind eq
  cases Result.ok_injective eq
  have at' := met_by (own_place gr own) em
  have hk := met_by (keys_by_place gr own) eh
  unfold channel.Channel.new at ec
  simp only [secret_new, bind_tc_ok] at ec
  cases Result.ok_injective ec
  have ld : (show Octets from drawn).val.length = 128 := by simpa using congrArg List.length hd
  have kv := key_val
  have hn : nonce.val = (show Octets from drawn).val.take 64 := met_by (P := fun r => r.val = (show Octets from drawn).val.take 64) (by
    step as ⟨r, hr⟩; simpa [List.slice, kv] using hr) en
  obtain ⟨a, b, c, f, u⟩ := new_sends I (olds := L) (t := { task with sealed := true, parts := parts }) gr (List.getElem?_eq_some_iff.1 at').1 rfl
      (by rw [hn]; simp [ld]) ep
  have gu := congrArg (·.group) u
  refine ⟨by rw [a, hn, bytes_take, hd, List.take_left' (by simp)], ⟨?_, gu ▸ kind, gu ▸ holders, rising, gu ▸ plain, fun h => ?_⟩,
    congrArg (·.round.val) u, ⟨rfl, rfl⟩, rfl⟩
  · show Seated R p.early.ch L [] i keys
    rw [u]; exact ⟨hl.rising, hl.few, hl.old, hl.new, hl.number, by simpa using at', by simpa using hk⟩
  · change p.stage matches .Committed _ at h
    revert c h; cases p.stage <;> simp
variable {P : Type} {p : prepare.Prepare P} {L H : List (Party G)}
theorem Among.tail (h : Among R i keys p L H) (t : Octets) : Among R i keys (onChannel p { p.early.ch with tail := t }) L H :=
  ⟨⟨h.seated.rising, h.seated.few, h.seated.old, h.seated.new, h.seated.number, h.seated.me, h.seated.keys⟩, h.batch, h.holders, h.rising, h.plain, h.holds⟩
theorem Among.tagging (h : Among R i keys p L H) : tagging p.early.ch L [] = L.toFinset := by
  rw [HelpedLayer.tagging, if_neg fun u => h.batch u.1, List.append_nil]
end Refine.HelpedLayer
