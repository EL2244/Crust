import Refine.MoulinUnaided.Proof.DealPoints
/-! # src/deal.rs: pair keys, and the keys that a share keeps -/
noncomputable section
namespace Refine.MoulinUnaided.Wire
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common _root_.Moulin _root_.MoulinUnaided Rust moulin_unaided moulin_mpc Classical

theorem block_mut (v : alloc.vec.Vec U8) {a b : Usize} (hb : b.val = a.val + 32) (room : b.val ≤ v.val.length) :
    ∃ u back, alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice U8) v ⟨a, b⟩ = ok (u, back) ∧ u.val.length = 32 ∧
      ∀ t : Slice U8, t.val.length = 32 → (back t).val = v.val.take a.val ++ t.val ++ v.val.drop b.val := by
  obtain ⟨⟨u, back⟩, e', h2, -, h3⟩ := spec_imp_exists (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec ⟨a, b⟩ v.slice
    (by scalar_tac) (show b.val ≤ v.val.length from room))
  have h2 : u.val = v.val.slice a.val b.val := h2
  refine ⟨u, fun t => ⟨back t⟩, by simp only [alloc.vec.Vec.index_mut, e', bind_tc_ok]; rfl, by rw [h2, List.slice_length]; omega,
    fun t lt => ?_⟩
  show (back t).val = _
  rw [h3]
  simp only [Slice.setSlice!_val, List.setSlice!, lt]
  show v.val.take a.val ++ t.val.take (min 32 (v.val.length - a.val)) ++ v.val.drop (a.val + min 32 (v.val.length - a.val)) = _
  rw [min_eq_left (by omega), List.take_of_length_le lt.le, hb]
theorem first_len (f : Stream) (n : ℕ) : (f.first n).length = n := List.length_ofFn
theorem piece_flatMap {α} (g : α → Bytes) (c : ℕ) : ∀ (l : List α), (∀ x ∈ l, (g x).length = c) → ∀ k (hk : k < l.length),
    ((l.flatMap g).drop (c * k)).take c = g l[k]
  | a :: l, h, 0, _ => by simp [← h a (.head _)]
  | a :: l, h, k + 1, hk => by
    rw [List.flatMap_cons, Nat.mul_succ, Nat.add_comm, ← List.drop_drop, List.drop_left' (h a (.head _))]
    exact piece_flatMap g c l (fun x m => h x (.tail _ m)) k (by simpa using hk)
theorem flatMap_length' {α} (g : α → Bytes) (c : ℕ) (l : List α) (h : ∀ x ∈ l, (g x).length = c) : (l.flatMap g).length = c * l.length := by
  rw [List.length_flatMap, List.map_congr_left h]; simp [mul_comm]

variable [X : Ext] (w : Wide) {K : Kem} (hK : Encapsulates K) {n : channel.Channel} {ch : Chan} (hn : ChannelIs n ch) (hp : ch.party)
theorem pair_key : channel.PAIR_KEY.val = 32 := by unfold channel.PAIR_KEY; rfl
theorem joined_spec {a b} {f g : Stream} (ha : Yields a f) (hb : Yields b g) :
    deal.joined a b ⦃ r => bytes r.val = xor (f.first 32) (g.first 32) ⦄ := by
  unfold deal.joined deal.joined_loop
  refine spec_bind (bytes_yields 32#usize ha) fun ⟨x, _⟩ ⟨hx, _⟩ => ?_
  simp only [secret_new, bind_tc_ok, Std.uncurry_apply_pair]
  refine spec_bind (bytes_yields 32#usize hb) fun ⟨y, _⟩ ⟨hy, _⟩ => ?_
  simp only [secret_new, bind_tc_ok, Std.uncurry_apply_pair]
  have lx : x.val.length = 32 := x.property
  have ly : y.val.length = 32 := y.property
  refine spec_mono (set_loop Eq (fun s : Array U8 32#usize => s.val) (fun i : Fin 32 => x.val[i.val]!)
    (fun i => x.val[i.val]! ^^^ y.val[i.val]!) _ pair_key ⟨lx, fun _ _ => rfl⟩ ?_ ?_) fun r hr => ?_
  · intro i it it' s hi len e hs
    simp only [deal.joined_loop.body, e, bind_tc_ok, secret_deref, moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut,
      Std.uncurry_apply_pair, Std.lift]
    step as ⟨u, hu⟩
    step as ⟨v, hv⟩
    step as ⟨s', hs'⟩
    exact ⟨_, v ^^^ u, rfl, by simp [hs'], by rw [hv, hs, hu, getElem!_pos y.val _ (by omega)]⟩
  · intro it it' s e; simp only [deal.joined_loop.body, e, bind_tc_ok]; rfl
  have hx' : f.first 32 = bytes x.val := (hx.trans (first_eq ..)).symm
  have hy' : g.first 32 = bytes y.val := (hy.trans (first_eq ..)).symm
  rw [hx', hy', xor]
  refine List.ext_getElem (by simp [bytes, hr.1, lx, ly]) fun i h1 _ => ?_
  have hi : i < 32 := by simpa [bytes, hr.1] using h1
  have := hr.2 ⟨i, hi⟩ hi
  dsimp only at this
  rw [getElem!_pos r.val i (hr.1.symm ▸ hi), getElem!_pos x.val i (lx.symm ▸ hi), getElem!_pos y.val i (ly.symm ▸ hi)] at this
  simp only [bytes, List.getElem_map, List.getElem_zipWith, this]
  exact Fin.ext (by simp [byte]; exact (Nat.mod_eq_of_lt (Nat.xor_lt_two_pow (n := 8) (byte _).2 (byte _).2)).symm)
theorem keyed_spec {p ps} (h : PartiesAre p ps) (kind : p.kind ≠ .Batch) (j : Usize) :
    parties.Parties.keyed p j ⦃ v => nats v.val = ps.keyed j.val ⦄ := by
  have := h.fine.1; have := h.fine.2.1; have e := h.signers; have e' := h.new; have := usize_big
  unfold parties.Parties.keyed parties.Parties.keyed_loop parties.Parties.count
  step as ⟨c, hc⟩
  have hc : c.val = ps.signers.length + ps.new := by rw [hc, ← e, ← e']; simp
  have spec : ps.keyed j.val = ((List.range' 0 c.val).erase j.val).filter fun k => ¬ ps.reshare ∨ ps.IsNew j.val ∨ ps.IsNew k := by
    rw [hc, ← List.range_eq_range']; rfl
  rw [spec]
  refine index_loop _ (fun k (v : alloc.vec.Vec Usize) => v.val.length ≤ k ∧ nats v.val =
    ((List.range' 0 k).erase j.val).filter fun k => ¬ ps.reshare ∨ ps.IsNew j.val ∨ ps.IsNew k) _ _ _ _ (by simp) ⟨by simp, rfl⟩ ?_ ?_
  · rintro i it it' v hi en ⟨lv, hv⟩
    simp only [parties.Parties.keyed_loop.body, en, bind_tc_ok, Std.uncurry_apply_pair]
    have step := erase_snoc 0 i.val j.val
    rw [Nat.zero_add] at step
    split
    swap
    · rw [if_pos (by scalar_tac), List.append_nil] at step
      exact (spec_ok _).2 ⟨_, rfl, by omega, by rw [step]; exact hv⟩
    rw [if_neg (by scalar_tac)] at step
    refine spec_bind (Pₘ := fun b : Bool => b = true ↔ ¬ ps.reshare ∨ ps.IsNew j.val ∨ ps.IsNew i.val) ?_ fun b hb => ?_
    · have r : ps.reshare = decide (p.kind = .Reshare) := by rw [← h.eq]; rfl
      unfold parties.Parties.makes_key
      split
      · exact (spec_ok _).2 (by simp [*])
      · exact absurd ‹_› kind
      · refine spec_bind (is_new_spec h j) fun a ha => ?_
        split
        · exact (spec_ok _).2 (by simp [ha.1 ‹_›])
        · exact spec_mono (is_new_spec h i) fun d hd => by simp [hd, ← ha, *]
    rw [step, List.filter_append, ← hv]
    split
    · step as ⟨v', hv'⟩
      exact ⟨_, rfl, by simp [hv']; omega, by rw [hv', List.filter_cons_of_pos (by simpa using hb.1 ‹_›)]; simp [nats]⟩
    · exact (spec_ok _).2 ⟨_, rfl, by omega, by rw [List.filter_cons_of_neg (by simpa using mt hb.2 ‹_›)]; simp⟩
  · rintro it it' v en ⟨-, hv⟩
    simp only [parties.Parties.keyed_loop.body, en, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, hv⟩
theorem index_any_spec {p ps} (h : PartiesAre p ps) {j : Usize} (hj : j.val ∈ ps.places .all) :
    parties.Parties.index p j ⦃ i => i.val = ps.index j.val ⦄ := by
  have := h.fine.1; have := h.fine.2.1; have e := h.signers; have := usize_big
  have hj : j.val < ps.signers.length + ps.new := by simpa [Parties.places] using hj
  unfold parties.Parties.index Parties.index
  refine spec_bind (is_new_spec h j) fun b hb => ?_
  split
  · have c : ps.signers.length ≤ j.val := hb.1 ‹_›
    step as ⟨a, ha⟩
    step as ⟨d, hd⟩
    rw [if_pos (show ps.IsNew j.val from c), UScalar.cast_val_eq, Nat.mod_eq_of_lt (by simp; scalar_tac)]; scalar_tac
  · have c : ¬ ps.signers.length ≤ j.val := mt hb.2 ‹_›
    step as ⟨a, ha⟩
    have sg : ps.signers = nats p.signers.val := by rw [← h.eq]; rfl
    rw [if_neg (show ¬ ps.IsNew j.val from c), ha, sg]; simp [nats, show j.val < p.signers.val.length by omega]
include w hn hp
theorem stored_keys_of (s) (hs : ch.place ∈ ch.parties.places (sideOf s)) : deal.stored_keys n s ⦃ y =>
    bytes y.val = storedKeys calls ch (sideOf s) ∧ y.val.length = 32 * (ch.parties.places (sideOf s)).length ⦄ := by
  have big := usize_big
  have pk := pair_key
  have are : PartiesAre n.parties ch.parties := ⟨hn.parties, hn.fine⟩
  have mine := (hn.keys hp).1
  unfold deal.stored_keys deal.stored_keys_loop storedKeys
  refine spec_bind (places_spec are s) fun ⟨a, b⟩ ⟨r1, r2, r3⟩ => ?_
  dsimp only at r1 r2 r3 ⊢
  step as ⟨c, hc⟩
  step as ⟨d, hd⟩
  refine spec_bind (alloc.vec.from_elem_spec _ _ d rfl) fun v hv => ?_
  simp only [secret_new, bind_tc_ok]
  let g (j : ℕ) : Bytes := if j = ch.place then List.replicate 32 0 else (ch.shared calls "stored" [ch.sid] j).first 32
  have lg (j) : (g j).length = 32 := by simp only [g]; split_ifs; exacts [List.length_replicate, first_len ..]
  rw [r3, List.length_range']
  refine index_loop _ (fun k (y : alloc.vec.Vec U8) => a.val ≤ k ∧
    bytes y.val = (List.range' a.val (k - a.val)).flatMap g ++ List.replicate (32 * (b.val - k)) 0) _ _ _ _ r1
    ⟨le_rfl, by simp [hv.1, bytes, hd, hc, pk]; exact .inr rfl⟩ ?_ ?_
  · rintro j it it' y hj e ⟨lo, hy⟩
    have lf := flatMap_length' g 32 (List.range' a.val (j.val - a.val)) fun x _ => lg x
    rw [List.length_range'] at lf
    have ly : y.val.length = 32 * (b.val - a.val) := by rw [← bytes_length, hy, List.length_append, lf, List.length_replicate]; omega
    have next : (List.range' a.val (j.val + 1 - a.val)).flatMap g = (List.range' a.val (j.val - a.val)).flatMap g ++ g j.val := by
      rw [show j.val + 1 - a.val = j.val - a.val + 1 by omega, List.range'_concat, List.flatMap_append,
        show a.val + 1 * (j.val - a.val) = j.val by omega, List.flatMap_singleton]
    have rest : List.replicate (32 * (b.val - j.val)) (0 : Fin 256) = List.replicate 32 0 ++ List.replicate (32 * (b.val - (j.val + 1))) 0 := by
      rw [← List.replicate_add]; congr 1; omega
    simp only [deal.stored_keys_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, secret_deref,
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut]
    split
    swap
    · have c : j.val = ch.place := by rw [← hn.place]; scalar_tac
      refine (spec_ok _).2 ⟨_, rfl, by omega, ?_⟩
      rw [next, hy, rest, List.append_assoc]; simp only [g, if_pos c]
    have c : j.val ≠ ch.place := by rw [← hn.place]; scalar_tac
    have mem : j.val ∈ ch.parties.others .all ch.place :=
      others_all (s := sideOf s) (mem_others.2 ⟨c, by rw [r3, List.mem_range'_1]; omega⟩)
    step as ⟨i, hi⟩
    step as ⟨at', hat⟩
    step as ⟨to', hto⟩
    obtain ⟨z, ez, hz⟩ := spec_imp_exists (show binding.stored_key n j ⦃ z => bytes z.val = g j.val ⦄ by
      have other := (mem_others.1 mem).2
      have lab : bytes labels.STORED.val = purpose "stored" := by unfold labels.STORED; rw [toStr_bytes _ (by decide)]; decide
      have pair : channel.Channel.pair_numbers n j ⦃ r => bytes r.1.val = ch.parties.number (min ch.place j) ∧
          bytes r.2.val = ch.parties.number (max ch.place j) ⦄ := by
        unfold channel.Channel.pair_numbers
        rw [← hn.place] at mine ⊢
        split <;> simp only [bind_tc_ok, Std.uncurry_apply_pair]
        · have : n.place.val ≤ j.val := by scalar_tac
          exact spec_bind (number_bytes_spec are mine) fun a ha => spec_bind (number_bytes_spec are other) fun b hb =>
            (spec_ok _).2 (by simp [this, ha, hb])
        · have : j.val ≤ n.place.val := by scalar_tac
          exact spec_bind (number_bytes_spec are other) fun a ha => spec_bind (number_bytes_spec are mine) fun b hb =>
            (spec_ok _).2 (by simp [this, ha, hb])
      unfold binding.stored_key
      refine spec_bind pair fun ⟨lo, hi⟩ ⟨h1, h2⟩ => spec_bind (key_spec hn hp mem) fun k hk => ?_
      simp only [Std.lift, bind_tc_ok]
      refine spec_bind (answers.prf _ _ _) fun st hst => spec_bind (bytes_yields 32#usize hst) fun ⟨z, _⟩ ⟨hz, _⟩ => (spec_ok _).2 ?_
      dsimp only at h1 h2
      simp only [g, if_neg c, Chan.shared]
      rw [hk, lab, first_eq] at hz
      simpa [parts, h1, h2, hn.sid] using hz)
    obtain ⟨u, eu, hu⟩ := whole_array z
    simp only [ez, eu, bind_tc_ok]
    rw [pk] at hto
    have hat' : at'.val = 32 * (j.val - a.val) := by rw [hat, pk, hi]
    obtain ⟨s, back, es, ls, hb⟩ := block_mut y (a := at') (b := to') hto (by omega)
    simp only [es, bind_tc_ok, Std.uncurry_apply_pair]
    refine spec_bind (core.slice.Slice.copy_from_slice.step_spec _ s u (by simp [ls, hu])) fun t ht => ?_
    have hy' := hb t (by simp [ht, hu])
    rw [ht, hu] at hy'
    refine (spec_ok _).2 ⟨_, rfl, by omega, ?_⟩
    rw [ht]
    rw [hy', next, ← hz]
    simp only [bytes, List.map_append, List.map_take, List.map_drop] at hy ⊢
    rw [hy, List.take_left' (by omega), rest, ← List.append_assoc, List.drop_left' (by simp [lf]; omega)]
  · rintro it it' y e ⟨-, hy⟩
    simp only [deal.stored_keys_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    refine (spec_ok _).2 ⟨_, rfl, by rw [hy, Nat.sub_self]; exact List.append_nil _, ?_⟩
    rw [← bytes_length, hy, List.length_append, flatMap_length' g 32 _ fun x _ => lg x]; simp
omit w hp in
theorem with_key (hp : ch.party) {j : Usize} (hj : j.val ∈ ch.parties.others .all ch.place) {y : Slice U8} (ly : y.val.length = 32) :
    channel.Channel.set_key n j y ⦃ c => ChannelIs c { ch with key := Function.update ch.key j.val (bytes y.val) } ∧
      c.parties = n.parties ∧ c.place = n.place ⦄ := by
  have big := usize_big
  have pk := pair_key
  obtain ⟨mine, lk, keys⟩ := hn.keys hp
  have lt := places_all_iff.1 (mem_others.1 hj).2
  have few := places_le hn.fine .all
  unfold channel.Channel.set_key
  simp only [moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut, bind_tc_ok, Std.uncurry_apply_pair]
  step as ⟨a, ha⟩
  step as ⟨i, hi⟩
  step as ⟨b, hb⟩
  rw [pk] at ha hb
  obtain ⟨s, back, es, ls, hback⟩ := block_mut n.keys (a := a) (b := b) (by omega) (by omega)
  simp only [es, bind_tc_ok, Std.uncurry_apply_pair]
  refine spec_bind (core.slice.Slice.copy_from_slice.step_spec _ s y (by simp [ls, ly])) fun t ht => ?_
  subst ht
  have hv := hback t ly
  generalize back t = v at hv ⊢
  have lv : v.val.length = n.keys.val.length := by rw [hv]; simp; omega
  refine (spec_ok _).2 ⟨⟨hn.parties, hn.fine, hn.place, hn.sid, hn.dg, hn.party, hn.next, hn.task, hn.listed, hn.crs, hn.kind,
    fun _ => ⟨mine, lv.trans lk, fun k hk => ?_⟩⟩, rfl, rfl⟩
  have lt' := places_all_iff.1 (mem_others.1 hk).2
  dsimp only at lt' ⊢
  by_cases c : k = j.val
  · subst c
    rw [Function.update_self, hv, bytes, bytes, List.map_append, List.map_append, List.append_assoc,
      List.drop_left' (by simp; omega), List.take_left' (by simpa using ly)]
  · refine List.ext_getElem? fun t => ?_
    rw [Function.update_of_ne c, keys k hk, hv]
    by_cases d : t < 32
    · simp only [bytes, List.getElem?_take, d, if_true, List.getElem?_drop, List.getElem?_map, List.append_assoc]
      rcases Nat.lt_or_gt_of_ne c with e | e
      · rw [List.getElem?_append_left (by simp; omega), List.getElem?_take_of_lt (by omega)]
      · rw [List.getElem?_append_right (by simp; omega), List.getElem?_append_right (by simp; omega), List.getElem?_drop]
        congr 2; simp; omega
    · simp [List.getElem?_take, d]
include hK
omit hn hp in
theorem seal_spec {c C} (hc : CoinsIs c C) (e : deal.Encapsulated) (k : Slice U8) (i : U16)
    (room : e.ciphertexts.val.length ≤ 2 ^ 30 ∧ e.secrets.val.length ≤ 2 ^ 30) : deal.Encapsulated.add e k i c ⦃ r =>
      match (C.stream calls .early "kem" i.val []).toOption.bind fun s => K.enc (bytes k.val) (s.first 32) with
      | some x => isOk r.1 = true ∧ bytes r.2.ciphertexts.val = bytes e.ciphertexts.val ++ x.1 ∧ bytes r.2.secrets.val = bytes e.secrets.val ++ x.2
      | none => isOk r.1 = false ∧ r.2 = e ⦄ := by
  have big := usize_big
  have word : bytes (Array.make 3#usize [107#u8, 101#u8, 109#u8]).to_slice.val = ascii "kem" := by decide
  unfold deal.Encapsulated.add
  simp only [Std.lift, bind_tc_ok, secret_new, secret_deref]
  refine spec_bind (early_spec hc word i) fun o ho => ?_
  generalize C.stream calls .early "kem" i.val [] = f at ho ⊢
  rcases f with _ | f <;> cases o <;> simp only [Ends] at ho <;> simp only [asks, bind_tc_ok]
  · exact (spec_ok _).2 ⟨rfl, rfl⟩
  subst ho
  refine spec_bind (bytes_yields 32#usize (MoulinUnaided.yields_opened _ (by decide) f)) fun ⟨a, _⟩ ⟨ha, _⟩ => ?_
  simp only [Std.uncurry_apply_pair]
  refine spec_bind (hK.enc k a) fun o ho => ?_
  replace ha : bytes a.val = f.first 32 := ha.trans (first_eq ..)
  show _ ⦃ r => match K.enc (bytes k.val) (f.first 32) with | some x => _ | none => _ ⦄
  have sz := hK.sizes (bytes k.val) (bytes a.val)
  rw [← ha, ← ho] at *
  rcases o with _ | ⟨x, y⟩
  · exact (spec_ok _).2 ⟨rfl, rfl⟩
  obtain ⟨s1, s2⟩ := sz _ rfl
  simp only [bytes_length] at s1 s2
  simp only [Std.uncurry_apply_pair]
  refine spec_bind (extend_spec _ _ (by simp; omega)) fun u hu => ?_
  refine spec_bind (secret_extend _ (fun _ => rfl) _ _ (by simp; omega)) fun v hv => (spec_ok _).2 ⟨rfl, ?_, ?_⟩
  · simp [hu, bytes]
  · simp [hv, bytes]
theorem encapsulate_of {c C} (hc : CoinsIs c C) {o O' r R} (ho : ComIs o O') (hr : ComIs r R) (kind : n.parties.kind ≠ .Batch)
    (inside : (∀ i ∈ ch.parties.signers, 1 ≤ i ∧ i ≤ O'.N) ∧ ch.parties.new ≤ R.N) :
    deal.Encapsulated.new n o r c ⦃ x => Ends (SealedIs ch) x (encapsulate calls K ch C O' R) ⦄ := by
  have are : PartiesAre n.parties ch.parties := ⟨hn.parties, hn.fine⟩
  have sub {j} (h : j ∈ ch.parties.keyed ch.place) : j ∈ ch.parties.places .all := (mem_others.1 (List.mem_of_mem_filter h)).2
  have few : (ch.parties.keyed ch.place).length ≤ 256 := (List.length_filter_le ..).trans (others_le hn.fine ..)
  unfold deal.Encapsulated.new deal.Encapsulated.new_loop deal.Encapsulated.none encapsulate
  refine spec_bind (keyed_spec are kind n.place) fun v hv => ?_
  rw [hn.place] at hv
  have lv : v.val.length = (ch.parties.keyed ch.place).length := by rw [← hv, nats, List.length_map]
  simp only [secret_new, bind_tc_ok]
  generalize hF : (fun j => (match (C.stream calls .early "kem" (if ch.parties.IsNew j then 128 + ch.parties.index j else ch.parties.index j) []).toOption.bind
    fun s => K.enc ((if ch.parties.IsNew j then R else O').key (ch.parties.index j)) (s.first 32) with
    | some x => .ok x | none => .error .KemKey : Except Abort (Bytes × Bytes))) = F
  let Inv (k : ℕ) (z : deal.Encapsulated × Bool) : Prop := (z.1.ciphertexts.val.length ≤ 1568 * k ∧ z.1.secrets.val.length ≤ 32 * k) ∧
    match ((ch.parties.keyed ch.place).take k).mapM F with
    | .ok t => z.2 = true ∧ bytes z.1.ciphertexts.val = t.flatMap (·.1) ∧ bytes z.1.secrets.val = t.flatMap (·.2) ∧ t.length = k ∧
        ∀ x ∈ t, x.1.length = 1568 ∧ x.2.length = 32
    | .error e => e = .KemKey ∧ z.2 = false
  refine spec_bind (index_loop _ Inv (Inv v.val.length) _ _ _ (by simp) ⟨by simp, rfl, rfl, rfl, rfl, by simp⟩ ?_ ?_) ?_
  · rintro k it it' ⟨e, valid⟩ hk en ⟨lo, inv⟩
    replace hk : k.val < v.val.length := hk
    dsimp only at lo inv
    obtain ⟨j, ej, hj⟩ := spec_imp_exists (alloc.vec.Vec.index_usize_spec v k hk)
    have at' : (ch.parties.keyed ch.place)[k.val]'(lv ▸ hk) = j.val := by simp [← hv, nats, hj]
    have mem := sub (at' ▸ List.getElem_mem _)
    simp only [deal.Encapsulated.new_loop.body, en, bind_tc_ok, Std.uncurry_apply_pair, alloc.vec.Vec.index_slice_index, ej, is_ok_eq]
    refine spec_bind (index_any_spec are mem) fun i hi => spec_bind (number_spec are mem) fun u hu => spec_bind (is_new_spec are j) fun b hb => ?_
    have lt : j.val < ch.parties.signers.length + ch.parties.new := by simpa [Parties.places] using mem
    have last {com Com'} (hcom : ComIs com Com') (ins : 1 ≤ i.val ∧ i.val ≤ Com'.N) (e1 : (if ch.parties.IsNew j.val then R else O') = Com') :
        (do let s ← committee.Committee.key com i
            let (r, out1) ← deal.Encapsulated.add e s u c
            ok (cont (it', out1, valid && isOk r)) : Result (ControlFlow _ (deal.Encapsulated × Bool))) ⦃ x =>
          ∃ s', x = cont (it', s') ∧ Inv (k.val + 1) s' ⦄ := by
      refine spec_bind (com_key w hcom ins) fun s hs => spec_bind (seal_spec w hK hc e s u (by omega)) fun ⟨res, e'⟩ hres => (spec_ok _).2 ⟨_, rfl, ?_⟩
      have un : u.val = if ch.parties.IsNew j.val then 128 + ch.parties.index j.val else ch.parties.index j.val := by
        rw [hu, Parties.index]; split_ifs <;> rfl
      have sz := fun s : Stream => hK.sizes (Com'.key i.val) (s.first 32)
      simp only [Inv]
      rw [List.take_add_one, List.getElem?_eq_getElem (lv ▸ hk), at', Option.toList_some, mapM_snoc]
      generalize List.mapM F _ = t at inv ⊢
      rw [← hF]
      dsimp only at hres ⊢
      rw [← un, e1, ← hi]
      rw [hs] at hres
      have sz' : ∀ x, ((C.stream calls .early "kem" u.val []).toOption.bind fun s => K.enc (Com'.key i.val) (s.first 32)) = some x →
          x.1.length = 1568 ∧ x.2.length = 32 := fun x hx => let ⟨s, _, h⟩ := Option.bind_eq_some_iff.1 hx; sz s x h
      generalize (Option.bind _ _ : Option (Bytes × Bytes)) = y at hres sz' ⊢
      rcases y with _ | y
      · obtain ⟨a, rfl⟩ := hres
        refine ⟨by omega, ?_⟩
        rcases t with _ | t
        exacts [⟨inv.1, by simp [inv.2]⟩, ⟨rfl, by simp [show isOk res = false from a]⟩]
      obtain ⟨a, b1, b2⟩ := hres
      obtain ⟨s1, s2⟩ := sz' y rfl
      have l1 := congrArg List.length b1
      have l2 := congrArg List.length b2
      simp only [List.length_append, bytes_length] at l1 l2
      refine ⟨by omega, ?_⟩
      rcases t with _ | t
      · exact ⟨inv.1, by simp [inv.2]⟩
      · obtain ⟨c1, c2, c3, c4, c5⟩ := inv
        refine ⟨by simp [c1, show isOk res = true from a], by rw [b1, c2]; simp, by rw [b2, c3]; simp, by simp [c4], fun x hx => ?_⟩
        rcases List.mem_append.1 hx with m | m
        exacts [c5 x m, List.mem_singleton.1 m ▸ ⟨s1, s2⟩]
    split
    · have c : ch.parties.IsNew j.val := hb.1 ‹_›
      refine last hr ?_ (if_pos c)
      rw [hi, Parties.index, if_pos c]; have : ch.parties.signers.length ≤ j.val := c; omega
    · have c : ¬ ch.parties.IsNew j.val := mt hb.2 ‹_›
      refine last ho ?_ (if_neg c)
      rw [hi, Parties.index, if_neg c, List.getD_eq_getElem _ _ (not_le.1 c)]; exact inside.1 _ (List.getElem_mem _)
  · rintro it it' z en inv
    simp only [deal.Encapsulated.new_loop.body, en, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, inv⟩
  rintro ⟨e, valid⟩ ⟨-, inv⟩
  rw [List.take_of_length_le lv.ge] at inv
  simp only [Std.uncurry_apply_pair, check_eq, bind_tc_ok]
  generalize List.mapM F _ = t at inv ⊢
  rcases t with _ | t
  · obtain ⟨rfl, rfl⟩ := inv
    simp only [asks, if_false, bind_tc_ok]; exact (spec_ok _).2 rfl
  · obtain ⟨rfl, a1, a2, a3, a4⟩ := inv
    simp only [asks, if_true, bind_tc_ok]; exact (spec_ok _).2 ⟨a1, a2, a3.trans lv, a4⟩
omit w hK hn hp in
/-- The key with place j, from this party's encapsulation x and the ciphertext y that came. -/
def pairKey (K : Kem) (ch : Chan) (seed ctx : Bytes) (z : ℕ × (Bytes × Bytes) × Bytes) : Except Abort (ℕ × Bytes) :=
  match K.dec seed z.2.2 with
  | none => .error .KemKey
  | some s =>
    let cts := if z.1 < ch.place then [z.2.2, z.2.1.1] else [z.2.1.1, z.2.2]
    let me := ch.parties.number ch.place; let it := ch.parties.number z.1
    pure (z.1, xor ((calls.prf z.2.1.2 (purpose "pair") ([me, it, ctx] ++ cts)).first 32)
      ((calls.prf s (purpose "pair") ([it, me, ctx] ++ cts)).first 32))
theorem set_key_spec {e mine} (he : SealedIs ch e mine) {n' key} (hn' : ChannelIs n' { ch with key := key }) (seed : Slice U8)
    (ctx : Array U8 64#usize) (full : seed.val.length = 64) {y : Slice U8} (hy : y.val.length = 1568 * mine.length) {k j : Usize} (hk : k.val < mine.length)
    (few : mine.length ≤ 256) (hj : j.val ∈ ch.parties.others .all ch.place) : deal.Encapsulated.set_key e n' seed ctx y k j ⦃ r =>
      r.2.parties = n'.parties ∧ match pairKey K ch (bytes seed.val) (bytes ctx.val)
        (j.val, mine[k.val], ((bytes y.val).drop (1568 * k.val)).take 1568) with
      | .ok z => r.1 = true ∧ z.1 = j.val ∧ ChannelIs r.2 { ch with key := Function.update key j.val z.2 }
      | .error a => a = .KemKey ∧ r.1 = false ∧ r.2 = n' ⦄ := by
  have big := usize_big
  have kc : ext.KEM_CIPHERTEXT.val = 1568 := by unfold ext.KEM_CIPHERTEXT; rfl
  have lab : bytes labels.PAIR.val = purpose "pair" := by unfold labels.PAIR; rw [toStr_bytes _ (by decide)]; decide
  have are : PartiesAre n'.parties ch.parties := ⟨hn'.parties, hn'.fine⟩
  have me : n'.place.val ∈ ch.parties.places .all := hn'.place ▸ (hn.keys hp).1
  obtain ⟨c1, c2, -, c3⟩ := he
  have l1 : e.ciphertexts.val.length = 1568 * mine.length := by
    rw [← bytes_length, c1, flatMap_length' _ 1568 _ fun x m => (c3 x m).1]
  have l2 : e.secrets.val.length = 32 * mine.length := by
    rw [← bytes_length, c2, flatMap_length' _ 32 _ fun x m => (c3 x m).2]
  have cut (l : List U8) (a b c : ℕ) (h : b = a + c) : bytes (l.slice a b) = ((bytes l).drop a).take c := by
    rw [List.slice, bytes, bytes, List.map_take, List.map_drop, h, Nat.add_sub_cancel_left]
  unfold deal.Encapsulated.set_key pairKey
  step as ⟨a, ha⟩
  step as ⟨i, hi⟩
  step as ⟨b, hb⟩
  rw [kc] at ha hb
  step as ⟨s, hs, _⟩
  have hs' : bytes s.val = ((bytes y.val).drop (1568 * k.val)).take 1568 := by rw [hs, cut _ _ _ 1568 (by omega), ha]
  refine spec_bind (hK.dec seed s full) fun o ho => ?_
  rw [hs'] at ho
  rw [← ho]
  rcases o with _ | z
  · exact (spec_ok _).2 ⟨rfl, rfl, rfl, rfl⟩
  simp only [Option.map_some, secret_deref, bind_tc_ok, Std.lift]
  step as ⟨s1, h1, _⟩
  refine spec_bind (to_vec_spec s1) fun lo hlo => ?_
  step as ⟨s2, h2, _⟩
  refine spec_bind (to_vec_spec s2) fun hi' hhi => ?_
  have e1 : bytes lo.val = mine[k.val].1 := by
    rw [hlo, h1, cut _ _ _ 1568 (by omega), ha, c1, piece_flatMap _ 1568 _ (fun x m => (c3 x m).1) _ hk]
  have e2 : bytes hi'.val = ((bytes y.val).drop (1568 * k.val)).take 1568 := by rw [hhi, h2, cut _ _ _ 1568 (by omega), ha]
  refine spec_bind (Pₘ := fun p : alloc.vec.Vec U8 × alloc.vec.Vec U8 => [bytes p.1.val, bytes p.2.val] =
    if j.val < ch.place then [bytes hi'.val, bytes lo.val] else [bytes lo.val, bytes hi'.val]) ?_ ?_
  · have pl : n'.place.val = ch.place := hn'.place
    split
    · exact (spec_ok _).2 (by rw [if_pos (by scalar_tac)])
    · exact (spec_ok _).2 (by rw [if_neg (by scalar_tac)])
  rintro ⟨u, v⟩ huv
  rw [e1, e2] at huv
  simp only [Std.uncurry_apply_pair]
  refine spec_bind (number_bytes_spec are me) fun p hp' => spec_bind (number_bytes_spec are (mem_others.1 hj).2) fun r hr => ?_
  rw [show n'.place.val = ch.place from hn'.place] at hp'
  step as ⟨i1, g1⟩
  step as ⟨i2, g2⟩
  step as ⟨i3, g3⟩
  step as ⟨s3, h3, _⟩
  have e3 : bytes s3.val = mine[k.val].2 := by
    rw [h3, cut _ _ _ 32 (by omega), g1, c2, piece_flatMap _ 32 _ (fun x m => (c3 x m).2) _ hk]
  refine spec_bind (answers.prf _ _ _) fun st hst => spec_bind (answers.prf _ _ _) fun st' hst' => ?_
  refine spec_bind (joined_spec hst hst') fun t ht => ?_
  obtain ⟨t', et, ht'⟩ := whole_array t
  simp only [et, bind_tc_ok]
  refine spec_bind (with_key hn' hp hj (y := t') (by simp [ht'])) fun c ⟨d1, d2, _⟩ => (spec_ok _).2 ⟨d2, rfl, rfl, ?_⟩
  rw [ht', ht, lab, e3] at d1
  rw [← huv]
  simpa [parts, hp', hr] using d1
theorem set_keys_of {e mine} (he : SealedIs ch e mine) (kind : n.parties.kind ≠ .Batch) (seed : Slice U8) (ctx : Array U8 64#usize)
    (full : seed.val.length = 64) {y : Slice U8} (hy : y.val.length = 1568 * mine.length) : deal.Encapsulated.set_keys e n seed ctx y ⦃ x =>
      Ends (fun _ ch' => ChannelIs x.2.2 ch' ∧ ch' = { ch with key := ch'.key } ∧ x.2.2.parties = n.parties) x.1
        (setKeys calls K ch (bytes seed.val) (bytes ctx.val) mine (bytes y.val)) ⦄ := by
  have are : PartiesAre n.parties ch.parties := ⟨hn.parties, hn.fine⟩
  have lm := he.2.2.1
  have few : (ch.parties.keyed ch.place).length ≤ 256 := (List.length_filter_le ..).trans (others_le hn.fine ..)
  have once : (ch.parties.keyed ch.place).Nodup := ((others_sorted ..).imp ne_of_lt).filter _
  set Z := (ch.parties.keyed ch.place).zip (mine.zip (cut (mine.map fun _ => 1568) (bytes y.val))) with hZ
  have pieces := zip_cut 1568 mine (bytes y.val) 0
  rw [Nat.mul_zero, List.drop_zero] at pieces
  have lz : Z.length = mine.length := by rw [hZ, pieces]; simp [lm]
  have at' (k) (hk : k < mine.length) : Z[k]'(lz ▸ hk) =
      ((ch.parties.keyed ch.place)[k]'(lm ▸ hk), mine[k], ((bytes y.val).drop (1568 * k)).take 1568) := by
    simp only [hZ, pieces, List.getElem_zip, List.getElem_map, List.getElem_zipIdx, Nat.zero_add]
  let F := pairKey K ch (bytes seed.val) (bytes ctx.val)
  have spec : setKeys calls K ch (bytes seed.val) (bytes ctx.val) mine (bytes y.val) =
    Z.mapM F >>= fun keys => pure { ch with key := fun j => (keys.lookup j).getD (ch.key j) } := rfl
  rw [spec]
  unfold deal.Encapsulated.set_keys deal.Encapsulated.set_keys_loop
  refine spec_bind (keyed_spec are kind n.place) fun v hv => ?_
  rw [hn.place] at hv
  have lv : v.val.length = mine.length := by rw [lm, ← hv, nats, List.length_map]
  let Inv (k : ℕ) (z : channel.Channel × Bool) : Prop := z.1.parties = n.parties ∧ match (Z.take k).mapM F with
    | .ok t => z.2 = true ∧ t.map (·.1) = (ch.parties.keyed ch.place).take k ∧
        ChannelIs z.1 { ch with key := fun j => (t.lookup j).getD (ch.key j) }
    | .error a => a = .KemKey ∧ z.2 = false ∧ ∃ key, ChannelIs z.1 { ch with key := key }
  refine spec_bind (index_loop _ Inv (Inv v.val.length) _ _ _ (by simp) ⟨rfl, rfl, rfl, hn⟩ ?_ ?_) ?_
  · rintro k it it' ⟨c, valid⟩ hk en ⟨same, inv⟩
    replace hk : k.val < mine.length := lv ▸ hk
    obtain ⟨j, ej, hj⟩ := spec_imp_exists (alloc.vec.Vec.index_usize_spec v k (show k.val < v.val.length by omega))
    have jk : (ch.parties.keyed ch.place)[k.val]'(lm ▸ hk) = j.val := by simp [← hv, nats, hj]
    have mem : j.val ∈ ch.parties.others .all ch.place := List.mem_of_mem_filter (jk ▸ List.getElem_mem _)
    have fresh : j.val ∉ (ch.parties.keyed ch.place).take k.val := fun m => by
      obtain ⟨i, hi, ei⟩ := List.getElem_of_mem m
      rw [List.length_take] at hi
      rw [List.getElem_take, ← jk, once.getElem_inj_iff] at ei; omega
    obtain ⟨key, hc, same'⟩ : ∃ key, ChannelIs c { ch with key := key } ∧
        ∀ t, (Z.take k.val).mapM F = .ok t → key = fun j => (t.lookup j).getD (ch.key j) := by
      generalize List.mapM F _ = o at inv
      rcases o with _ | t
      · obtain ⟨-, -, key, h⟩ := inv; exact ⟨key, h, fun _ e => by cases e⟩
      · exact ⟨_, inv.2.2, fun _ e => by rw [Except.ok.inj e]⟩
    simp only [deal.Encapsulated.set_keys_loop.body, en, bind_tc_ok, Std.uncurry_apply_pair, alloc.vec.Vec.index_slice_index, ej]
    refine spec_bind (set_key_spec w hK hn hp he hc seed ctx full hy hk (by omega) mem) fun ⟨b, c'⟩ ⟨d1, d2⟩ =>
      (spec_ok _).2 ⟨_, rfl, d1.trans same, ?_⟩
    rw [List.take_add_one, List.getElem?_eq_getElem (lz ▸ hk), at' _ hk, jk, Option.toList_some, mapM_snoc]
    generalize List.mapM F _ = o at inv same' ⊢
    change match F _ with | .ok z => _ | .error a => _ at d2
    generalize F _ = z at d2 ⊢
    rcases o with _ | t <;> rcases z with _ | z
    · obtain ⟨-, -, rfl⟩ := d2; exact ⟨inv.1, by simp [show valid = false from inv.2.1], key, hc⟩
    · exact ⟨inv.1, by simp [show valid = false from inv.2.1], _, d2.2.2⟩
    · obtain ⟨rfl, b0, rfl⟩ := d2; exact ⟨rfl, by simp [show b = false from b0], key, hc⟩
    · obtain ⟨b1, z1, hc'⟩ := d2
      obtain rfl := same' t rfl
      obtain ⟨v1, firsts, -⟩ := inv
      refine ⟨by simp [show valid = true from v1, show b = true from b1], ?_, ?_⟩
      · rw [List.map_append, firsts, List.take_add_one, List.getElem?_eq_getElem (lm ▸ hk), jk]; simp [z1]
      · have none : t.lookup j.val = none := List.lookup_eq_none_iff.2 fun p m => by
          have : p.1 ∈ t.map (·.1) := List.mem_map_of_mem m
          rw [firsts] at this
          simpa using fun c : j.val = p.1 => fresh (c ▸ this)
        convert hc' using 2
        funext i
        obtain ⟨z1', z2⟩ := z
        obtain rfl : z1' = j.val := z1
        by_cases c : i = j.val
        · subst c; simp [List.lookup_append, none]
        · simp [List.lookup_append, Function.update_of_ne c, List.lookup, beq_eq_false_iff_ne.2 c]
  · rintro it it' z en inv
    simp only [deal.Encapsulated.set_keys_loop.body, en, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, inv⟩
  rintro ⟨c, valid⟩ ⟨same, inv⟩
  rw [List.take_of_length_le (by omega : Z.length ≤ v.val.length)] at inv
  simp only [Std.uncurry_apply_pair, check_eq, bind_tc_ok, secret_new]
  generalize List.mapM F _ = t at inv ⊢
  rcases t with _ | t
  · obtain ⟨rfl, rfl, -⟩ := inv; exact (spec_ok _).2 rfl
  · obtain ⟨rfl, -, a⟩ := inv; exact (spec_ok _).2 ⟨a, rfl, same⟩
end Refine.MoulinUnaided.Wire
