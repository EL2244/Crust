import Refine.GraupelKeygen.Proof.Draws
import Refine.MoulinUnaided.Proof.KeySteps
import Refine.GraupelReshare.Proof.NewRun
/-! # src/early.rs: capsules and pair keys -/
noncomputable section
namespace Refine.GraupelKeygen
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common _root_.Moulin Rust graupel_keygen Refine.MoulinUnaided Refine.MoulinUnaided.Wire
open _root_.Graupel (ZQ RQ chainPrimes)
open _root_.Graupel.Keygen.Checks (prime primeQ digit)
open Refine.GraupelFhe (Limbs IsRing)
variable [X : graupel_keygen.Ext] {U : Outside}
variable {E ε ω : Type} {I : moulin_mpc.engine.Engine E} {s : early.Early E} {ch : Chan} {st : Early ε ω} {C : Committee}

omit X in
theorem zz_deref {Z : Type} (i : zeroize.Zeroize Z) (x : zeroize.Zeroizing Z) :
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref i x = ok x.val := rfl
omit X in
theorem capsule_val : early.CAPSULE = 1568#usize := by unfold early.CAPSULE; rfl
omit X in
theorem others_first (N j : ℕ) (h : j < N) : ((first N).others .all j).length = N - 1 ∧ ((first N).others .signers j) = (first N).others .all j ∧
    ∀ k ∈ (first N).others .all j, k < N ∧ k ≠ j := by
  have e : (first N).places .all = List.range N := by simp [first, Parties.places]
  have e' : (first N).places .signers = List.range N := by simp [first, Parties.places]
  refine ⟨by rw [Parties.others, e, List.length_erase_of_mem (List.mem_range.2 h), List.length_range], by rw [Parties.others, Parties.others, e, e'],
    fun k hk => ⟨by simpa [e] using (mem_others.1 hk).2, (mem_others.1 hk).1⟩⟩
theorem keyed_all {c N} (hc : ChannelIs c ch) (crs : ch.crs = none) (hN : ch.parties = first N) :
    moulin_mpc.parties.Parties.keyed c.parties c.place ⦃ v => nats v.val = ch.parties.others .all ch.place ⦄ :=
  spec_mono (keyed_spec ⟨hc.parties, hc.fine⟩ (hc.kind crs) c.place) fun v hv => by
    rw [hv, hc.place, Parties.keyed, hN]; exact List.filter_eq_self.2 fun _ _ => by simp [first]
theorem hash_spec (h : Hashes U) (k : Kems U) {com} (hc : ComIs com C) (hv : C.Valid U) :
    graupel_reshare.Committee.hash com ⦃ d => bytes d.val = C.hash U ⦄ := by
  have e : owned com.keys.val = C.keys := hc.2.2
  unfold graupel_reshare.Committee.hash Committee.hash
  rw [← hc.1, ← hc.2.1, ← e]
  have := h.committee com.threshold com.order com.keys.deref (by have := hv.2.2.1; simpa [Committee.N, ← e, owned] using this) fun y hy => by
    have := k.sizes.1 _ (hv.2.2.2.2 (bytes y.val) (e ▸ List.mem_map_of_mem (by simpa using hy))); simpa using this
  simpa using this

/-- The capsules a and their secrets b are those of mine. -/
def Sealed (a b : List U8) (mine : List (Bytes × Bytes)) : Prop :=
  bytes a = mine.flatMap (·.1) ∧ bytes b = mine.flatMap (·.2) ∧ ∀ x ∈ mine, x.1.length = 1568 ∧ x.2.length = 32
omit X in
theorem Sealed.length {a b mine} (h : Sealed a b mine) : a.length = 1568 * mine.length ∧ b.length = 32 * mine.length :=
  ⟨by rw [← bytes_length, h.1, flatMap_length' _ 1568 _ fun x m => (h.2.2 x m).1],
    by rw [← bytes_length, h.2.1, flatMap_length' _ 32 _ fun x m => (h.2.2 x m).2]⟩
def sealTo (U : Outside) (C : Committee) (c : Coins) (j : ℕ) : Except Abort (Bytes × Bytes) := do
  match U.enc (C.keys.getD j []) ((← c.stream calls .early "kem" (j + 1) []).first 32) with
  | some x => pure x | none => .error .KemKey
theorem seal_one (hK : Kems U) {c} (hc : CoinsIs s.coins c) (hcom : ComIs s.committee C) (j : Usize) (hj : j.val < C.N) (few : C.N ≤ 128)
    (room : s.capsules.val.length ≤ 2 ^ 30 ∧ (alloc.vec.Vec.val s.secrets).length ≤ 2 ^ 30) :
    early.Early.encapsulate_to I s (.Ok ()) j ⦃ r => match sealTo U C c j.val with
      | .error e => r = (.Err e, s)
      | .ok x => (x.1.length = 1568 ∧ x.2.length = 32) ∧ ∃ a b : alloc.vec.Vec U8, r = (.Ok (), { s with capsules := a, secrets := b }) ∧
        bytes a.val = bytes s.capsules.val ++ x.1 ∧ bytes b.val = bytes (alloc.vec.Vec.val s.secrets) ++ x.2 ⦄ := by
  have big := usize_big
  have word : bytes (Array.make 3#usize [107#u8, 101#u8, 109#u8]).to_slice.val = Wire.ascii "kem" := by decide
  have e : owned s.committee.keys.val = C.keys := hcom.2.2
  have lk : s.committee.keys.val.length = C.N := by rw [Committee.N, ← e]; simp [owned]
  unfold early.Early.encapsulate_to sealTo
  simp only [asks, Std.lift, bind_tc_ok, secret_new, secret_deref]
  refine spec_bind (U16.add_spec (by scalar_tac)) fun i hi => ?_
  have hi : i.val = j.val + 1 := by scalar_tac
  refine spec_bind (early_spec hc word i) fun o ho => ?_
  rw [hi] at ho
  generalize c.stream calls .early "kem" (j.val + 1) [] = f at ho ⊢
  rcases f with _ | f <;> cases o <;> simp only [Ends] at ho <;> simp only [asks, bind_tc_ok, ok_bind, err_bind]
  · subst ho; exact (spec_ok _).2 rfl
  subst ho
  refine spec_bind (bytes_yields 32#usize (MoulinUnaided.yields_opened _ (by decide) f)) fun ⟨a, _⟩ ⟨ha, _⟩ => ?_
  simp only [Std.uncurry_apply_pair, alloc.vec.Vec.index_slice_index]
  refine spec_bind (alloc.vec.Vec.index_usize_spec _ j (by simp; omega)) fun k hk => spec_bind (hK.enc _ a) fun o ho => ?_
  replace ha : bytes a.val = f.first 32 := ha.trans (first_eq ..)
  have ek : bytes (alloc.vec.Vec.deref k).val = C.keys.getD j.val [] := by
    rw [← e, List.getD_eq_getElem _ _ (by simp [owned]; omega)]; simp [owned, hk]
  have sz := hK.sizes.2 (C.keys.getD j.val []) (f.first 32)
  rw [ek, ha] at ho
  rw [← ho] at sz ⊢
  rcases o with _ | ⟨x, y⟩
  · exact (spec_ok _).2 rfl
  have s1 : x.val.length = 1568 := by simpa using sz _ rfl
  obtain ⟨u, eu, hu⟩ := whole_array y.val
  simp only [Std.uncurry_apply_pair, zz_deref, bind_tc_ok, eu]
  refine spec_bind (extend_spec _ _ (by simp; omega)) fun v hv => ?_
  refine spec_bind (secret_extend _ (fun _ => rfl) _ _ (by simp [hu]; omega)) fun v' hv' => (spec_ok _).2 ⟨by simp [s1], v, v', rfl, ?_, ?_⟩
  · simp [hv]
  · simp [hv', hu]
theorem encapsulate_spec (hK : Kems U) {c} (hc : CoinsIs s.coins c) (hn : ChannelIs s.channel ch) (p : ch.party) (crs : ch.crs = none)
    (hN : ch.parties = first C.N) (hcom : ComIs s.committee C) (few : C.N ≤ 128) (e : st.com = C)
    (new : s.capsules.val = [] ∧ alloc.vec.Vec.val s.secrets = []) : early.Early.encapsulate I s ⦃ r =>
      ∃ a b : alloc.vec.Vec U8, r.2 = { s with capsules := a, secrets := b } ∧
        Ends (fun _ mine => Sealed a.val b.val mine ∧ mine.length = C.N - 1) r.1 (st.encapsulate calls U ch c) ⦄ := by
  have me : ch.place < C.N := by simpa [hN, first, Parties.places] using (hn.keys p).1
  obtain ⟨lo, -, mem⟩ := others_first C.N ch.place me
  have spec : st.encapsulate calls U ch c = ((first C.N).others .all ch.place).mapM (sealTo U C c) := by
    unfold Early.encapsulate; rw [hN, e]; rfl
  rw [spec]
  unfold early.Early.encapsulate early.Early.encapsulate_loop
  refine spec_bind (keyed_all hn crs hN) fun v hv => ?_
  rw [hN] at hv
  generalize (first C.N).others .all ch.place = L at *
  have lv : v.val.length = L.length := by rw [← hv, nats, List.length_map]
  let Inv (k : ℕ) (a b : alloc.vec.Vec U8) (r : core.result.Result Unit Abort) : Prop :=
    Ends (fun _ t => Sealed a.val b.val t ∧ t.length = k) r ((L.take k).mapM (sealTo U C c))
  refine index_loop _ (fun k (z : early.Early E × core.result.Result Unit Abort) => ∃ a b, z.1 = { s with capsules := a, secrets := b } ∧ Inv k a b z.2)
    _ _ _ _ (by simp) ⟨s.capsules, s.secrets, rfl, ⟨by simp [new.1], by simp [new.2], nofun⟩, rfl⟩ ?_ ?_
  · rintro k it it' ⟨_, r⟩ hk en ⟨a, b, rfl, inv⟩
    replace hk : k.val < v.val.length := hk
    obtain ⟨j, ej, hj⟩ := spec_imp_exists (alloc.vec.Vec.index_usize_spec v k hk)
    have at' : L[k.val]'(lv ▸ hk) = j.val := by simp [← hv, nats, hj]
    simp only [early.Early.encapsulate_loop.body, en, bind_tc_ok, Std.uncurry_apply_pair, alloc.vec.Vec.index_slice_index, ej]
    simp only [Inv]
    rw [List.take_add_one, List.getElem?_eq_getElem (lv ▸ hk), at', Option.toList_some, mapM_snoc]
    rcases inv.split with ⟨z, e1, e2⟩ | ⟨_, t, e1, e2, ht, lt⟩ <;> dsimp only at e1 <;> subst e1 <;> rw [e2]
    · simp only [early.Early.encapsulate_to, asks, bind_tc_ok, Std.uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, a, b, rfl, rfl⟩
    have := ht.length
    refine spec_bind (seal_one (s := { s with capsules := a, secrets := b }) hK hc hcom j (mem _ (at' ▸ List.getElem_mem _)).1 few
      (by dsimp only; omega)) fun r hr => ?_
    rw [ok_bind]
    generalize sealTo U C c j.val = y at hr ⊢
    rcases y with y | y
    · obtain rfl := hr; exact (spec_ok _).2 ⟨_, rfl, a, b, rfl, rfl⟩
    · obtain ⟨sz, a', b', rfl, h1, h2⟩ := hr
      refine (spec_ok _).2 ⟨_, rfl, a', b', rfl, ⟨by rw [h1, ht.1]; simp, by rw [h2, ht.2.1]; simp, fun x hx => ?_⟩, by simp [lt]⟩
      rcases List.mem_append.1 hx with m | m
      exacts [ht.2.2 x m, List.mem_singleton.1 m ▸ sz]
  · rintro it it' ⟨_, r⟩ en ⟨a, b, rfl, inv⟩
    simp only [early.Early.encapsulate_loop.body, en, bind_tc_ok, Std.uncurry_apply_pair]
    refine (spec_ok _).2 ⟨_, rfl, a, b, rfl, ?_⟩
    simp only [Inv] at inv
    rw [List.take_of_length_le (by simp [lv])] at inv
    simpa [lv, lo] using inv

theorem xor_spec (x y : zeroize.Zeroizing (Array U8 32#usize)) : early.Early.set_key_loop ⟨0#usize, moulin_mpc.channel.PAIR_KEY⟩ x y ⦃ r =>
    bytes r.val.val = Wire.xor (bytes x.val.val) (bytes y.val.val) ⦄ := by
  have lx : x.val.val.length = 32 := x.val.property
  have ly : y.val.val.length = 32 := y.val.property
  unfold early.Early.set_key_loop
  refine spec_mono (set_loop Eq (fun s : zeroize.Zeroizing (Array U8 32#usize) => s.val.val) (fun i : Fin 32 => x.val.val[i.val]!)
    (fun i => x.val.val[i.val]! ^^^ y.val.val[i.val]!) _ pair_key ⟨lx, fun _ _ => rfl⟩ ?_ ?_) fun r hr => ?_
  · intro i it it' s hi len e hs
    simp only [early.Early.set_key_loop.body, e, bind_tc_ok, zz_deref, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut,
      Std.uncurry_apply_pair, Std.lift]
    step as ⟨u, hu⟩
    step as ⟨v, hv⟩
    step as ⟨s', hs'⟩
    exact ⟨_, v ^^^ u, rfl, by simp [hs'], by rw [hv, hs, hu, getElem!_pos y.val.val _ (by omega)]⟩
  · intro it it' s e; simp only [early.Early.set_key_loop.body, e, bind_tc_ok]; rfl
  rw [Wire.xor]
  refine List.ext_getElem (by simp [bytes, hr.1, lx, ly]) fun i h1 _ => ?_
  have hi : i < 32 := by simpa [bytes, hr.1] using h1
  have := hr.2 ⟨i, hi⟩ hi
  dsimp only at this
  rw [getElem!_pos r.val.val i (hr.1.symm ▸ hi), getElem!_pos x.val.val i (lx.symm ▸ hi), getElem!_pos y.val.val i (ly.symm ▸ hi)] at this
  simp only [bytes, List.getElem_map, List.getElem_zipWith, this]
  exact Fin.ext (by simp [byte]; exact (Nat.mod_eq_of_lt (Nat.xor_lt_two_pow (n := 8) (byte _).2 (byte _).2)).symm)
/-- The key with place j, from this party's capsule x and the capsule y that came. -/
def keyWith (U : Outside) (kem ctx : Bytes) (me : ℕ) (z : ℕ × (Bytes × Bytes) × Bytes) : Except Abort (ℕ × Bytes) :=
  match U.dec kem z.2.2 with
  | none => .error .KemKey
  | some y => let half (secret : Bytes) (a b : ℕ) :=
      U.pairHalf secret (a + 1) (b + 1) ctx (if me < z.1 then z.2.1.1 else z.2.2) (if me < z.1 then z.2.2 else z.2.1.1)
    pure (z.1, Wire.xor (half z.2.1.2 me z.1) (half y z.1 me))
theorem key_one (hU : Lawful U) {mine} (he : Sealed s.capsules.val (alloc.vec.Vec.val s.secrets) mine) (hn : ChannelIs s.channel ch) (p : ch.party)
    (ctx) (y : Slice U8) (ly : y.val.length = 1568) {k j : Usize} (hk : k.val < mine.length) (few : mine.length ≤ 128)
    (hj : j.val ∈ ch.parties.others .all ch.place) (small : j.val < 128 ∧ ch.place < 128) : early.Early.set_key I s (.Ok ()) ctx k j y ⦃ r =>
      match keyWith U (bytes s.kem_seed.val.val) (bytes ctx.val) ch.place (j.val, mine[k.val], bytes y.val) with
      | .error a => r = (.Err a, s)
      | .ok z => z.1 = j.val ∧ ∃ c, r = (.Ok (), { s with channel := c }) ∧ ChannelIs c { ch with key := Function.update ch.key j.val z.2 } ⦄ := by
  have big := usize_big
  obtain ⟨l1, l2⟩ := he.length
  obtain ⟨c1, c2, c3⟩ := he
  have pl := hn.place
  have cut (l : List U8) (a b c : ℕ) (h : b = a + c) : bytes (l.slice a b) = ((bytes l).drop a).take c := by
    rw [List.slice, bytes, bytes, List.map_take, List.map_drop, h, Nat.add_sub_cancel_left]
  unfold early.Early.set_key keyWith
  simp only [asks, bind_tc_ok, capsule_val, zz_deref, secret_deref]
  step as ⟨a, ha⟩
  step as ⟨i, hi⟩
  step as ⟨b, hb⟩
  step as ⟨sent, hs, ls⟩
  have e1 : bytes sent.val = mine[k.val].1 := by
    rw [hs, cut _ _ _ 1568 (by omega), ha, c1, piece_flatMap _ 1568 _ (fun x m => (c3 x m).1) _ hk]
  have ls : sent.val.length = 1568 := by rw [← bytes_length, e1]; exact (c3 _ (List.getElem_mem _)).1
  refine spec_bind (hU.2.1.dec _ y) fun o ho => ?_
  rw [← ho]
  rcases o with _ | z
  · exact (spec_ok _).2 rfl
  simp only [Option.map_some]
  refine spec_bind (Pₘ := fun q : Slice U8 × Slice U8 => q = if ch.place < j.val then (sent, y) else (y, sent)) ?_ ?_
  · unfold early.in_order
    split
    · exact (spec_ok _).2 (by rw [if_pos (by scalar_tac)])
    · exact (spec_ok _).2 (by rw [if_neg (by scalar_tac)])
  rintro ⟨low, high⟩ hq
  have q1 : bytes low.val = (if ch.place < j.val then mine[k.val].1 else bytes y.val) ∧ low.val.length = 1568 := by
    split_ifs at hq ⊢ <;> cases hq <;> first | exact ⟨e1, ls⟩ | exact ⟨rfl, ly⟩
  have q2 : bytes high.val = (if ch.place < j.val then bytes y.val else mine[k.val].1) ∧ high.val.length = 1568 := by
    split_ifs at hq ⊢ <;> cases hq <;> first | exact ⟨e1, ls⟩ | exact ⟨rfl, ly⟩
  simp only [Std.uncurry_apply_pair]
  step as ⟨i1, g1⟩
  step as ⟨i2, g2⟩
  step as ⟨i3, g3⟩
  step as ⟨ours, h3, _⟩
  have e3 : bytes ours.val = mine[k.val].2 := by
    rw [h3, cut _ _ _ 32 (by omega), g1, c2, piece_flatMap _ 32 _ (fun x m => (c3 x m).2) _ hk]
  step as ⟨m1, n1⟩
  step as ⟨m2, n2⟩
  refine spec_bind (hU.2.2.1.pairHalf ours m1 m2 ctx low high (by rw [← bytes_length, e3]; exact (c3 _ (List.getElem_mem _)).2) (by omega) (by omega)
    q1.2 q2.2) fun key hkey => ?_
  obtain ⟨u, eu, hu⟩ := whole_array z.val
  simp only [eu, bind_tc_ok]
  step as ⟨m3, n3⟩
  step as ⟨m4, n4⟩
  refine spec_bind (hU.2.2.1.pairHalf u m3 m4 ctx low high (by simp [hu]) (by omega) (by omega) q1.2 q2.2) fun part hpart => ?_
  refine spec_bind (xor_spec key part) fun t ht => ?_
  obtain ⟨t', et, ht'⟩ := whole_array t.val
  simp only [et, bind_tc_ok]
  refine spec_bind (with_key hn p hj (y := t') (by simp [ht'])) fun c ⟨d1, _⟩ => (spec_ok _).2 ⟨rfl, c, rfl, ?_⟩
  rw [ht', ht, hkey, hpart, e3, hu, q1.1, q2.1, n1, n2, n3, n4, pl] at d1
  exact d1
theorem set_keys_spec (hU : Lawful U) {mine} (he : Sealed s.capsules.val (alloc.vec.Vec.val s.secrets) mine) (lm : mine.length = C.N - 1)
    (hn : ChannelIs s.channel ch) (p : ch.party) (crs : ch.crs = none) (hN : ch.parties = first C.N) (hcom : ComIs s.committee C) (hv : C.Valid U)
    (e : st.com = C) (kem : bytes s.kem_seed.val.val = st.kem) (y : Slice U8) (hy : y.val.length = 1568 * mine.length) :
    early.Early.set_keys I s y ⦃ r => Ends (fun _ ch' => ∃ c a b key, r.2 = { s with channel := c, kem_seed := a, secrets := b } ∧
      ch' = { ch with key := key } ∧ ChannelIs c ch') r.1 (st.setKeys U ch mine (bytes y.val)) ⦄ := by
  have big := usize_big
  have few := hv.2.2.1
  have me : ch.place < C.N := by simpa [hN, first, Parties.places] using (hn.keys p).1
  obtain ⟨lo, -, mem⟩ := others_first C.N ch.place me
  rw [← hN] at lo mem
  have once : (ch.parties.others .all ch.place).Nodup := (others_sorted ..).imp ne_of_lt
  set Z := (ch.parties.others .all ch.place).zip (mine.zip (cut (mine.map fun _ => 1568) (bytes y.val))) with hZ
  have pieces := zip_cut 1568 mine (bytes y.val) 0
  rw [Nat.mul_zero, List.drop_zero] at pieces
  have lm' : mine.length = (ch.parties.others .all ch.place).length := lm.trans lo.symm
  have lz : Z.length = mine.length := by rw [hZ, pieces]; simp [lm']
  have at' (k) (hk : k < mine.length) : Z[k]'(lz ▸ hk) =
      ((ch.parties.others .all ch.place)[k]'(lm' ▸ hk), mine[k], ((bytes y.val).drop (1568 * k)).take 1568) := by
    simp only [hZ, pieces, List.getElem_zip, List.getElem_map, List.getElem_zipIdx, Nat.zero_add]
  let F := keyWith U st.kem (C.hash U) ch.place
  have spec : st.setKeys U ch mine (bytes y.val) =
    Z.mapM F >>= fun keys => pure { ch with key := fun j => (keys.lookup j).getD (ch.key j) } := by subst e; rfl
  rw [spec]
  unfold early.Early.set_keys early.Early.set_keys_loop
  refine spec_bind (keyed_all hn crs hN) fun v hv' => spec_bind (hash_spec hU.2.2.1 hU.2.1 hcom hv) fun ctx hctx => ?_
  have lv : v.val.length = mine.length := by rw [lm', ← hv', nats, List.length_map]
  let Inv (k : ℕ) (z : early.Early E × core.result.Result Unit Abort) : Prop := ∃ c, z.1 = { s with channel := c } ∧
    Ends (fun _ t => t.map (·.1) = (ch.parties.others .all ch.place).take k ∧
      ChannelIs c { ch with key := fun j => (t.lookup j).getD (ch.key j) }) z.2 ((Z.take k).mapM F)
  refine spec_bind (index_loop _ Inv (Inv v.val.length) _ _ _ (by simp) ⟨_, rfl, rfl, hn⟩ ?_ ?_) ?_
  · rintro k it it' ⟨_, r⟩ hk en ⟨c, rfl, inv⟩
    replace hk : k.val < mine.length := lv ▸ hk
    obtain ⟨j, ej, hj⟩ := spec_imp_exists (alloc.vec.Vec.index_usize_spec v k (show k.val < v.val.length by omega))
    have jk : (ch.parties.others .all ch.place)[k.val]'(lm' ▸ hk) = j.val := by simp [← hv', nats, hj]
    have mj : j.val ∈ ch.parties.others .all ch.place := jk ▸ List.getElem_mem _
    have fresh : j.val ∉ (ch.parties.others .all ch.place).take k.val := fun m => by
      obtain ⟨i, hi, ei⟩ := List.getElem_of_mem m
      rw [List.length_take] at hi
      rw [List.getElem_take, ← jk, once.getElem_inj_iff] at ei; omega
    simp only [early.Early.set_keys_loop.body, en, bind_tc_ok, Std.uncurry_apply_pair, alloc.vec.Vec.index_slice_index, ej, capsule_val]
    step as ⟨a, ha⟩
    step as ⟨i, hi⟩
    step as ⟨b, hb⟩
    step as ⟨u, hu, lu⟩
    have eu : bytes u.val = ((bytes y.val).drop (1568 * k.val)).take 1568 := by
      rw [hu, List.slice, bytes, bytes, List.map_take, List.map_drop, show b.val - a.val = 1568 by omega, ha]
    simp only [Inv]
    rw [List.take_add_one (l := Z), List.getElem?_eq_getElem (lz ▸ hk), at' _ hk, jk, Option.toList_some, mapM_snoc]
    rcases inv.split with ⟨z, e1, e2⟩ | ⟨_, t, e1, e2, firsts, hc⟩ <;> dsimp only at e1 <;> subst e1 <;> rw [e2]
    · simp only [early.Early.set_key, asks, bind_tc_ok, Std.uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, c, rfl, rfl⟩
    refine spec_bind (key_one (s := { s with channel := c }) hU he hc p ctx u (by rw [← bytes_length, eu]; simp; omega) hk (by omega) mj
      ⟨by have := (mem _ mj).1; omega, by show ch.place < 128; omega⟩) fun r hr => ?_
    rw [ok_bind]
    dsimp only at hr
    rw [kem, hctx, eu] at hr
    change match F _ with | .error a => _ | .ok z => _ at hr
    generalize F _ = z at hr ⊢
    rcases z with z | z
    · obtain rfl := hr; exact (spec_ok _).2 ⟨_, rfl, c, rfl, rfl⟩
    obtain ⟨z1, c', rfl, hc'⟩ := hr
    refine (spec_ok _).2 ⟨_, rfl, c', rfl, ?_, ?_⟩
    · rw [List.map_append, firsts, List.take_add_one, List.getElem?_eq_getElem (lm' ▸ hk), jk]; simp [z1]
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
  · rintro it it' ⟨a, b⟩ en inv
    simp only [early.Early.set_keys_loop.body, en, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, inv⟩
  rintro ⟨_, r⟩ ⟨c, rfl, inv⟩
  rw [List.take_of_length_le (by omega : Z.length ≤ v.val.length)] at inv
  rcases inv.split with ⟨z, e1, e2⟩ | ⟨_, t, e1, e2, -, hc⟩ <;> dsimp only at e1 <;> subst e1 <;> rw [e2] <;>
    simp only [Std.uncurry_apply_pair, asks, bind_tc_ok, secret_new, Std.lift, Refine.GraupelReshare.held_eq]
  · exact (spec_ok _).2 rfl
  · exact (spec_ok _).2 ⟨c, _, _, _, rfl, rfl, hc⟩
end Refine.GraupelKeygen
