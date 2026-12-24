import Refine.GlazeSamples.Proof.Load.Parts
/-! # Reading and loading a store -/
noncomputable section
namespace Refine.GlazeSamples.Load
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar glaze_lasting_samples Classical
open GlazeLasting (AreZ Alike IsMember unpackZ Arith.Laws Streams.Laws Ring.Laws unpackZ_length need need_then)
open GlazeLasting.Store (tag sec_new sec_deref sec_deref_mut zero_new zero_deref slice_bytes mapM_succ starts_spec test_then branch_ok branch_err)
open MoulinUnaided.Wire (same_spec)
open Store (signed small side partner record owner size)

theorem signed_range (b) (h : number b < 2 ^ 24) : -2 ^ 23 ≤ signed b ∧ signed b < 2 ^ 23 := by unfold signed; split <;> omega
theorem cut_signed (n b) : ∀ x ∈ (GlazeJoined.cut 3 n b).map signed, -2 ^ 23 ≤ x ∧ x < 2 ^ 23 := by
  simp only [List.forall_mem_map]
  intro c hc
  obtain ⟨i, hi, e⟩ := List.getElem_of_mem hc
  refine signed_range _ ((number_lt _).trans_le ?_)
  rw [← e, cut_at, show (2 : ℕ) ^ 24 = 256 ^ 3 from rfl]; exact Nat.pow_le_pow_right (by norm_num) (List.length_take_le ..)
theorem side_ok {b y} (h : y ∈ side b) : y.Ok := by
  simp only [side, Option.mem_def, Option.map_eq_some_iff] at h
  obtain ⟨j, e, h⟩ := h
  have a := cut_signed 199680 b; have c : ((GlazeJoined.cut 3 199680 b).map signed).length = 199680 := by rw [List.length_map, cut_length]
  generalize (GlazeJoined.cut 3 199680 b).map signed = v at h a c
  subst h
  exact ⟨c, a, (unpackZ_length e).1⟩
theorem small_ok {half n b y} (h : y ∈ small half n b) : y.length = n ∧ ∀ x ∈ y, -(half : ℤ) ≤ x ∧ x < half := by
  simp only [small, Option.mem_def, Option.ite_none_right_eq_some, Option.some.injEq] at h
  obtain ⟨a, rfl⟩ := h
  refine ⟨by rw [List.length_map, List.length_map, cut_length], fun x m => ?_⟩
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 m
  have := a c hc; omega
theorem small_take (half n k) (b : Common.Bytes) (h : 2 * n ≤ k) : small half n (b.take k) = small half n b := by
  have : GlazeJoined.cut 2 n (b.take k) = GlazeJoined.cut 2 n b := List.ext_getElem (by simp [cut_length]) fun i h1 h2 => by
    rw [cut_length] at h1
    rw [cut_at, cut_at, List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
  rw [small, small, this]
theorem partner_some {b y} : y ∈ partner b ↔ y.tags ∈ side (b.take 734208) ∧ y.digits ∈ small 1024 20 (b.drop 734208) ∧ y.keys ∈ side (b.drop 734248) := by
  simp only [partner, Option.mem_def, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq]
  exact ⟨fun ⟨_, a, _, b, _, c, e⟩ => by subst e; exact ⟨a, b, c⟩, fun ⟨a, b, c⟩ => ⟨_, a, _, b, _, c, rfl⟩⟩
theorem partner_isSome (b) : (partner b).isSome ↔ (side (b.take 734208)).isSome ∧ (small 1024 20 (b.drop 734208)).isSome ∧ (side (b.drop 734248)).isSome := by
  simp only [Option.isSome_iff_exists]
  exact ⟨fun ⟨y, h⟩ => let ⟨a, b, c⟩ := partner_some.1 h; ⟨⟨_, a⟩, ⟨_, b⟩, _, c⟩, fun ⟨⟨x, a⟩, ⟨y, b⟩, z, c⟩ => ⟨⟨x, y, z⟩, partner_some.2 ⟨a, b, c⟩⟩⟩
variable [Arith.Laws]
theorem partners_spec (b : Slice U8) (n start each : Usize) (off : U64) (p : alloc.vec.Vec samples.Toward) (v : alloc.vec.Vec samples.On) (hp : p.val = []) (hv : v.val = [])
    (hn : n.val < 32) (h1 : start.val = 2385608) (h2 : each.val = 734208) (lb : 2385608 + 1468456 * n.val ≤ b.val.length) (P : ℕ → Option Partner)
    (hP : P = fun k => partner (((bytes b.val).drop (2385608 + 1468456 * k)).take 1468456)) :
    store.Store.read_loop ⟨0#usize, n⟩ b params.Form.SAMPLES off start each p v ⦃ o t u =>
      (o.val = 0 ↔ off.val = 0 ∧ ((List.range n.val).mapM P).isSome) ∧ ∀ ys ∈ (List.range n.val).mapM P, ys.length = n.val ∧ (∀ y ∈ ys, ∃ k, y ∈ P k) ∧
        List.Forall₂ IsToward t.val ys ∧ List.Forall₂ IsOn u.val ys ⦄ := by
  have := usize_big; have := columns
  unfold store.Store.read_loop
  refine index_loop _ (fun k (x : U64 × Usize × alloc.vec.Vec samples.Toward × alloc.vec.Vec samples.On) => x.2.1.val = 2385608 + 1468456 * k ∧ x.2.2.1.val.length = k ∧
    x.2.2.2.val.length = k ∧ (x.1.val = 0 ↔ off.val = 0 ∧ ((List.range k).mapM P).isSome) ∧ ∀ ys ∈ (List.range k).mapM P, ys.length = k ∧ (∀ y ∈ ys, ∃ k, y ∈ P k) ∧
      List.Forall₂ IsToward x.2.2.1.val ys ∧ List.Forall₂ IsOn x.2.2.2.val ys) _ _ _ _ (by simp)
    ⟨by simpa using h1, by simp [hp], by simp [hv], by simp, by simp [hp, hv]⟩ ?_ ?_
  · intro k it it' ⟨o, a, t, u⟩ hk e ⟨ea, l1, l2, I, J⟩
    dsimp only at ea l1 l2 I J
    simp only [store.Store.read_loop.body, e, bind_tc_ok]
    step as ⟨a1, e1⟩
    step as ⟨s1, f1, g1⟩
    refine spec_bind (get_spec s1 o (by simp only [Slice.length] at g1; omega)) ?_
    rintro ⟨⟨x1, y1⟩, o1⟩ ⟨i1, j1⟩
    step as ⟨t', ht⟩
    step as ⟨a2, e2⟩
    step as ⟨a3, e3⟩
    step as ⟨a4, e4⟩
    step as ⟨a5, e5⟩
    step as ⟨a6, e6⟩
    step as ⟨s2, f2, g2⟩
    step as ⟨d, hd⟩
    refine spec_bind (get_small_spec s2 d o1 1024 20 (by omega) (by omega) (by rw [hd]; rfl) (by simp only [Slice.length] at g2; omega)) ?_
    rintro ⟨x2, o2⟩ ⟨-, i2, j2⟩
    step as ⟨a7, e7⟩
    step as ⟨s3, f3, g3⟩
    refine spec_bind (get_spec s3 o2 (by simp only [Slice.length] at g3; omega)) ?_
    rintro ⟨⟨x3, y3⟩, o3⟩ ⟨i3, j3⟩
    step as ⟨u', hu⟩
    step as ⟨a8, e8⟩
    set c := ((bytes b.val).drop (2385608 + 1468456 * k.val)).take 1468456 with hc
    have q1 : bytes s1.val = c.take 734208 := by
      rw [slice_bytes f1, hc, List.take_take, ea, show a1.val - (2385608 + 1468456 * k.val) = 734208 by omega]; rfl
    have q2 : small 1024 20 (bytes s2.val) = small 1024 20 (c.drop 734208) := by
      rw [slice_bytes f2, hc, List.drop_take, List.drop_drop, small_take _ _ _ _ (by omega), small_take _ _ _ _ (by omega), show a6.val = 2385608 + 1468456 * k.val + 734208 by omega]
    have q3 : bytes s3.val = c.drop 734248 := by
      rw [slice_bytes f3, hc, List.drop_take, List.drop_drop, show a7.val - a4.val = 1468456 - 734248 by omega, show a4.val = 2385608 + 1468456 * k.val + 734248 by omega]
    have eP : P k.val = partner c := by rw [hP]
    dsimp only at i1 j1 i2 j2 i3 j3
    rw [q1] at i1 j1; rw [q2] at i2 j2; rw [q3] at i3 j3
    refine ⟨_, rfl, by dsimp only; omega, by simp [ht, l1], by simp [hu, l2], ?_, fun ys hy => ?_⟩
    · dsimp only
      rw [i3, i2, i1, I, mapM_succ, and_assoc, and_assoc, ← partner_isSome, ← eP]
      cases (List.range k.val).mapM P <;> simp
    · simp only [mapM_succ, Option.mem_def, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hy
      obtain ⟨xs, h, y, h', rfl⟩ := hy
      obtain ⟨b1, b2, b3, b4⟩ := J xs h
      obtain ⟨c1, c2, c3⟩ := partner_some.1 (eP ▸ h' : y ∈ partner c)
      dsimp only
      rw [ht, hu]
      refine ⟨by simp [b1], fun z m => ?_, List.rel_append b3 (.cons (j1 _ c1) .nil), List.rel_append b4 (.cons ⟨j2 _ c2, j3 _ c3⟩ .nil)⟩
      rcases List.mem_append.1 m with m | m
      exacts [b2 z m, ⟨_, List.mem_singleton.1 m ▸ h'⟩]
  · intro it it' ⟨o, a, t, u⟩ e ⟨_, _, _, I, J⟩
    simp only [store.Store.read_loop.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, I, J⟩
variable [Ext] [Streams.Laws]
theorem read_spec {m μ} (b : Slice U8) (hm : IsMember m μ) : store.Store.read m b ⦃ r => Alike IsStore r (Store.read μ (bytes b.val)) ⦄ := by
  have := usize_big
  have tg : store.TAG.val = 32 := by simp [store.TAG]
  have ob : store.OWN_BITS.val = 9 := by simp [store.OWN_BITS]
  obtain ⟨s1, s2, s3, s4, s5⟩ := hm.2
  have lo : (owner μ.key μ.party μ.T μ.pairs.length).length = 72 := by rw [hm.1]; simp [owner]
  unfold store.Store.read Store.read
  simp only [need_then, bytes_length]
  step as ⟨h, hh⟩
  refine test_then _ _ (200 < b.val.length) (by simp [hh]) _ _ (fun y1 => ?_) fun n => by rw [if_neg n]; simp [GlazeLasting.Store.residual, Alike]
  rw [if_pos y1]
  step as ⟨h2, hh2⟩
  step as ⟨head, _, _⟩
  step
  step as ⟨f, hf, _⟩
  step as ⟨o, ho⟩
  by_cases c : f.val = [2#u8, 32#u8, 39#u8, 6#u8, 5#u8]
  swap
  · rw [ho, if_neg c, if_neg fun e => c ?_]
    · simp [core.option.Option.ok_or, branch_err, GlazeLasting.Store.residual, Alike]
    · have := congrArg (List.take 5) e
      rw [List.take_take, ← bytes_take] at this
      rw [hf, List.slice, ← bytes_inj]; exact this
  rw [ho, if_pos c]
  simp only [core.option.Option.ok_or, branch_ok, bind_tc_ok, lift, sec_new, zero_new]
  step with GlazeLasting.Streams.party_spec hm as ⟨party, hp⟩
  step with GlazeLasting.Streams.threshold_spec hm as ⟨T, hT⟩
  step with GlazeLasting.Streams.parties_spec hm as ⟨n, hn⟩
  step with GlazeLasting.Streams.key_spec hm as ⟨key, hk⟩
  step with owner_spec as ⟨v, hv⟩
  rw [hk, hp, hT, hn] at hv
  have lv : v.val.length = 72 := by rw [← bytes_length, hv, lo]
  step with starts_spec as ⟨st, hst⟩
  refine test_then _ _ ((bytes b.val).take 72 = owner μ.key μ.party μ.T μ.pairs.length) (by rw [hst, deref_val, lv, ← hv, ← bytes_take, bytes_inj]; simp; omega) _ _
    (fun y2 => ?_) fun n => by rw [if_neg n]; simp [GlazeLasting.Store.residual, Alike]
  rw [if_pos y2]
  step with size_spec n (by omega) (by omega) as ⟨z, hz⟩
  rw [hn] at hz
  refine test_then _ _ (b.val.length = size μ.pairs.length) (by rw [← hz, decide_eq_true_eq]; exact ⟨fun e => by rw [← e]; simp, fun e => UScalar.eq_of_val_eq (by simpa using e)⟩) _ _
    (fun y3 => ?_) fun n => by rw [if_neg n]; simp [GlazeLasting.Store.residual, Alike]
  rw [if_pos y3]
  have sz : size μ.pairs.length = 2385640 + 1468456 * (μ.pairs.length - 1) := by rw [size]; omega
  step as ⟨e, he⟩
  have he : e.val = size μ.pairs.length - 32 := by rw [he, tg, ← y3]; simp
  step with GlazeLasting.Streams.pair_spec party hm (by omega) as ⟨own, ho⟩
  step as ⟨body, hb, _⟩
  refine spec_bind (tag_spec _ _ _ "glaze-samples/store" (by simp only [Array.val_to_slice, Array.make_val]; decide) (by simp)) fun t ht => ?_
  step as ⟨tail, htl, _⟩
  step with same_spec as ⟨q, hq⟩
  refine test_then _ _ (tag μ.pairs[μ.party]! "glaze-samples/store" ((bytes b.val).take (size μ.pairs.length - 32)) = (bytes b.val).drop (size μ.pairs.length - 32))
    (by rw [hq, ← bytes_inj, Array.val_to_slice, ht, ho, hp, htl, bytes_drop, slice_bytes hb, Nat.sub_zero, he]; rfl) _ _ (fun y4 => ?_) fun n => by rw [if_neg n]; simp [GlazeLasting.Store.residual, Alike]
  rw [if_pos y4]
  step as ⟨d, hd⟩
  step as ⟨w, hw⟩
  step as ⟨h3, hh3⟩
  step as ⟨start, hs⟩
  simp only [Array.to_slice_mut]
  step as ⟨h4, hh4⟩
  step as ⟨i1, e1⟩
  step as ⟨h5, hh5⟩
  step as ⟨i2, e2⟩
  step as ⟨nm, hnm, lnm⟩
  step as ⟨nm', hnm'⟩
  step as ⟨h6, hh6⟩
  step as ⟨i3, e3⟩
  step as ⟨h7, hh7⟩
  step as ⟨sd, hsd, lsd⟩
  step as ⟨sd', hsd'⟩
  step as ⟨h8, hh8⟩
  step as ⟨sh, hsh, lsh⟩
  step as ⟨d', hd'⟩
  step with GlazeLasting.Arith.unpack_masked_spec sh d' (by omega) as ⟨share, off, _, u1, u2⟩
  rw [slice_bytes hsh, hd', hh8, show start.val - 200 = 2365440 by omega] at u1 u2
  step as ⟨l1, hl1⟩
  step as ⟨l2, hl2⟩
  step as ⟨a0, ha0⟩
  step as ⟨each, heach⟩
  step as ⟨os, hos, los⟩
  refine spec_bind (get_small_spec os _ off 256 9984 (by omega) (by omega) (by rw [ob]; rfl) (by simp only [Slice.length] at los; omega)) ?_
  rintro ⟨x, off1⟩ ⟨-, v1, v2⟩
  have eo : small 256 9984 (bytes os.val) = small 256 9984 ((bytes b.val).drop 2365640) := by
    rw [slice_bytes hos, small_take _ _ _ _ (by omega), show start.val = 2365640 by omega]
  rw [eo] at v1 v2
  have fit : ∀ y ∈ small 256 9984 ((bytes b.val).drop 2365640), y.length = 9984 ∧ ∀ x ∈ y, -((256 : ℕ) : ℤ) ≤ x ∧ x < (256 : ℕ) := fun _ => small_ok
  generalize small 256 9984 ((bytes b.val).drop 2365640) = S at v1 v2 fit ⊢
  clear eo
  step as ⟨n1, _⟩
  step as ⟨n2, _⟩
  step as ⟨n4, hn4⟩
  have en : bytes ((Array.repeat 64#usize 0#u8).from_slice nm').val = ((bytes b.val).drop 72).take 64 := by
    rw [Array.from_slice_val _ _ (by rw [hnm']; show nm.length = 64; omega), hnm', slice_bytes hnm, show i2.val - i1.val = 64 by omega, show i1.val = 72 by omega]
  have es : bytes ((Array.repeat 64#usize 0#u8).from_slice sd').val = ((bytes b.val).drop 136).take 64 := by
    rw [Array.from_slice_val _ _ (by rw [hsd']; show sd.length = 64; omega), hsd', slice_bytes hsd, show h7.val - i3.val = 64 by omega, show i3.val = 136 by omega]
  refine spec_bind (partners_spec b n4 a0 each off1 _ _ rfl rfl (by omega) (by omega) heach (by omega) _ rfl) ?_
  rintro ⟨o, t, u⟩ ⟨I, J⟩
  simp only [show n4.val = μ.pairs.length - 1 by omega] at I J
  step as ⟨o', ho''⟩
  have z0 : decide (o' = 0#u64) = true ↔ o.val = 0 := by rw [ho'', decide_eq_true_eq]; exact ⟨fun e => by rw [e]; rfl, fun e => UScalar.eq_of_val_eq e⟩
  rw [v1, u1] at I
  refine test_then _ _ _ (z0.trans I) _ _ (fun ⟨⟨a1, a2⟩, a3⟩ => ?_) fun n => ?_
  · obtain ⟨v, ev⟩ := Option.isSome_iff_exists.1 a1
    obtain ⟨y, ey⟩ := Option.isSome_iff_exists.1 a2
    obtain ⟨ys, ez⟩ := Option.isSome_iff_exists.1 a3
    obtain ⟨b1, b2, b3, b4⟩ := J ys ez
    simp only [ev, ey, ez]
    step with GlazeLasting.Streams.key_spec hm as ⟨key', hk'⟩
    step with GlazeLasting.Streams.pair_spec party hm (by omega) as ⟨own', ho'⟩
    refine ⟨⟨⟨s1, s2, s3, s4, s5⟩, (unpackZ_length ev).1, fit _ ey, b1, fun p m => ?_⟩, rfl, ⟨hk', en, es, by rw [ho', hp]⟩, ⟨hp, hT⟩, u2 _ ev, v2 _ ey, b3, b4⟩
    obtain ⟨_, h⟩ := b2 p m
    obtain ⟨c1, c2, c3⟩ := partner_some.1 h
    exact ⟨side_ok c1, small_ok c2, side_ok c3⟩
  · simp only [GlazeLasting.Store.residual, spec_ok]
    revert n
    generalize unpackZ 143360 _ = A
    generalize List.mapM (m := Option) _ (List.range _) = B
    cases A <;> cases S <;> cases B <;> simp <;> rfl
theorem load_spec {O} [Ring.Laws O] {m μ fresh} (b marks : Slice U8) (hm : IsMember m μ) (hf : glaze_lasting.ext.Load.fresh = .ok fresh) :
    store.Loaded.impl.load m b marks ⦃ r => Alike IsLoaded r (Loaded.of O μ fresh.id (bytes b.val) (bytes marks.val)) ⦄ := by
  have tg : store.TAG.val = 32 := by simp [store.TAG]
  unfold store.Loaded.impl.load Loaded.of store.MARKS_BYTES
  step with read_spec b hm as ⟨r, hr⟩
  cases r <;> cases e : Store.read μ (bytes b.val) <;> simp only [e, Alike] at hr
  swap
  · subst hr; simp only [branch_err, bind_tc_ok, GlazeLasting.Store.residual, spec_ok]; rfl
  next s σ =>
  show _ ⦃ r => Alike IsLoaded r (need _ _ >>= _) ⦄
  simp only [branch_ok, bind_tc_ok, need_then, lift, zero_deref, sec_deref, sec_new, sec_deref_mut, hf]
  step as ⟨k, hk⟩
  refine test_then _ _ (marks.val.length = 36) (by rw [decide_eq_true_eq]; exact ⟨fun e => by have := congrArg UScalar.val e; simp at this; omega, fun e => UScalar.eq_of_val_eq (by simp; omega)⟩) _ _
    (fun y => ?_) fun n => by rw [if_neg fun e => n (by rw [← bytes_length, ← e, record_length])]; simp [GlazeLasting.Store.residual, Alike]
  step as ⟨a0, h0⟩
  step as ⟨a1, h1⟩
  step as ⟨a2, h2⟩
  step as ⟨a3, h3⟩
  have list : (core.num.U32.from_le_bytes (Array.make 4#usize [a0, a1, a2, a3])).val = number ((bytes marks.val).take 4) := by
    rw [u32_from_le, ← bytes_take, Array.make_val, h0, h1, h2, h3]; congr 2
    exact List.ext_getElem (by simp; omega) fun i l _ => by
      have : i < 4 := by simpa using l
      interval_cases i <;> simp
  step with record_spec hr as ⟨v, hv⟩
  step with same_spec as ⟨q, hq⟩
  refine test_then _ _ (σ.record (number ((bytes marks.val).take 4)) = bytes marks.val) (by rw [hq, ← bytes_inj, deref_val, hv, list]) _ _
    (fun y' => ?_) fun n => by rw [if_neg n]; simp [GlazeLasting.Store.residual, Alike]
  rw [if_pos y']
  have ls := hr.fine.share; have lx := hr.share.length
  step as ⟨c, hc⟩
  · intro x _; rfl
  simp only [alloc.vec.Vec.deref_mut]
  have ec : c.slice.val = s.share.val := by rw [← hc]; exact deref_val _
  refine spec_bind (GlazeLasting.Ring.forward_spec _ (v := σ.share) (by rw [ec]; exact hr.share) (by rw [ls]; decide) (by omega)) fun hat ⟨f1, f2⟩ => ?_
  step with GlazeLasting.Streams.digest_spec hm as ⟨z, hz⟩
  exact ⟨hr, ⟨by simpa using f1, by rw [← f1.length, ← ls]; exact f2⟩, ⟨list, rfl⟩, hz, rfl⟩
end Refine.GlazeSamples.Load
