import Refine.SeedEngine.Proof.Setup.Sent
/-! # The set-up: the first message and the last test -/
noncomputable section
namespace Refine.SeedEngine.Proof.Setup
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical
open Common (Bytes)
open Refine.Mldsa (Gives Took read)

theorem vec_ne (a b : alloc.vec.Vec U8) :
    alloc.vec.partial_eq.PartialEqVec.ne core.cmp.PartialEqU8 a b = .ok (decide (a.val ≠ b.val)) := by
  have key : ∀ u v : List U8, u.length = v.length → (u.zip v).anyM (m := Result)
      (fun x => match x with | (x0, x1) => core.cmp.PartialEqU8.ne x0 x1) = .ok (decide (u ≠ v)) := by
    intro u
    induction u with
    | nil => intro v h; cases v <;> simp_all [pure]
    | cons x u ih =>
      intro v h
      cases v with
      | nil => simp at h
      | cons y v =>
        have := ih v (by simpa using h)
        by_cases e : x = y
        · simpa [e] using this
        · have e' : x.val ≠ y.val := fun h => e (UScalar.eq_of_val_eq h)
          simp [e, e', pure]
  unfold alloc.vec.partial_eq.PartialEqVec.ne
  split
  · exact key _ _ ‹_›
  · have : a.val ≠ b.val := fun h => ‹¬ _› (congrArg List.length h)
    simp [this]
theorem owned_at (m : List (alloc.vec.Vec U8)) {j : ℕ} (h : j < m.length) : (owned m)[j]! = bytes (m[j]).val := by
  rw [getElem!_pos _ _ (by simpa [owned] using h)]; simp [owned]

theorem differs_spec (kems : Slice (alloc.vec.Vec U8)) (good : Bool) (j : Usize) (hj : j.val < kems.val.length) :
    setup.Setup.started_loop0_loop0 ⟨0#usize, j⟩ kems good j
      ⦃ r => r = true ↔ good = true ∧ ∀ l < j.val, (owned kems.val)[l]! ≠ (owned kems.val)[j.val]! ⦄ := by
  unfold setup.Setup.started_loop0_loop0
  refine spec_mono (all_loop _ (fun l => (owned kems.val)[l]! ≠ (owned kems.val)[j.val]!) _ _ _ (by simp) ?_ ?_) fun r h => by simpa using h
  · intro l it it' x _ hl e
    simp only [setup.Setup.started_loop0_loop0.body, e, bind_tc_ok]
    step as ⟨v, hv⟩
    step as ⟨w, hw⟩
    rw [vec_ne, bind_tc_ok, spec_ok]
    refine ⟨_, rfl, ?_⟩
    rw [owned_at _ hj, owned_at _ (hl.trans hj), ← hv, ← hw, Bool.and_eq_true, decide_eq_true_eq, Ne, Ne, bytes_inj,
      eq_comm (a := v.val)]
  · intro it it' x e
    simp [setup.Setup.started_loop0_loop0.body, e]

theorem gather_spec (W : Words64) (n : Usize) (kems : Slice (alloc.vec.Vec U8)) (all : alloc.vec.Vec U8) (hn : n.val ≤ 31)
    (hl : kems.val.length = n.val) (hk : ∀ k ∈ kems.val, k.val.length < 2 ^ 32) (ha : all.val = []) :
    setup.Setup.started_loop0 ⟨0#usize, n⟩ kems all true ⦃ r good => bytes r.val = (owned kems.val).flatten ∧
      (good = true ↔ (owned kems.val).Nodup) ⦄ := by
  have big := big W
  have lm : (owned kems.val).length = n.val := by simpa [owned] using hl
  unfold setup.Setup.started_loop0
  refine index_loop _ (fun k (x : alloc.vec.Vec U8 × Bool) => x.1.val.length ≤ k * 2 ^ 32 ∧
    bytes x.1.val = ((owned kems.val).take k).flatten ∧ (x.2 = true ↔ ∀ j < k,
      ∀ l < j, (owned kems.val)[l]! ≠ (owned kems.val)[j]!)) _ _ _ _ (by simp) (by simp [ha]) ?_ ?_
  · rintro j it it' ⟨x, good⟩ hj e ⟨I0, I1, I2⟩
    dsimp only at I0 I1 I2
    have lj : j.val < kems.val.length := hl ▸ hj
    simp only [setup.Setup.started_loop0.body, e, bind_tc_ok]
    step with differs_spec kems _ j lj as ⟨g, hg⟩
    step as ⟨w, hw⟩
    have lw := hk w (hw ▸ List.getElem_mem _)
    have : j.val * 2 ^ 32 ≤ 31 * 2 ^ 32 := Nat.mul_le_mul_right _ (by omega)
    step with extend_spec x (alloc.vec.Vec.deref w) (by simp only [deref_val]; omega) as ⟨y, hy⟩
    refine ⟨_, rfl, ?_, ?_, ?_⟩
    · simp only [hy, List.length_append, deref_val]; omega
    · rw [hy, bytes_append, I1, List.take_add_one, List.flatten_append, List.getElem?_eq_getElem (lm ▸ hj)]
      simp [hw, owned]
    · simp only [hg, I2, Nat.forall_lt_succ_right]
  · rintro it it' ⟨x, good⟩ e ⟨-, I1, I2⟩
    simp only [setup.Setup.started_loop0.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, by rw [I1, List.take_of_length_le lm.le], I2.trans ?_⟩
    generalize owned kems.val = M at *
    rw [List.Nodup, List.pairwise_iff_getElem, ← lm]
    exact ⟨fun h l j hl hj c => by simpa [hj, hl] using h j hj l c,
      fun h j hj l c => by simpa [hj, c.trans hj] using h l j (c.trans hj) hj c⟩

theorem holders_spec (W : Words64) (kems : Slice (alloc.vec.Vec U8)) (hn : kems.val.length < 2 ^ 31)
    (hk : ∀ k ∈ kems.val, k.val.length < 2 ^ 32) : setup.holders kems ⦃ r => r.map (bytes ·.val) =
      if ∀ k ∈ owned kems.val, k.length = 1568 then some (holdersOf (owned kems.val)) else none ⦄ := by
  have big := usize_max W
  have lm : (owned kems.val).length = kems.val.length := by simp [owned]
  unfold setup.holders
  dsimp only
  refine spec_bind (show _ ⦃ (r : alloc.vec.Vec U8 × Bool) => bytes r.1.val = (owned kems.val).flatten ∧
    (r.2 = true ↔ ∀ k ∈ owned kems.val, k.length = 1568) ⦄ from ?_) ?_
  · unfold setup.holders_loop
    refine index_loop _ (fun k (x : alloc.vec.Vec U8 × Bool) => x.1.val.length ≤ k * 2 ^ 32 ∧
      bytes x.1.val = ((owned kems.val).take k).flatten ∧ (x.2 = true ↔ ∀ y ∈ (owned kems.val).take k, y.length = 1568))
      _ _ _ _ (by simp) (by simp) ?_ ?_
    · rintro j it it' ⟨x, g⟩ hj e ⟨I0, I1, I2⟩
      dsimp only at I0 I1 I2
      have lj : j.val < kems.val.length := by simpa using hj
      simp only [setup.holders_loop.body, e, bind_tc_ok]
      step as ⟨v, hv⟩
      step as ⟨w, hw⟩
      have lw := hk w (hw ▸ List.getElem_mem _)
      step with extend_spec x (alloc.vec.Vec.deref w) (by simp only [deref_val]; omega) as ⟨y, hy⟩
      refine ⟨_, rfl, ?_, ?_, ?_⟩
      · simp only [hy, List.length_append, deref_val]; omega
      · rw [hy, bytes_append, I1, List.take_add_one, List.flatten_append, List.getElem?_eq_getElem (lm ▸ lj)]
        simp [hw, owned]
      · rw [List.take_add_one, List.getElem?_eq_getElem (lm ▸ lj), List.forall_mem_append, ← I2]
        simp [hv, owned, nums, ext.KEY_BYTES]
    · rintro it it' ⟨x, g⟩ e ⟨-, I1, I2⟩
      simp only [setup.holders_loop.body, e, bind_tc_ok]
      rw [List.take_of_length_le (by simp [lm])] at I1 I2
      exact (spec_ok _).2 ⟨_, rfl, I1, I2⟩
  rintro ⟨all, good⟩ ⟨ha, hg⟩
  dsimp only at ha hg
  simp only [uncurry_apply_pair]
  split
  · step as ⟨p, hp⟩
    step with digest_spec "seed-engine/holders" p ⟨by decide, by decide⟩ as ⟨r, h⟩
    rw [if_pos (hg.1 ‹_›), Option.map_some, h, holdersOf, ← ha, hp]
    simp [joined, parts]
  · rw [spec_ok, if_neg (mt hg.2 ‹_›)]; rfl
theorem named_kems (W : Words64) (kems : Slice (alloc.vec.Vec U8)) (hn : kems.val.length ≤ 31)
    (hk : ∀ k ∈ kems.val, k.val.length < 2 ^ 32) (d : Array U8 64#usize) : setup.named kems d ⦃ r => (r = true ↔
      (∀ k ∈ owned kems.val, k.length = 1568) ∧ bytes d.val = holdersOf (owned kems.val)) ⦄ := by
  unfold setup.named
  step with holders_spec W kems (by omega) hk as ⟨o, ho⟩
  split at ho
  · obtain ⟨a, rfl, e⟩ := Option.map_eq_some_iff.1 ho
    simp only [array_eq, spec_ok, decide_eq_true_eq]
    exact ⟨fun c => ⟨‹_›, c ▸ e⟩, fun c => Std.Array.ext _ _ (bytes_injective (e.trans c.2.symm))⟩
  · obtain rfl := Option.map_eq_none_iff.1 ho
    exact (spec_ok _).2 ⟨by simp, fun c => absurd c.1 ‹_›⟩
theorem salt_spec' (s : Array U8 64#usize) : setup.salt s ⦃ r => bytes r.val = saltOf (bytes s.val) ⦄ := by
  unfold setup.salt
  step as ⟨s0, e0⟩
  step as ⟨s1, e1⟩
  step with digest_spec _ s1 label_salt as ⟨a, ea⟩
  step as ⟨salt, es⟩
  rw [es, ea, saltOf, e1, e0]; simp [joined, parts]

theorem blanks (a : Array U8 32#usize) (ha : a = Array.repeat 32#usize 0#u8) (n : Usize) :
    alloc.vec.from_elem (core.clone.CloneArray 32#usize core.clone.CloneU8) a n
      ⦃ r => r.val.length = n.val ∧ keyList r = List.replicate n.val (zeros 32) ⦄ :=
  spec_mono (alloc.vec.from_elem_spec _ _ n (array_clone a)) fun r h => by
    rw [keyList, h.1, ha]
    exact ⟨by simp, by rw [List.map_replicate]; rfl⟩

theorem started_spec (W : Words64) [Ext] {κ : Kem} (K : κ.Serves) (d s : Array U8 64#usize) (t : Ground) (kin : ∀ F ∈ t.on, Kin.Ok F)
    (j : Usize) (kems : Slice (alloc.vec.Vec U8)) (hk : ∀ k ∈ kems.val, k.val.length < 2 ^ 32) :
    setup.Setup.started (t.toTerms, t.on) j kems d s ⦃ r => Matches Sent r (start κ t j.val (owned kems.val) (bytes d.val) (bytes s.val)) ⦄ := by
  have big := big W
  have lm : (owned kems.val).length = kems.val.length := by simp [owned]
  have refuse (h : ¬ (t.Serves ∧ j.val < t.n.val ∧ kems.val.length = t.n.val ∧ (owned kems.val)[j.val]! = κ.key (bytes d.val) ∧
      (∀ k ∈ owned kems.val, k.length = 1568) ∧ (owned kems.val).Nodup ∧ bytes t.holders.val = holdersOf (owned kems.val))) :
      (ok (.Err .Order) : Result (core.result.Result (setup.Setup × alloc.vec.Vec U8) Abort))
        ⦃ r => Matches Sent r (start κ t j.val (owned kems.val) (bytes d.val) (bytes s.val)) ⦄ := by
    rw [start, lm, if_neg h, spec_ok]; rfl
  unfold setup.Setup.started
  dsimp only
  step with keys_serves_spec W t.toTerms t.on as ⟨b, hb⟩
  split
  swap
  · rename_i c; exact refuse fun h => c (hb.2 h.1)
  rename_i c
  have V : t.Good := ⟨kin, hb.1 c⟩
  split
  · rename_i c; exact refuse fun h => by simp at c; omega
  rename_i c0
  have hj : j.val < t.n.val := by simpa [nums] using c0
  split
  · rename_i c; exact refuse fun h => by simp [nums] at c; exact c h.2.2.1
  rename_i c1
  have hm : kems.val.length = t.n.val := by simpa [nums] using c1
  have lj : j.val < kems.val.length := hm ▸ hj
  have hn : t.n.val ≤ 31 := V.valid.2.2.1
  step as ⟨v, hv⟩
  step with (show setup.kem_key d ⦃ r => bytes r.val = κ.key (bytes d.val) ⦄ from K.key d) as ⟨w, hw⟩
  rw [vec_ne, bind_tc_ok]
  split
  · rename_i c
    refine refuse fun h => ?_
    have := h.2.2.2.1
    rw [owned_at _ lj, ← hv, ← hw] at this
    exact of_decide_eq_true c (bytes_injective this)
  rename_i c2
  have own : (owned kems.val)[j.val]! = κ.key (bytes d.val) := by
    rw [owned_at _ lj, ← hv, ← hw]
    simpa using c2
  have kb : ext.KEY_BYTES.val = 1568 := by simp [ext.KEY_BYTES]
  step as ⟨i1, h1⟩
  step with gather_spec W t.n kems _ hn hm hk (with_capacity_val i1) as ⟨all, good, ha, hg⟩
  step as ⟨i3, h3⟩
  split
  swap
  · rename_i c
    refine refuse fun h => c ?_
    have := congrArg List.length ha
    rw [bytes_length, ← List.flatMap_id, flatMap_const_length id 1568 _ h.2.2.2.2.1, lm, hm] at this
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hg.2 h.2.2.2.2.2.1, UScalar.eq_of_val_eq (by rw [vec_len_val, this, h3, kb, Nat.mul_comm])⟩
  rename_i c3
  have G := hg.1 (Bool.and_eq_true_iff.1 c3).1
  step with named_kems W kems (by omega) hk as ⟨g, eg⟩
  split
  swap
  · rename_i c; exact refuse fun h => c (eg.2 ⟨h.2.2.2.2.1, h.2.2.2.2.2.2⟩)
  rename_i c4
  obtain ⟨sized, named⟩ := eg.1 c4
  step with salt_spec' s as ⟨salt, esalt⟩
  refine spec_bind (lists_spec W t.toTerms t.on kin V.2 j (by omega)) ?_
  rintro ⟨sets, crews, tag⟩ ⟨hsets, hc, htag⟩
  step with blanks _ rfl as ⟨pairs, p1, p2⟩
  step with blanks _ rfl as ⟨seeds, s1', s2⟩
  step with blanks _ rfl as ⟨covers, c1', c2'⟩
  step as ⟨z, hz⟩
  step as ⟨z1, hz1⟩
  step with blanks _ rfl as ⟨held, l1, l2⟩
  step as ⟨z2, hz2⟩
  step as ⟨s2', e2'⟩
  step as ⟨out, ho⟩
  rw [start, lm, if_pos ⟨V.2, hj, hm, own, sized, G, named⟩]
  refine ⟨⟨⟨⟨kin, V.2, hj, p1, ?_, hsets, by simpa using s1', hc, by simpa using c1', htag, Store.run_named rfl rfl, rfl⟩, rfl, rfl, rfl, by simp [p2], ?_, rfl,
    marked_of_plain rfl, fun _ _ => rfl⟩, rfl, ha,
    fun _ => lm.trans hm, fun _ => sized, by rw [hz], by rw [hz1], esalt, by simp [hz2, l2], rfl, .inl ⟨rfl, rfl, rfl⟩⟩, by rw [ho, e2', ← esalt]; simp⟩
  · show (keyList pairs)[j.val]! = _
    rw [p2, getElem!_pos _ _ (by simpa using hj)]; simp [zeros]
  · show keyList seeds ++ keyList covers = (heldBy t j.val).map fun _ => zeros 32
    dsimp only at hsets hc
    rw [s2, c2', heldBy_eq hj, List.map_const', List.replicate_append_replicate, ← hsets, ← hc]
    simp

/-- The test on fresh bytes, and then a first step. -/
theorem fresh_spec (s : Array U8 64#usize) {x y} (h : x ⦃ r => Matches Sent r y ⦄) :
    (do let b ← keys.blank s.to_slice; if b then ok (.Err .Order) else x) ⦃ r => Matches Sent r (onFresh (bytes s.val) y) ⦄ := by
  rw [blank_eq, bind_tc_ok, onFresh, zeros]
  by_cases c : bytes s.val = List.replicate 64 0
  · rw [if_pos c, if_pos (decide_eq_true c), spec_ok]; rfl
  · rwa [if_neg c, if_neg (by simpa using c)]
theorem new_spec (W : Words64) [Ext] {κ : Kem} (K : κ.Serves) (d s : Array U8 64#usize) (t : keys.Terms)
    (j : Usize) (kems : Slice (alloc.vec.Vec U8)) (hk : ∀ k ∈ kems.val, k.val.length < 2 ^ 32) : setup.Setup.new t j kems d s ⦃ r =>
      Matches Sent r (onFresh (bytes s.val) (start κ t j.val (owned kems.val) (bytes d.val) (bytes s.val))) ⦄ := by
  simp only [setup.Setup.new, lift, bind_tc_ok]
  exact fresh_spec s (started_spec W K d s ⟨t, none⟩ (by simp) j kems hk)

theorem starts_holds : Starts := by
  intro W X κ K d s
  refine ⟨K.key d, fun t j kems hk => ⟨fun hn => holders_spec W kems (by omega) hk, new_spec W K d s t j kems hk, fun F K' => ?_⟩⟩
  unfold setup.Setup.on
  simp only [family.Family.impl.signers, bind_tc_ok, uncurry_apply_pair]
  by_cases c : F.signers.val = 0
  swap
  · rw [if_neg c]
    rw [if_pos (show (F.signers != 0#u32) = true by simpa [nums] using c), spec_ok]; rfl
  · rw [if_pos c]
    rw [if_neg (show ¬ (F.signers != 0#u32) = true by simpa [nums] using c)]
    simp only [lift, bind_tc_ok]
    exact fresh_spec s (started_spec W K d s ⟨t, some F⟩ (by simpa using K') j kems hk)

theorem startsBeside_holds : StartsBeside := by
  intro W on first F s H K
  refine ⟨?_, fun x e => ?_⟩
  swap
  · unfold beside at e
    split at e
    swap
    · cases e
    rename_i c
    obtain ⟨c1, ⟨-, -, c2⟩, c3, c4⟩ := c
    rw [if_neg c1] at c2
    have := K.many c1
    obtain ⟨-, a, b, -⟩ := H.tag
    cases on with
    | none =>
      rw [c4, a] at this
      dsimp only [Option.elim] at this
      omega
    | some G => exact ⟨G, rfl, b.symm.trans c3⟩
  have refuse (h : ¬ (F.signers.val ≠ 0 ∧ Kin.Serves first.terms (some F) ∧ first.tag.signers.val = 0 ∧ F.f = first.tag.cheaters ∧
      bytes s.val ≠ zeros 64)) : (ok (.Err .Order) : Result (core.result.Result (setup.Setup × alloc.vec.Vec U8) Abort))
        ⦃ r => Matches Sent r (onFresh (bytes s.val) (beside first F (bytes s.val))) ⦄ := by
    rw [onFresh, spec_ok]
    split
    · rfl
    · rw [beside, if_neg fun c => h ⟨c.1, c.2.1, c.2.2.1, c.2.2.2, ‹_›⟩]; rfl
  unfold setup.Setup.beside
  have fresh : (if F.f = first.tag.cheaters then (do let b ← keys.blank s.to_slice; ok (¬ b)) else ok false : Result Bool) =
      ok (decide (F.f = first.tag.cheaters ∧ bytes s.val ≠ zeros 64)) := by
    rw [blank_eq, zeros]
    split <;> simp [*]
  have bound (x : Bool) : (if x = true then (do let b ← sealed.Keys.sealed first; ok (¬ b)) else ok false : Result Bool) = ok x := by
    cases x <;> simp [sealed.Keys.sealed, H.plain]
  simp only [family.Family.cheaters, keys.Keys.cheaters, family.Family.impl.signers, lift, bind_tc_ok, fresh, bound]
  simp only [decide_eq_true_eq]
  split
  · rename_i c; exact refuse fun h => h.1 (by simp [c])
  rename_i c1
  have c1 : F.signers.val ≠ 0 := by simpa [nums] using c1
  step with family_fits_spec W F first.terms as ⟨b, hb⟩
  split
  swap
  · rename_i c; exact refuse fun h => c (hb.2 h.2.1)
  have S := hb.1 ‹_›
  split
  · rename_i c; exact refuse fun h => by simp [nums] at c; exact c h.2.2.1
  rename_i c2
  have c2 : first.tag.signers.val = 0 := by simpa [nums] using c2
  split
  swap
  · rename_i c; exact refuse fun h => c h.2.2.2
  rename_i c3
  have hj := H.me
  have hn := H.valid.2.2.1
  step with salt_spec' s as ⟨salt, esalt⟩
  refine spec_bind (lists_spec W first.terms (some F) (by simpa using K) S first.me (by omega)) ?_
  rintro ⟨sets, crews, tag⟩ ⟨hsets, hc, htag⟩
  dsimp only at hsets hc
  have none : crews.val = [] := by simpa [Kin.crewsOn, c1, nats] using hc
  have cl : alloc.vec.CloneVec.clone (core.clone.CloneArray 32#usize core.clone.CloneU8) first.pairs = ok first.pairs := by
    obtain ⟨s', e, rfl⟩ := spec_imp_exists (Slice.clone_spec (clone := (core.clone.CloneArray 32#usize core.clone.CloneU8).clone)
      (s := first.pairs.slice) fun a _ => array_clone a)
    simp [alloc.vec.CloneVec.clone, e]
  simp only [uncurry_apply_pair, cl, bind_tc_ok]
  step with blanks _ rfl as ⟨seeds, s1', s2⟩
  simp only [lift, bind_tc_ok, to_vec_eq, zeroize.Zeroizing.new]
  step with blanks _ rfl as ⟨held, l1, l2⟩
  rw [onFresh, if_neg c3.2, beside, if_pos ⟨c1, S, c2, c3.1⟩]
  refine ⟨⟨⟨⟨by simpa using K, S, hj, H.pairs, H.own, hsets, by simpa using s1', hc, by simp [none], htag, Store.run_named rfl rfl, rfl⟩, rfl, rfl, rfl, ?_, ?_, rfl,
    marked_of_plain rfl, fun _ _ => rfl⟩, rfl, by simp, by simp, by simp, rfl, rfl, esalt, by simp [l2], rfl, .inl ⟨rfl, rfl, rfl⟩⟩, by simp [esalt]⟩
  · have l : (keyList first.pairs).length = first.terms.n.val := by simpa [keyList] using H.pairs
    refine List.ext_getElem (by simp [l]) fun i h1 h2 => ?_
    simp [h1]
  · show keyList seeds ++ keyList (alloc.vec.Vec.new _) = (heldBy ⟨first.terms, some F⟩ first.me.val).map fun _ => zeros 32
    rw [s2, heldBy_eq (t := ⟨first.terms, some F⟩) hj, List.map_const', ← hsets, ← hc]
    simp [none, keyList, nats]

theorem wanted_spec (W : Words64) {s h} (H : Is s h) (want : zeroize.Zeroizing (alloc.vec.Vec U8)) (hw : want.val.val = []) :
    setup.Setup.finish_loop ⟨0#usize, s.keys.terms.n⟩ s.keys.me s.held want
      ⦃ r => bytes r.val.val = (others h.n h.me).flatMap h.held ⦄ := by
  have big := big W
  have hn := H.keys.n
  have hn' := H.keys.n_le
  have hl := H.held_length
  unfold setup.Setup.finish_loop
  refine index_loop _ (fun k (x : zeroize.Zeroizing (alloc.vec.Vec U8)) => x.val.val.length ≤ 32 * k ∧
    bytes x.val.val = (others k h.me).flatMap h.held) _ _ _ _ (by simp) (by simp [hw]) ?_ ?_
  · rintro l it it' x hl' e ⟨I0, I1⟩
    simp only [setup.Setup.finish_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    split
    · rename_i c
      have c : l.val ≠ h.me := by rw [← H.keys.me]; simpa [nums] using c
      simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
      have ll : l.val < s.held.val.val.length := by omega
      step as ⟨a, ha⟩
      step as ⟨y, hy⟩
      have ly : y.val.length = 32 := by simp [hy]
      step with extend_spec x.val y (by omega) as ⟨z, hz⟩
      refine ⟨_, rfl, by simp only [hz, List.length_append]; omega, ?_⟩
      rw [others_succ, if_neg c, List.flatMap_append, ← I1, List.flatMap_singleton, ← H.held_at ll, hz, bytes_append, hy, ha]
      simp
    · rename_i c
      have c : l.val = h.me := by rw [← H.keys.me]; simpa [nums] using c
      exact (spec_ok _).2 ⟨_, rfl, by omega, by rw [others_succ, if_pos c, List.append_nil, I1]⟩
  · rintro it it' x e ⟨-, I⟩
    simp only [setup.Setup.finish_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hn ▸ I⟩

/-- The tests of finish, for any end that gives the keys. -/
theorem finish_spec (W : Words64) {s h} (H : Is s h) (b : Slice U8) {R : keys.Keys → Stock → Prop}
    (hR : (match s.sealing with
      | none => ok (.Ok s.keys)
      | some x => do
        let k ← setup.sealed.Sealing.close x s.keys
        ok (.Ok k) : Result (core.result.Result keys.Keys Abort))
      ⦃ r => Matches R r (.ok { h.toStock with mark := h.sealing.elim h.mark (·.kept) }) ⦄) :
    setup.Setup.finish s b ⦃ r => Matches R r (h.finish (bytes b.val)) ⦄ := by
  have big := big W
  have hn := H.keys.n
  have hn' := H.keys.n_le
  unfold setup.Setup.finish
  rw [Holder.finish, ← H.round, bytes_length]
  split
  · rename_i c
    rw [if_pos (by simpa [nums, setup.ROUNDS] using c), spec_ok]; rfl
  rename_i c
  rw [if_neg (by simpa [nums, setup.ROUNDS] using c)]
  step as ⟨i1, h1⟩
  step as ⟨i2, h2⟩
  split
  · rename_i c
    rw [if_pos (by simp [nums] at c; omega), spec_ok]; rfl
  rename_i c1
  rw [if_neg (by simp [nums] at c1; omega)]
  step as ⟨i3, h3⟩
  step as ⟨want, hw⟩
  step with wanted_spec W H want (by rw [hw]; rfl) as ⟨w, ew⟩
  step as ⟨v, hv⟩
  step as ⟨r, hr⟩
  rw [← ew, ← hv]
  split
  · rename_i c
    rw [if_pos (by simpa [eq_comm] using hr.1 c)]
    exact hR
  · rename_i c
    rw [if_neg (by simpa [eq_comm] using hr.not.1 c)]
    unfold rule.SETUP_ECHO rule.off
    step as ⟨x, hx⟩
    exact (spec_ok _).2 rfl
theorem finishes_holds : Finishes := fun W s h H e b => finish_spec W H b (by
  obtain ⟨a, -, c⟩ | ⟨-, -, z, hz, -⟩ := H.sealing
  · simp only [a, e, spec_ok]
    exact ⟨H.keys, c⟩
  · rw [e] at hz; cases hz)

end Refine.SeedEngine.Proof.Setup
