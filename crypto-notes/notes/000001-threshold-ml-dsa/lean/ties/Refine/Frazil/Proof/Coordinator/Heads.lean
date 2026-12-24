import Refine.Frazil.Proof.Coordinator.Open
/-! # The first parts of bodies -/
noncomputable section
namespace Refine.Frazil.Desk.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Refine.SeedEngine.Proof Refine.Frazil.Proof Classical
open Refine.SeedEngine hiding sixFrom sixBytes unpackP IsSix
open frazil.profile (Profile)
open frazil.items (Order)
open frazil.key (Group)
open frazil.coordinator (Coordinator Schedule)
open seed_engine (Abort)
open seed_engine.relay (Relay)
open Common (Bytes Vec)
open Refine.SeedEngine.Large (P unpackP sixFrom sixBytes IsSix)
attribute [-step] Proof.late_spec Proof.signs_spec Proof.all_spec Proof.folds_spec Proof.small_spec Proof.slot_spec
attribute [-step] Proof.held_spec Proof.primes_spec Proof.modulus_spec Proof.lanes_spec Proof.stored_lanes_spec Proof.bundles_spec
attribute [-step] Proof.first_cell_spec Proof.arc_spec Proof.piece_spec Proof.panel_spec Proof.garblers_spec Proof.row_panel_spec
attribute [-step] Proof.in_slot_spec Proof.order_fits_spec Proof.sent_bytes_spec Proof.lane_weight_spec Proof.term_bytes_spec Proof.body_bytes_spec
attribute [local step] Proof.all_served Proof.folds_served Proof.small_served Proof.slot_served Proof.held_served Proof.primes_served
attribute [local step] Proof.modulus_served Proof.lanes_served Proof.bundles_served Proof.first_cell_served Proof.arc_served Proof.piece_served
attribute [local step] Proof.in_slot_served Proof.order_fits_served Proof.sent_bytes_on Proof.lane_weight_on Proof.term_bytes_on Proof.body_bytes_on
variable [X : Ext]

/-- The accept keys of a first part that passed. -/
def IsDue (p : Profile) (a : alloc.vec.Vec (alloc.vec.Vec U8)) (y : List Bytes) : Prop := owned a.val = y ∧ Sizes y p.t.val (keyBytes p)

omit X in
theorem or_zero (a b : U8) : a ||| b = 0#u8 ↔ a = 0#u8 ∧ b = 0#u8 := by
  simp only [UScalar.eq_equiv, UScalar.val_or]; exact Nat.or_eq_zero_iff
omit X in
theorem zero_spec (m : Messages) : coordinator.levers.zero m ⦃ r => (r = true ↔ ∀ y ∈ owned m.val, ∀ x ∈ y, x = 0) ⦄ := by
  unfold coordinator.levers.zero coordinator.levers.zero_loop0
  refine spec_bind (index_loop _ (fun k (o : U8) => o = 0#u8 ↔ ∀ v ∈ m.val.take k, ∀ x ∈ v.val, x = 0#u8)
    (fun o => o = 0#u8 ↔ ∀ v ∈ m.val, ∀ x ∈ v.val, x = 0#u8) _ _ _ (by simp) (by simp) ?_ ?_) fun o ho => ?_
  · intro j it it' o hj e ho
    have hj : j.val < m.val.length := by simpa using hj
    simp only [coordinator.levers.zero_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨v, hv⟩
    unfold coordinator.levers.zero_loop0_loop0
    refine spec_bind (index_loop _ (fun k (u : U8) => u = 0#u8 ↔ o = 0#u8 ∧ ∀ x ∈ v.val.take k, x = 0#u8)
      (fun u => u = 0#u8 ↔ o = 0#u8 ∧ ∀ x ∈ v.val, x = 0#u8) _ _ _ (by simp) (by simp) ?_ ?_) fun u hu => (spec_ok _).2 ⟨_, rfl, ?_⟩
    · intro i it it' u hi e hu
      have hi : i.val < v.val.length := by simpa using hi
      simp only [coordinator.levers.zero_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
      step as ⟨w, hw⟩
      obtain rfl : w = v := hw.trans hv.symm
      step as ⟨x, hx⟩
      simp only [lift, bind_tc_ok, spec_ok]
      exact ⟨_, rfl, by rw [or_zero, hu, forall_take _ _ hi, hx, and_assoc]⟩
    · intro it it' u e hu
      simp only [coordinator.levers.zero_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
      exact ⟨_, rfl, by simpa using hu⟩
    · rw [hu, ho, forall_take _ _ hj, hv]
  · intro it it' o e ho
    simp only [coordinator.levers.zero_loop0.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, by simpa using ho⟩
  · simp only [spec_ok, decide_eq_true_eq, ho, owned, bytes, List.forall_mem_map, Fin.ext_iff, byte_val, UScalar.eq_equiv]
    rfl

theorem open_head_spec (W : Words64) {c b n r f} (h : At c b) (hn : Room n b) (e : n ≤ 2 ^ 50) (S : U32) (hS : Signers c.group.profile S.val)
    (hr : IsLive r f) (he : Ends c.group.profile r f) (ho : f.opened < f.positions.length)
    (hc : f.chains.length = c.group.profile.t.val) (m : alloc.vec.Vec (alloc.vec.Vec U8))
    (hm : Sizes (owned m.val) c.group.profile.t.val (headBytes c.group.profile)) (x)
    (hx : b.opensHead c.group S.val f (owned m.val) = some x) :
    coordinator.levers.Coordinator.open_head c r S m ⦃ o => Opens (IsDue c.group.profile) c b f (n + 1) x o ∧ ∀ y ∈ x.1.toOption, y.2.opened = f.opened + 1 ⦄ := by
  have hp := h.fixed.1.row
  have := hp.bundles_le; have := bodyBytes_le hp; have := he.order
  obtain ⟨-, f2, -, f4, -, f6, -, -, f9⟩ := hr.fields
  have lp : r.positions.val.length = f.positions.length := by rw [← f2]; simp [pairs]
  have lc : r.chains.val.length = c.group.profile.t.val := by rw [← hc, ← f6]; simp
  have lm : m.val.length = c.group.profile.t.val := by rw [← hm.1]; simp [owned]
  have ct : c.counts.tested.val = b.counts.tested ∧ c.counts.passed.val = b.counts.passed := by rw [h.plain.2.1]; exact ⟨rfl, rfl⟩
  have lt : b.counts.tested < 2 ^ 63 + n ∧ b.counts.passed < 2 ^ 63 + n := ⟨hn.1 _ (by simp), hn.1 _ (by simp)⟩
  unfold coordinator.levers.Coordinator.open_head
  step as ⟨all, ha⟩
  step with head_bytes_on W hp 0#usize (by simp) as ⟨terms, hterms⟩
  have et : terms.val = termsBytes c.group.profile := hterms
  have z8 := he.form.2
  step as ⟨nm, kit, hname⟩
  have en : ident nm = f.positions[f.opened]!.1 := by
    rw [← f2, ← f9, getElem!_pos _ _ (by simp [pairs]; omega)]; simp only [pairs, List.getElem_map, ← hname]
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  have m1 := h.counts { c.counts with tested := i2 }
  have e1 : ({ b with counts := tally { c.counts with tested := i2 } } : Board) =
      { b with counts := { b.counts with tested := b.counts.tested + 1 } } := by rw [h.plain.2.1]; simp only [tally, hi2]
  rw [e1] at m1
  have r1 : Counted (n + 1) b { b with counts := { b.counts with tested := b.counts.tested + 1 } } :=
    ⟨rfl, fun y hy => by
      have := (hn.mono n.le_succ).1
      simp only [List.cons_append, List.nil_append, List.mem_cons, forall_eq_or_imp] at this hy
      rcases hy with rfl | rfl | rfl | rfl | rfl | hy <;> first | omega | tauto, (hn.mono n.le_succ).2⟩
  have ends : Ends c.group.profile { r with opened := i1 } f := { he with }
  have live : IsLive { r with opened := i1 } { f with opened := f.opened + 1 } := ⟨hr.1, by have := hr.2; rw [this]; simp only [hi1]⟩
  unfold Board.opensHead at hx
  dsimp only at hx
  rw [← en] at hx
  step with held_at_spec m1.1 nm as ⟨o, hk⟩
  rcases ek : Board.kept _ (ident nm) with _ | y <;> rw [ek] at hk hx <;> cases hk
  · obtain rfl := Option.some.inj hx
    exact (spec_ok _).2 ⟨⟨m1, r1, ends, rfl⟩, by simp [Except.toOption]⟩
  rename_i k hk
  dsimp only at hx
  simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok]
  step with unwrap_spec { r with opened := i1 } r.opened m.slice (lm.trans lc.symm) as ⟨s, hs, hs'⟩
  change owned s.val = List.zipWith _ (chs r) (owned m.val) at hs
  simp only [chs, f4, f6, f9] at hs
  have ls : s.val.length = c.group.profile.t.val := by rw [← lm]; exact (List.length_map _).symm.trans ((congrArg List.length hs').trans (List.length_map _))
  have lv : ∀ v ∈ s.val, v.val.length = headBytes c.group.profile := fun v hv => by
    obtain ⟨u, hu, eu⟩ := List.mem_map.1 (hs' ▸ List.mem_map_of_mem (f := fun a : alloc.vec.Vec U8 => a.val.length) hv)
    rw [← eu, ← hm.2 _ (List.mem_map_of_mem hu)]; simp [bytes]
  have eb : headBytes c.group.profile = termsBytes c.group.profile + 8 := rfl
  step with cut_spec (alloc.vec.Vec.deref ⟨s⟩) 0#usize terms (fun v hv => by rw [deref_val] at hv; rw [lv v hv]; show 0 + _ ≤ _; omega) as ⟨v, hv, hv1, hv2⟩
  rw [deref_val] at hv hv1
  change owned v.val = cutAt (owned s.val) 0 terms.val at hv
  rw [← hs, ← et, ← hv] at hx
  rcases eo : Board.keysOf c.group S.val (ident nm) y (owned v.val) with _ | o <;> rw [eo] at hx <;> simp only [Option.map, reduceCtorEq] at hx
  step with keys_spec W m1.1 hS nm k y hk ek all.deref (by rw [deref_val, ha]) v.deref (by rw [deref_val, hv1]; exact ls)
    (fun u hu => by rw [deref_val] at hu; rw [hv2 u hu, et]) o (by rw [deref_val]; exact eo) as ⟨o1, h1⟩
  rcases h1 with @⟨⟨reject, keys⟩, z, h1⟩ | _
  swap
  · obtain rfl := Option.some.inj hx
    exact (spec_ok _).2 ⟨⟨m1, r1, ends, rfl⟩, by simp [Except.toOption]⟩
  obtain ⟨k1, k2, k3, k4, k5⟩ := h1
  dsimp only at k1 k2 k3 k4 k5 hx
  step with cut_spec (alloc.vec.Vec.deref ⟨s⟩) terms r.zeros (fun v hv => by rw [deref_val] at hv; rw [lv v hv]; omega) as ⟨u, hu, hu1, hu2⟩
  rw [deref_val] at hu hu1
  have la : all.val.length = c.group.profile.t.val := by rw [← hS.length, ← ha]; simp [nats]
  have k6 : ∀ v ∈ keys.val, v.val.length ≤ 64 := fun v hv => (k5 v hv).trans_le (key_le _)
  step with unlock_spec W ends f4 r.opened (by omega) all.deref keys.deref u.slice (by rw [deref_val, la]; exact hu1.trans ls)
    (by rw [deref_val, k4]; exact hu1.trans ls) (by rw [deref_val]; exact k6) as ⟨pts, hpts, lpts⟩
  have ep : owned pts.val = ((rising S.val).zip (z.2.zip (owned s.val))).map
      fun y => f.unlocked c.group.profile f.opened y.1 y.2.1 (y.2.2.drop terms.val) := by
    rw [hpts, deref_val, deref_val, ha, k2, show owned u.slice.val = _ from hu]
    change List.map _ (List.zip _ (List.zip _ (cutAt (owned s.val) _ _))) = _
    have : cutAt (owned s.val) terms.val r.zeros.val = (owned s.val).map (·.drop terms.val) := List.map_congr_left fun v hv => by
      obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hv
      exact List.take_of_length_le (by simp [bytes, lv w hw]; omega)
    rw [this, List.zip_map_right, List.zip_map_right, List.map_map, f9]; rfl
  step with zero_spec (alloc.vec.Vec.deref ⟨pts⟩) as ⟨good, hg⟩
  have eg : good = true ↔ ∀ y ∈ (rising S.val).zip (z.2.zip (owned s.val)),
      f.unlocked c.group.profile f.opened y.1 y.2.1 (y.2.2.drop terms.val) = List.replicate 8 0 := by
    rw [hg, deref_val, ← List.forall_mem_map (P := (· = List.replicate 8 0)), ← ep]
    refine forall₂_congr fun y hy => ?_
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hy
    obtain ⟨w', hw', e⟩ := List.mem_map.1 (lpts ▸ List.mem_map_of_mem (f := fun a : alloc.vec.Vec U8 => a.val.length) hw)
    rw [List.eq_replicate_iff, bytes_length, ← e, hu2 w' hw', z8, eq_self, true_and]
  obtain rfl := Option.some.inj hx
  split
  · rw [if_pos (eg.1 ‹_›)]
    step as ⟨i4, hi4⟩
    have m2 := h.counts { c.counts with tested := i2, passed := i4 }
    have e2 : ({ b with counts := tally { c.counts with tested := i2, passed := i4 } } : Board) =
        { b with counts := { b.counts with tested := b.counts.tested + 1, passed := b.counts.passed + 1 } } := by
      rw [h.plain.2.1]; simp only [tally, hi2, hi4]
    rw [e2] at m2
    refine ⟨⟨m2, ⟨rfl, fun y hy => ?_, (hn.mono n.le_succ).2⟩, ends, .some ⟨k2, k2 ▸ ⟨by simp [owned, k4], fun y hy => ?_⟩⟩, live, rfl, rfl⟩,
      by simp [Except.toOption]⟩
    · have := (hn.mono n.le_succ).1
      simp only [List.cons_append, List.nil_append, List.mem_cons, forall_eq_or_imp] at this hy
      rcases hy with rfl | rfl | rfl | rfl | rfl | hy <;> first | omega | tauto
    · obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hy
      rw [bytes_length, k5 w hw]
  · rw [if_neg (mt eg.2 ‹_›)]
    step with reject_spec { r with opened := i1 } reject.deref c.without (by rw [deref_val, k3]; exact lc.symm) as ⟨r', g1, g2⟩
    have := g1.live live
    rw [show List.map _ r'.chains.val = _ from g2, deref_val, k1, show chs _ = f.chains from f6] at this
    refine ⟨⟨m1, r1, by rw [g1.eq]; exact { he with }, .none, this, rfl, ?_⟩, by simp [Except.toOption]⟩
    have : z.1.length = c.group.profile.t.val := by rw [← k1, ← k3]; simp [owned]
    simp only [List.length_zipWith]; omega

theorem open_heads_spec (W : Words64) {c b n r f} (h : At c b) (hn : Room n b) (e : n ≤ 2 ^ 49) (S : U32) (hS : Signers c.group.profile S.val)
    (hr : IsLive r f) (he : Ends c.group.profile r f) (x : coordinator.Parts) (ho : f.opened + x.bodies.val ≤ f.picks.length)
    (hp' : f.picks.length = f.named + f.asked) (hc : 0 < x.bodies.val → f.chains.length = c.group.profile.t.val) (m : Messages)
    (lm : m.val.length = c.group.profile.t.val) (hm : ∀ v ∈ m.val, x.first.val + headBytes c.group.profile * x.bodies.val ≤ v.val.length) (y)
    (hy : Board.opensHeads c.group S.val (owned m.val) x.bodies.val x.first.val f b = some y) :
    coordinator.levers.Coordinator.open_heads c r S m x ⦃ o => Opens (IsDue c.group.profile) c b f (n + 16) y o ∧ ∀ z ∈ y.1.toOption,
      if z.1.isSome then f.opened < z.2.opened ∧ z.2.opened ≤ f.opened + x.bodies.val else z.2.opened = f.opened + x.bodies.val ⦄ := by
  have hp := h.fixed.1.row
  have := he.order; have := bodyBytes_le hp
  have hb : headBytes c.group.profile = termsBytes c.group.profile + 8 := rfl
  unfold coordinator.levers.Coordinator.open_heads coordinator.levers.Coordinator.open_heads_loop
  step with head_bytes_on W hp r.zeros he.form.2.le as ⟨each, heach⟩
  rw [he.form.2, ← hb] at heach
  set g := c.group with hg
  refine index_loop _ (fun k (s : Coordinator × coordinator.Run × core.result.Result (Option (alloc.vec.Vec (alloc.vec.Vec U8))) Abort) =>
      (∃ b' f', s.2.2 = .Ok none ∧ Opens (IsDue g.profile) c b f (n + k) (.ok (none, f'), b') (s.2.2, s.1, s.2.1) ∧
      f'.opened = f.opened + k ∧
      Board.opensHeads g S.val (owned m.val) (x.bodies.val - k) (x.first.val + headBytes g.profile * k) f' b' = some y) ∨
      (s.2.2 ≠ .Ok none ∧ Opens (IsDue g.profile) c b f (n + 16) y (s.2.2, s.1, s.2.1) ∧ ∀ z ∈ y.1.toOption,
        z.1.isSome ∧ f.opened < z.2.opened ∧ z.2.opened ≤ f.opened + x.bodies.val)) _ 0#usize _ (c, r, .Ok none) (by simp) ?_ ?_ ?_
  · exact .inl ⟨b, f, rfl, ⟨.refl h, ⟨rfl, hn⟩, he, .none, hr, rfl, rfl⟩, rfl, hy⟩
  · rintro k it it' ⟨c', r', found⟩ hk ek (⟨b', f', rfl, ⟨m1, n1, e1, -, l1, a1⟩, o1, y1⟩ | ⟨ne, rest⟩)
    · have hk : k.val < x.bodies.val := hk
      dsimp only at m1 n1 e1 l1 a1
      have eg : c'.group = g := m1.2.1
      simp only [coordinator.levers.Coordinator.open_heads_loop.body, ek, bind_tc_ok, uncurry_apply_pair, if_true]
      have : headBytes g.profile * (k.val + 1) ≤ headBytes g.profile * x.bodies.val := Nat.mul_le_mul_left _ hk
      have : headBytes g.profile * x.bodies.val ≤ 3800 * 16 := Nat.mul_le_mul (by omega) (by omega)
      rw [Nat.mul_succ] at *
      have big : x.first.val + each.val * k.val ≤ Usize.max := by
        obtain ⟨v, hv⟩ := List.exists_mem_of_length_pos (show 0 < m.val.length by have := hp.late_eq; omega)
        have := hm v hv; have := v.property; rw [heach]; omega
      step as ⟨i1, hi1⟩
      step as ⟨i2, hi2⟩
      step with cut_spec m i2 each (fun v hv => by have := hm v hv; rw [hi2, hi1, heach]; omega) as ⟨v, hv, hv1, hv2⟩
      rw [show x.bodies.val - k.val = x.bodies.val - (k.val + 1) + 1 by omega, Board.opensHeads] at y1
      rw [hi2, hi1, heach] at hv
      rw [← hv] at y1
      obtain ⟨z, hz, y2⟩ := Option.bind_eq_some_iff.1 y1
      have p1 : f'.picks = f.picks ∧ f'.named = f.named ∧ f'.asked = f.asked ∧ f'.coin = f.coin ∧ f'.positions = f.positions := by
        rw [a1.eq]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      have e1' : Ends c'.group.profile r' f' := by rw [eg, a1.eq]; exact { e1 with }
      step with open_head_spec W m1.1 n1.room (by omega) S (eg ▸ hS) l1 e1' (by rw [p1.2.2.2.2]; omega)
        (by rw [a1.length, eg]; exact hc (by omega)) v (by
          rw [eg]; exact ⟨by simp [owned, hv1, lm], fun u hu => by
            obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hu; simp [bytes, hv2 w hw, heach]⟩) z (eg ▸ hz) as ⟨found, c2, r2, q1, q2⟩
      obtain ⟨m2, n2, e2, k2⟩ := q1
      dsimp only at m2 n2 e2 k2
      have e2' : Ends g.profile r2 f := by rw [eg, a1.eq] at e2; exact { e2 with }
      rw [eg] at k2
      refine ⟨_, rfl, ?_⟩
      rcases z with ⟨_ | ⟨_ | p, f2⟩, b2⟩ <;> rcases found with (_ | a) | a <;> simp only [Matches] at k2
      · obtain rfl := Option.some.inj y2
        exact .inr ⟨nofun, ⟨m1.trans m2, ⟨(n1.trans n2).eq, n2.room.mono (by omega)⟩, e2', k2⟩, by simp [Except.toOption]⟩
      · have := q2 _ rfl
        exact .inl ⟨b2, f2, rfl, ⟨m1.trans m2, n1.trans n2, e2', .none, k2.2.1, a1.trans k2.2.2⟩, by dsimp only at this; omega,
          by rw [← Nat.add_assoc]; exact y2⟩
      · cases k2.1
      · cases k2.1
      · obtain rfl := Option.some.inj y2
        have := q2 _ rfl
        refine .inr ⟨nofun, ⟨m1.trans m2, ⟨(n1.trans n2).eq, n2.room.mono (by omega)⟩, e2', k2.1, k2.2.1, a1.trans k2.2.2⟩, ?_⟩
        rintro _ ⟨⟩
        dsimp only at this ⊢
        exact ⟨rfl, by omega, by omega⟩
    · rcases found with (_ | a) | a
      · exact absurd rfl ne
      all_goals
        simp only [coordinator.levers.Coordinator.open_heads_loop.body, ek, bind_tc_ok, uncurry_apply_pair, Bool.false_eq_true, if_false, spec_ok]
        exact ⟨_, rfl, .inr ⟨ne, rest⟩⟩
  · rintro it it' ⟨c', r', found⟩ ek hI
    simp only [coordinator.levers.Coordinator.open_heads_loop.body, ek, bind_tc_ok, uncurry_apply_pair, spec_ok]
    refine ⟨_, rfl, ?_⟩
    rcases hI with ⟨b', f', rfl, ⟨m1, n1, rest⟩, o1, y1⟩ | ⟨-, q, rest⟩
    · rw [Nat.sub_self, Board.opensHeads] at y1
      obtain rfl := Option.some.inj y1
      refine ⟨⟨m1, ⟨n1.eq, n1.room.mono (by omega)⟩, rest⟩, ?_⟩
      rintro _ ⟨⟩
      simpa using o1
    · exact ⟨q, fun z hz => by rw [if_pos (rest z hz).1]; exact (rest z hz).2⟩

end Refine.Frazil.Desk.Proof
