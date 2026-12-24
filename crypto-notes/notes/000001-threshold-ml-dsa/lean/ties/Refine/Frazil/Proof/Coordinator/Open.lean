import Refine.Frazil.Proof.Coordinator.Chains
import Refine.Frazil.Proof.Coordinator.Signature
import Refine.Frazil.Proof.Coordinator.Fields
/-! # The bodies of a round -/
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

omit X in
theorem _root_.Refine.Frazil.Desk.At.counts {c b} (h : At c b) (k : coordinator.Counts) :
    Moved c { c with counts := k } { b with counts := tally k } :=
  ⟨⟨h.fixed, ⟨h.plain.1, rfl, h.plain.2.2⟩, h.form, h.batches, h.run, { h.fit with }⟩, rfl, rfl, rfl, rfl, rfl⟩
/-- The boards differ in their counts alone, which lie under n. -/
structure Counted (n : ℕ) (b b' : Board) : Prop where
  eq : b' = { b with counts := b'.counts }
  room : Room n b'
omit X in
theorem Counted.trans {n m b b' b''} (h : Counted n b b') (k : Counted m b' b'') : Counted m b b'' := ⟨by rw [k.eq, h.eq], k.room⟩
/-- The lists differ in chains and in the number of opened positions alone. -/
structure Later (f f' : Live) : Prop where
  eq : f' = { f with opened := f'.opened, chains := f'.chains }
  length : f'.chains.length = f.chains.length
omit X in
theorem Later.trans {f f' f''} (h : Later f f') (k : Later f' f'') : Later f f'' := ⟨by rw [k.eq, h.eq], k.length.trans h.length⟩
def IsPass (t : ℕ) (a : coordinator.Passed) (y : Pass) : Prop :=
  owned a.keys.val = y.1 ∧ a.signature.map sent = y.2 ∧ a.keys.val.length = t ∧ ∀ k ∈ a.keys.val, k.val.length ≤ 64
/-- The message in work has the signers S. -/
structure Signers (p : Profile) (S : ℕ) : Prop where
  lt : S < 2 ^ p.n.val
  length : (rising S).length = p.t.val

theorem keys_spec (W : Words64) {c b} (h : At c b) {S : ℕ} (hS : Signers c.group.profile S) (x : view.Name) (k : coordinator.Kept) (y : Held)
    (hk : IsHeld k y) (hy : b.kept (ident x) = some y) (all : Slice Usize) (ha : nats all.val = rising S) (terms : Messages)
    (hl : terms.val.length = c.group.profile.t.val) (ht : ∀ v ∈ terms.val, v.val.length = termsBytes c.group.profile) (o)
    (ho : Board.keysOf c.group S (ident x) y (owned terms.val) = some o) :
    Coordinator.keys c (x, k) all terms ⦃ r => Option.Rel (fun a z => owned a.1.val = z.1 ∧ owned a.2.val = z.2 ∧
      a.1.val.length = c.group.profile.t.val ∧ a.2.val.length = c.group.profile.t.val ∧ ∀ v ∈ a.2.val, v.val.length = keyBytes c.group.profile) r o ⦄ := by
  have fit := kept_fits h.fit hy
  have hp := h.fixed.1.row
  have la : all.val.length = c.group.profile.t.val := by rw [← hS.length, ← ha]; simp [nats]
  unfold Coordinator.keys
  unfold Board.keysOf at ho
  rw [← hk.2.2.2] at ho fit
  obtain ⟨ke, kw, kd, _ | l⟩ := k <;> simp only [Option.map] at ho fit
  · have c3 : Three c.group.profile := by_contra fun n => by simp [n] at fit
    step with sums_of_spec W terms (fun v hv => by rw [ht v hv, hl, termsBytes, if_pos c3]) as ⟨v, hv, hv'⟩
    rw [strings_clone]
    simp only [bind_tc_ok, spec_ok]
    have lv : v.val.length = c.group.profile.t.val := by simpa [owned, hl] using congrArg List.length hv
    obtain rfl := Option.some.inj ho
    have lt : (owned terms.val).length = terms.val.length := by simp [owned]
    exact .some ⟨by rw [hv, lt], by rw [hv, lt], lv, lv, fun a ha => by rw [hv' a ha, keyBytes, if_pos c3]⟩
  · have c2 : ¬ Three c.group.profile := fun n => by simp [n] at fit
    have fl : FitTables c.group.profile (tablesOf l) := by simpa [c2] using fit
    rcases e' : openKeys c.group (ident x) (tablesOf l) (owned terms.val) with _ | z <;> rw [e'] at ho <;> simp only [reduceCtorEq] at ho
    obtain rfl := Option.some.inj ho
    step with garble_open_spec W c.group ⟨hp, c2⟩ l fl x.batch x.index terms c.without z e' as ⟨r, hr, hr'⟩
    rcases z with _ | z <;> rcases r with _ | r <;> simp only [Option.map, reduceCtorEq] at hr
    · simp [core.option.Option.Insts.CoreOpsTry_traitTry.branch,
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual]
    · simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_tc_ok]
      obtain ⟨l1, l2⟩ := hr' z rfl
      have hr := Option.some.inj hr
      step as ⟨u, hu⟩
      have eu : u.val.map (bytes ·.val) = z.1 := by
        have := congrArg (·[0]?) hr
        rw [List.getElem?_map, List.getElem?_eq_getElem (by simp)] at this
        rw [hu]; exact Option.some.inj this
      have inside : ∀ j ∈ all.val, j.val < c.group.profile.n.val := fun j hj => rising_lt hS.lt (ha ▸ List.mem_map_of_mem hj)
      step with of_signers_spec u.deref all (fun j hj => by
        rw [deref_val, ← List.length_map (f := fun a : Digest => bytes a.val), eu, l1]; exact inside j hj) as ⟨v, hv, _⟩
      step as ⟨w, hw⟩
      have ew : w.val.map (bytes ·.val) = z.2 := by
        have := congrArg (·[1]?) hr
        rw [List.getElem?_map, List.getElem?_eq_getElem (by simp)] at this
        rw [hw]; exact Option.some.inj this
      step with of_signers_spec w.deref all (fun j hj => by
        rw [deref_val, ← List.length_map (f := fun a : Digest => bytes a.val), ew, l2]; exact inside j hj) as ⟨v', hv', hl'⟩
      rw [deref_val, ha] at hv hv'
      exact .some ⟨by rw [hv, eu], by rw [hv', ew], by simpa [owned, hS.length] using congrArg List.length hv,
        by simpa [owned, hS.length] using congrArg List.length hv', fun a ha => by rw [hl' a ha, keyBytes, if_neg c2]⟩

/-- What the calls that open bodies give. -/
def Opens {α β : Type} (R : α → β → Prop) (c : Coordinator) (b : Board) (f : Live) (n : ℕ) (x : Move (Option β × Live))
    (o : core.result.Result (Option α) Abort × Coordinator × coordinator.Run) : Prop :=
  Moved c o.2.1 x.2 ∧ Counted n b x.2 ∧ Ends c.group.profile o.2.2 f ∧
    Matches (fun a y => Option.Rel R a y.1 ∧ IsLive o.2.2 y.2 ∧ Later f y.2) o.1 x.1
abbrev Opened (c : Coordinator) := Opens (IsPass c.group.profile.t.val) c

theorem open_spec (W : Words64) {c b n r f} (h : At c b) (hn : Room n b) (e : n ≤ 2 ^ 50) (S : U32) (hS : Signers c.group.profile S.val)
    (μ : Digest) (hr : IsLive r f) (he : Ends c.group.profile r f) (ho : f.opened < f.picks.length) (hp' : f.picks.length = f.named + f.asked)
    (hc : f.chains.length = c.group.profile.t.val) (m : alloc.vec.Vec (alloc.vec.Vec U8))
    (hm : Sizes (owned m.val) c.group.profile.t.val (bodyBytes c.group.profile)) (x)
    (hx : b.opens c.group S.val (bytes μ.val) f (owned m.val) = some x) :
    Coordinator.open c r S μ m ⦃ o => Opened c b f (n + 1) x o ∧ ∀ y ∈ x.1.toOption, y.2.opened = f.opened + 1 ⦄ := by
  have hp := h.fixed.1.row
  have := hp.bundles_le; have := bodyBytes_le hp; have := he.order
  obtain ⟨-, f2, -, f4, -, f6, -, -, f9⟩ := hr.fields
  have lp : r.positions.val.length = f.positions.length := by rw [← f2]; simp [pairs]
  have lc : r.chains.val.length = c.group.profile.t.val := by rw [← hc, ← f6]; simp
  have lm : m.val.length = c.group.profile.t.val := by rw [← hm.1]; simp [owned]
  have ct : c.counts.tested.val = b.counts.tested ∧ c.counts.passed.val = b.counts.passed := by rw [h.plain.2.1]; exact ⟨rfl, rfl⟩
  have lt : b.counts.tested < 2 ^ 63 + n ∧ b.counts.passed < 2 ^ 63 + n := ⟨hn.1 _ (by simp), hn.1 _ (by simp)⟩
  unfold Coordinator.open
  step as ⟨all, ha⟩
  step as ⟨nm, kit, hname⟩
  have en : ident nm = f.positions[f.opened]!.1 := by
    rw [← f2, ← f9, getElem!_pos _ _ (by simp [pairs]; omega)]; simp only [pairs, List.getElem_map, ← hname]
  step as ⟨i, hi⟩
  step with wide_bytes_spec i 23#usize (by scalar_tac) as ⟨len, hlen⟩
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
  unfold Board.opens at hx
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
  have lv : ∀ v ∈ s.val, v.val.length = bodyBytes c.group.profile := fun v hv => by
    obtain ⟨u, hu, eu⟩ := List.mem_map.1 (hs' ▸ List.mem_map_of_mem (f := fun a : alloc.vec.Vec U8 => a.val.length) hv)
    rw [← eu, ← hm.2 _ (List.mem_map_of_mem hu)]; simp [bytes]
  step as ⟨i3, hi3⟩
  have eb : bodyBytes c.group.profile = termsBytes c.group.profile + len.val := by rw [hlen, hi]; rfl
  step as ⟨terms, hterms⟩
  have et : terms.val = termsBytes c.group.profile := by omega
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
  step with cut_spec (alloc.vec.Vec.deref ⟨s⟩) terms len (fun v hv => by rw [deref_val] at hv; rw [lv v hv]; omega) as ⟨u, hu, hu1, _⟩
  rw [deref_val] at hu hu1
  have la : all.val.length = c.group.profile.t.val := by rw [← hS.length, ← ha]; simp [nats]
  have k6 : ∀ v ∈ keys.val, v.val.length ≤ 64 := fun v hv => (k5 v hv).trans_le (key_le _)
  step with unlock_spec W ends f4 r.opened (by omega) all.deref keys.deref u.slice (by rw [deref_val, la]; exact hu1.trans ls)
    (by rw [deref_val, k4]; exact hu1.trans ls) (by rw [deref_val]; exact k6) as ⟨pts, hpts, lpts⟩
  replace lpts : pts.val.length = u.val.length := by simpa using congrArg List.length lpts
  have ep : owned pts.val = ((rising S.val).zip (z.2.zip (owned s.val))).map
      fun y => f.unlocked c.group.profile f.opened y.1 y.2.1 (y.2.2.drop terms.val) := by
    rw [hpts, deref_val, deref_val, ha, k2, show owned u.slice.val = _ from hu]
    change List.map _ (List.zip _ (List.zip _ (cutAt (owned s.val) _ _))) = _
    have : cutAt (owned s.val) terms.val len.val = (owned s.val).map (·.drop terms.val) := List.map_congr_left fun v hv => by
      obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hv
      exact List.take_of_length_le (by simp [bytes, lv w hw]; omega)
    rw [this, List.zip_map_right, List.zip_map_right, List.map_map, f9]; rfl
  rw [← ep] at hx
  step with response_spec W hp S (alloc.vec.Vec.deref ⟨pts⟩) k.e.deref y.e
    (by rw [deref_val, hS.length]; exact (lpts.trans (hu1.trans ls)).ge) (by rw [deref_val]; exact hk.1) as ⟨o2, h2⟩
  rw [deref_val] at h2
  change Option.Rel _ o2 (response _ _ (owned pts.val) _) at h2
  rcases er : response c.group.profile S.val (owned pts.val) y.e with _ | Z <;> rw [er] at h2 hx <;> cases h2 <;> obtain rfl := Option.some.inj hx
  · step with reject_spec { r with opened := i1 } reject.deref c.without (by rw [deref_val, k3]; exact lc.symm) as ⟨r', g1, g2⟩
    have := g1.live live
    rw [show List.map _ r'.chains.val = _ from g2, deref_val, k1, show chs _ = f.chains from f6] at this
    refine ⟨⟨m1, r1, by rw [g1.eq]; exact { he with }, .none, this, rfl, ?_⟩, by simp [Except.toOption]⟩
    have : z.1.length = c.group.profile.t.val := by rw [← k1, ← k3]; simp [owned]
    simp only [List.length_zipWith]; omega
  · rename_i w hw
    have lk := hr.1.length_eq
    step as ⟨pk, hpk⟩
    have hc' : IsChosen pk f.picks[f.opened] := by
      have := List.forall₂_iff_get.1 hr.1 |>.2 f.opened (by omega) ho
      rw [hpk]; simpa only [List.get_eq_getElem, f9] using this
    step with finish_spec m1.1 μ pk _ hc' w.deref Z (by rw [deref_val]; exact hw) as ⟨sig, hsig⟩
    step as ⟨i4, hi4⟩
    have m2 := h.counts { c.counts with tested := i2, passed := i4 }
    have e2 : ({ b with counts := tally { c.counts with tested := i2, passed := i4 } } : Board) =
        { b with counts := { b.counts with tested := b.counts.tested + 1, passed := b.counts.passed + 1 } } := by
      rw [h.plain.2.1]; simp only [tally, hi2, hi4]
    rw [e2] at m2
    refine ⟨⟨m2, ⟨rfl, fun y hy => ?_, (hn.mono n.le_succ).2⟩, ends, .some ⟨k2, ?_, k4, k6⟩, live, rfl, rfl⟩, by simp [Except.toOption]⟩
    · have := (hn.mono n.le_succ).1
      simp only [List.cons_append, List.nil_append, List.mem_cons, forall_eq_or_imp] at this hy
      rcases hy with rfl | rfl | rfl | rfl | rfl | hy <;> first | omega | tauto
    · rw [List.getElem?_eq_getElem ho]; exact hsig

theorem open_all_spec (W : Words64) {c b n r f} (h : At c b) (hn : Room n b) (e : n ≤ 2 ^ 49) (S : U32) (hS : Signers c.group.profile S.val)
    (μ : Digest) (hr : IsLive r f) (he : Ends c.group.profile r f) (x : coordinator.Parts) (ho : f.opened + x.bodies.val ≤ f.picks.length)
    (hp' : f.picks.length = f.named + f.asked) (hc : 0 < x.bodies.val → f.chains.length = c.group.profile.t.val) (m : Messages)
    (lm : m.val.length = c.group.profile.t.val) (hm : ∀ v ∈ m.val, x.first.val + bodyBytes c.group.profile * x.bodies.val ≤ v.val.length) (y)
    (hy : Board.opensAll c.group S.val (bytes μ.val) (owned m.val) x.bodies.val x.first.val f b = some y) :
    Coordinator.open_all c r S μ m x ⦃ o => Opened c b f (n + 16) y o ∧ ∀ z ∈ y.1.toOption,
      if z.1.isSome then f.opened < z.2.opened ∧ z.2.opened ≤ f.opened + x.bodies.val else z.2.opened = f.opened + x.bodies.val ⦄ := by
  have hp := h.fixed.1.row
  have := he.order; have := bodyBytes_le hp
  unfold Coordinator.open_all Coordinator.open_all_loop
  step as ⟨each, heach⟩
  set g := c.group with hg
  refine index_loop _ (fun k (s : Coordinator × coordinator.Run × core.result.Result (Option coordinator.Passed) Abort) =>
      (∃ b' f', s.2.2 = .Ok none ∧ Opened c b f (n + k) (.ok (none, f'), b') (s.2.2, s.1, s.2.1) ∧
      f'.opened = f.opened + k ∧
      Board.opensAll g S.val (bytes μ.val) (owned m.val) (x.bodies.val - k) (x.first.val + bodyBytes g.profile * k) f' b' = some y) ∨
      (s.2.2 ≠ .Ok none ∧ Opened c b f (n + 16) y (s.2.2, s.1, s.2.1) ∧ ∀ z ∈ y.1.toOption,
        z.1.isSome ∧ f.opened < z.2.opened ∧ z.2.opened ≤ f.opened + x.bodies.val)) _ 0#usize _ (c, r, .Ok none) (by simp) ?_ ?_ ?_
  · exact .inl ⟨b, f, rfl, ⟨.refl h, ⟨rfl, hn⟩, he, .none, hr, rfl, rfl⟩, rfl, hy⟩
  · rintro k it it' ⟨c', r', found⟩ hk ek (⟨b', f', rfl, ⟨m1, n1, e1, -, l1, a1⟩, o1, y1⟩ | ⟨ne, rest⟩)
    · have hk : k.val < x.bodies.val := hk
      dsimp only at m1 n1 e1 l1 a1
      have eg : c'.group = g := m1.2.1
      simp only [Coordinator.open_all_loop.body, ek, bind_tc_ok, coordinator.waits, if_true]
      have : bodyBytes g.profile * (k.val + 1) ≤ bodyBytes g.profile * x.bodies.val := Nat.mul_le_mul_left _ hk
      have : bodyBytes g.profile * x.bodies.val ≤ 3800 * 16 := Nat.mul_le_mul (by omega) (by omega)
      rw [Nat.mul_succ] at *
      have big : x.first.val + each.val * k.val ≤ Usize.max := by
        obtain ⟨v, hv⟩ := List.exists_mem_of_length_pos (show 0 < m.val.length by have := hp.late_eq; omega)
        have := hm v hv; have := v.property; rw [heach]; omega
      step as ⟨i1, hi1⟩
      step as ⟨i2, hi2⟩
      step with cut_spec m i2 each (fun v hv => by have := hm v hv; rw [hi2, hi1, heach]; omega) as ⟨v, hv, hv1, hv2⟩
      rw [show x.bodies.val - k.val = x.bodies.val - (k.val + 1) + 1 by omega, Board.opensAll] at y1
      rw [hi2, hi1, heach] at hv
      rw [← hv] at y1
      obtain ⟨z, hz, y2⟩ := Option.bind_eq_some_iff.1 y1
      have p1 : f'.picks = f.picks ∧ f'.named = f.named ∧ f'.asked = f.asked ∧ f'.coin = f.coin ∧ f'.positions = f.positions := by
        rw [a1.eq]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      have e1' : Ends c'.group.profile r' f' := by rw [eg, a1.eq]; exact { e1 with }
      step with open_spec W m1.1 n1.room (by omega) S (eg ▸ hS) μ l1 e1' (by rw [p1.1]; omega) (by rw [p1.1, p1.2.1, p1.2.2.1]; exact hp')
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
    · have : coordinator.waits found = ok false := by
        rcases found with (_ | a) | a
        · exact absurd rfl ne
        · rfl
        · rfl
      simp only [Coordinator.open_all_loop.body, ek, bind_tc_ok, this, Bool.false_eq_true, if_false, spec_ok]
      exact ⟨_, rfl, .inr ⟨ne, rest⟩⟩
  · rintro it it' ⟨c', r', found⟩ ek hI
    simp only [Coordinator.open_all_loop.body, ek, bind_tc_ok, spec_ok]
    refine ⟨_, rfl, ?_⟩
    rcases hI with ⟨b', f', rfl, ⟨m1, n1, rest⟩, o1, y1⟩ | ⟨-, q, rest⟩
    · rw [Nat.sub_self, Board.opensAll] at y1
      obtain rfl := Option.some.inj y1
      refine ⟨⟨m1, ⟨n1.eq, n1.room.mono (by omega)⟩, rest⟩, ?_⟩
      rintro _ ⟨⟩
      simpa using o1
    · exact ⟨q, fun z hz => by rw [if_pos (rest z hz).1]; exact (rest z hz).2⟩

end Refine.Frazil.Desk.Proof
