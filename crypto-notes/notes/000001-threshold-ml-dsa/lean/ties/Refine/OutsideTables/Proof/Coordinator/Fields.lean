import Refine.OutsideTables.Proof.Coordinator.Base
import Refine.Frazil.Proof.Coordinator.Fields
/-! # A new coordinator, schedules, enrolments and the usual batch -/
noncomputable section
namespace Refine.OutsideTables.Desk.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust outside_tables Refine.SeedEngine Refine.OutsideTables.Proof Classical
open outside_tables.profile (Profile)
open outside_tables.order (Order)
open outside_tables.key (Record)
open outside_tables.forms (Both)
open outside_tables.coordinator (Coordinator Schedule)
open seed_engine (Abort)
open Common (Bytes)
open Refine.SeedEngine.Large (P Fp)
open Refine.Frazil (Chosen IsChosen residues ceilDiv chunk)
open Refine.SeedEngine.Proof
open Refine.Frazil.Desk (shownBytes batchName)
variable {c c' : Coordinator} {b b' : Board} {p : Profile}

theorem try_simp {α β : Type} (x : core.result.Result α Abort) (f : α → Result β) (g : Abort → Result β) (Q : β → Prop) :
    (match x with | .Ok a => f a | .Err e => g e) ⦃ Q ⦄ ↔ match x with | .Ok a => f a ⦃ Q ⦄ | .Err e => g e ⦃ Q ⦄ := by cases x <;> rfl
theorem empty_pool (S : U64) (k key) (h : HasKey k key) : IsPool ⟨S, k, Array.make 3#usize [.new _, .new _, .new _], .new _⟩ ⟨S.val, key, [], [], [], []⟩ :=
  ⟨rfl, h, by simp [items, Array.make], by simp⟩
theorem reschedule_eq (c : Coordinator) (s : Schedule) :
    Coordinator.reschedule c s = ok (if Suits s then (.Ok (), { c with schedule := s }) else (.Err .Order, c)) := by
  unfold Coordinator.reschedule Suits
  simp only [profile.LONGEST, UScalar.eq_equiv, UScalar.lt_equiv, gt_iff_lt, UScalar.ofNatCore_val_eq]
  split_ifs <;> first | rfl | omega
theorem reschedule_spec (h : At c b) (s : Schedule) :
    Coordinator.reschedule c s ⦃ Gave id c (if Suits s then (.ok (), { b with schedule := s }) else (.error .Order, b)) ⦄ := by
  rw [reschedule_eq, spec_ok]
  split
  · exact ⟨rfl, ⟨h.fixed, ⟨rfl, h.plain.2⟩, h.pools, h.batches, h.run, { h.fit with plain := ⟨‹_›, h.fit.plain.2⟩ }⟩, Same.refl c⟩
  · exact ⟨rfl, moved_refl h⟩
theorem works (h : At c b) (w : Option (Order × Digest × seed_engine.relay.Relay)) (hw : ∀ x ∈ w, Fits c.record.profile x.1) :
    Moved c { c with work := w } { b with work := w.map fun w => (w.1, bytes w.2.1.val, w.2.2) } :=
  have ⟨p1, p2, p3, _, p5⟩ := h.plain
  ⟨⟨h.fixed, ⟨p1, p2, p3, rfl, p5⟩, h.pools, h.batches, h.run, { h.fit with plain := ⟨h.fit.plain.1, h.fit.plain.2.1, h.fit.plain.2.2.1, fun x hx => by
    obtain ⟨y, hy, rfl⟩ := Option.mem_map.1 hx; exact hw y hy⟩ }⟩, Same.refl c⟩
theorem discard_spec (h : At c b) : Coordinator.discard c ⦃ (Moved c · b.discard) ⦄ := by
  have l := h.pools.length_eq
  unfold Coordinator.discard Coordinator.discard_loop
  refine spec_bind (Pₘ := fun v : alloc.vec.Vec coordinator.Pool => List.Forall₂ IsPool v.val b.discard.pools) ?_ fun v hv => ?_
  · refine index_loop _ (fun k (v : alloc.vec.Vec coordinator.Pool) => List.Forall₂ IsPool v.val
      (b.pools.mapIdx fun j x => if j < k then ⟨x.S, x.key, [], [], [], []⟩ else x)) _ _ _ _ (by simp)
      (by simpa [Frazil.Desk.Proof.mapIdx_id] using h.pools) ?_ ?_
    · intro k it it' v hk e hv
      have hk : k.val < b.pools.length := by simpa [l] using hk
      obtain ⟨lt, hx⟩ := forall₂_at hv (i := k.val) (y := b.pools[k.val]) (by simp [hk])
      simp only [Coordinator.discard_loop.body, e, bind_tc_ok]
      step as ⟨x, back, ex, hb⟩
      subst hb
      step as ⟨y, back', ey, hb⟩
      subst hb
      refine ⟨_, rfl, ?_⟩
      simp only [alloc.vec.Vec.set_val_eq, List.set_set, List.getElem_set_self] at ey ⊢
      have := forall₂_set hv (i := k.val) (x := { y with owed := .new _ }) (y := b.pools[k.val]) (f := fun x => ⟨x.S, x.key, [], [], [], []⟩) (by simp [hk])
        (by rw [ey, ex]; exact ⟨hx.1, hx.2.1, by simp [items, Array.make], by simp⟩)
      convert this using 1
      refine List.ext_getElem (by simp) fun j h1 h2 => ?_
      simp only [List.getElem_mapIdx, List.getElem_modify]
      split_ifs <;> first | rfl | omega
    · intro it it' v e hv
      simp only [Coordinator.discard_loop.body, e, bind_tc_ok]
      refine ⟨_, rfl, ?_⟩
      convert hv using 1
      refine List.ext_getElem (by simp [Board.discard]) fun j h1 h2 => ?_
      simp only [Board.discard, List.getElem_map, List.getElem_mapIdx]
      rw [if_pos (by simpa [l] using h2)]
  have ⟨p1, p2, p3, p4, _⟩ := h.plain
  exact (spec_ok _).2 ⟨⟨h.fixed, ⟨p1, p2, p3, p4, rfl⟩, hv, by simp [Board.discard], .none, discard_fit h.fit⟩, Same.refl c⟩
theorem sat_sub_spec (a c : Usize) : lift (core.num.Usize.saturating_sub a c) ⦃ r => r.val = a.val - c.val ⦄ := by
  simp only [lift, spec_ok, core.num.Usize.saturating_sub, UScalar.saturating_sub]
  rw [usize_mk_val _ (by have := a.hBounds; scalar_tac)]; omega
theorem most_at (i : Usize) (h : i.val < 3) :
    Array.index_usize frazil.items.MOST i ⦃ r => r.val = [128, 512, 128][i.val]! ⦄ := by
  have : frazil.items.MOST.val.map (·.val) = [128, 512, 128] := by simp [frazil.items.MOST, Array.make]
  step as ⟨r, hr⟩
  rw [← this, hr, getElem!_pos _ _ (by simpa using h), List.getElem_map]
theorem ceil_eq (a d : ℕ) (h : 0 < d) : (a + d - 1) / d = ceilDiv a d := by unfold ceilDiv; rfl
theorem order_spec (W : Words64) (h : At c b) (s : Small b) (S : U64) (attempts : Usize) (short : Bool) :
    Coordinator.order c S attempts short ⦃ r => match ((b.poolOf S.val).bind (b.pools[·]?)).filter fun _ => attempts.val ≤ 128 with
      | none => r = .Err .Order
      | some x => ∃ o, r = .Ok o ∧ nats o.counts.val = b.usual c.record x attempts.val ∧ o.short = short ∧ o.turn.val = b.turn ∧ o.signers = S ∧
          (Fits c.record.profile o ∨ count o 0 + count o 1 = 0) ⦄ := by
  have := umax W
  have hp := h.core.row
  have z := sizes hp
  obtain ⟨s1, s2, s3, s4⟩ := h.fit.plain.1
  rw [h.plain.1] at s1 s2 s3 s4
  unfold Coordinator.order
  refine spec_bind (pool_spec h.core h.fit.pools.1 S) fun r hr => ?_
  rcases e : b.poolOf S.val with _ | i <;> rw [e] at hr
  · subst hr; simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
  obtain ⟨j, rfl, rfl⟩ := hr
  obtain ⟨x, hx, hS⟩ := poolOf_some e
  obtain ⟨lt, px⟩ := forall₂_at h.pools hx
  obtain ⟨fa, fk, fc, ef, la, lk, lc⟩ := IsPool.free px
  obtain ⟨-, m1, m2, m3⟩ := s.2.2.2 x (List.mem_of_getElem? hx)
  have la : fa.val.length = x.attempts.length := by simp [← la, items]
  have lk : fk.val.length = x.kits.length := by simp [← lk, items]
  have lc : fc.val.length = x.coins.length := by simp [← lc, items]
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, Option.bind_some, show b.pools[j.val]? = some x from hx]
  step as ⟨y, hy⟩
  step with slots_spec W hp as ⟨κ, hκ⟩
  step with most_at as ⟨m, hm⟩
  have hm : m.val = 128 := hm
  split
  · rw [spec_ok, Option.filter_some, if_neg (by simp; scalar_tac)]
  have ha : attempts.val ≤ 128 := by scalar_tac
  simp only [Option.filter_some, ha, decide_true, if_true]
  step as ⟨v, hv⟩
  have ev : v = fa := by simp [hv, hy, ef]
  subst ev
  step as ⟨i2, h2⟩
  step as ⟨i3, h3⟩
  step with sat_sub_spec as ⟨used, hu⟩
  refine spec_bind (Pₘ := fun r : Usize => r.val = if c.schedule.width.val = 0 then 72 else 18 + 15 * c.schedule.width.val) ?_ fun f hf => ?_
  · split
    · rename_i z; rw [spec_ok, if_pos (show c.schedule.width.val = 0 from congrArg UScalar.val z)]; rfl
    · rename_i z; step as ⟨a, ha⟩; step as ⟨d, hd⟩
      rw [if_neg (show ¬ c.schedule.width.val = 0 from fun e => z (UScalar.eq_of_val_eq e)), hd, ha]
  have uf : used.val * f.val ≤ 2 ^ 33 * 258 := Nat.mul_le_mul (by simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length] at h2; omega) (by split at hf <;> omega)
  step as ⟨i5, h5⟩
  step as ⟨i6, h6⟩
  step as ⟨kits, hk⟩
  step as ⟨v1, hv1⟩
  have ev : v1 = fk := by simp [hv1, hy, ef]
  subst ev
  step with sat_sub_spec as ⟨i8, h8⟩
  step as ⟨i9, h9⟩
  have : i9.val * κ.val ≤ i8.val + κ.val := by rw [h9]; exact (Nat.div_mul_le_self ..).trans (by omega)
  have : i9.val * κ.val ≤ Usize.max := by omega
  step as ⟨i10, h10⟩
  step with most_at as ⟨m1, hm1⟩
  have hm1 : m1.val = 512 := hm1
  step as ⟨i12, h12⟩
  have : i12.val * κ.val ≤ 512 := by rw [h12, hm1]; exact Nat.div_mul_le_self ..
  have : i12.val * κ.val ≤ Usize.max := by omega
  step as ⟨i13, h13⟩
  step as ⟨k1, hk1⟩
  replace hk1 : k1.val = min i10.val i13.val := by rw [hk1]; simp
  have : used.val * 5 ≤ Usize.max := by simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length] at h2; omega
  step as ⟨i14, h14⟩
  step as ⟨i15, h15⟩
  step as ⟨v2, hv2⟩
  have ev : v2 = fc := by simp [hv2, hy, ef]
  subst ev
  step with sat_sub_spec as ⟨i17, h17⟩
  step with most_at as ⟨m2, hm2⟩
  have hm2 : m2.val = 128 := hm2
  step as ⟨k2, hk2⟩
  replace hk2 : k2.val = min i17.val m2.val := by rw [hk2]; simp
  have cs : nats [attempts, k1, k2] = b.usual c.record x attempts.val := by
    simp only [nats, List.map_cons, List.map_nil, Board.usual, h.plain.1, hk1, hk2, h10, h13, h9, h12, h8, hk, h6, h5, hf, hu, h3, h2, h17, h15, h14,
      hm1, hm2, hκ, alloc.vec.Vec.len_val, alloc.vec.Vec.length, la, lk, lc, ceilDiv]
  refine ⟨_, rfl, cs, rfl, h.plain.2.2.1.symm, rfl, ?_⟩
  have c0 : ∀ i, count ⟨Array.make 3#usize [attempts, k1, k2], short, c.turn, S⟩ i = [attempts.val, k1.val, k2.val][i]! := fun _ => rfl
  by_cases z0 : attempts.val + k1.val = 0
  · exact .inr z0
  refine .inl ⟨ha, ?_, ?_, Nat.pos_of_ne_zero z0, ?_, h.plain.2.2.1 ▸ h.fit.plain.2.1, hS ▸ (h.fit.pools.2 x (List.mem_of_getElem? hx)).1⟩
  · show k1.val ≤ 512; omega
  · show k2.val ≤ 128; omega
  · show slots _ ∣ k1.val
    rw [hk1, h10, h13, ← hκ]
    rcases min_choice (i9.val * κ.val) (i12.val * κ.val) with e | e <;> rw [e] <;> exact Dvd.intro_left _ rfl

variable [X : Ext]
theorem new_spec {aes} (hX : Standard X aes) (g : Record) (t s) (hg : FitRecord g) : Coordinator.new g t s ⦃ r => match r with
    | .Ok c => At c { schedule := s } ∧ c.record = g ∧ c.terms = t
    | .Err e => e = .Order ∧ ¬ (Frazil.Serves t g.profile.inner ∧ Suits s) ⦄ := by
  have hs := hg.group.1.mono hg.group.1.row.served
  unfold Coordinator.new frazil.key.Group.impl.pk
  rw [bind_tc_ok]
  step with Mldsa.public_expand_spec as ⟨o, ho1, ho2⟩
  have some : o.isSome := by
    rw [ho1]
    refine ⟨by simp [hs.pk.1]; rfl, ?_⟩
    have := hs.matrix.1
    simp only [Frazil.rho] at this
    simp [Fips204.pkDecode, Fips204.part, Mldsa.par, this]
  obtain ⟨v, rfl⟩ := Option.isSome_iff_exists.1 some
  obtain ⟨vs, vp⟩ := ho2 v rfl
  simp only
  step with profile_fits_spec hX.words as ⟨b1, hb1⟩
  split
  swap
  · exact (spec_ok _).2 ⟨rfl, fun h => ‹¬ _› (hb1.2 h.1)⟩
  have c1 := hb1.1 ‹_›
  obtain ⟨_, e, rfl⟩ := spec_imp_exists (Frazil.Proof.group_clone_spec g.group)
  simp only [key.Record.Insts.CoreCloneClone.clone, profile.Profile.Insts.CoreCloneClone.clone, e, array_clone, bind_tc_ok]
  step with Frazil.Proof.offsets_spec hX g.group hs as ⟨ot, hot⟩
  refine spec_bind (Pₘ := fun r => tally r = ⟨0, 0, 0, 0, [0, 0, 0]⟩) ?_ fun cn hcn => ?_
  · unfold coordinator.Counts.Insts.CoreDefaultDefault.default
    simp [core.default.DefaultArray.default, tally, nats, core.default.DefaultU64.default, Array.repeat]
    rfl
  rw [reschedule_eq, bind_tc_ok]
  split <;> simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, uncurry_apply_pair,
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame.from, spec_ok]
  · rename_i c2
    have := sizes hg.row
    exact ⟨⟨⟨hg, c1, hot, vs, by simpa using vp⟩, ⟨rfl, hcn.symm, rfl, rfl, rfl⟩, .nil, .nil, .none,
      ⟨c2, by show 0 < g.profile.m.val; omega, rfl, (fun _ h => nomatch h)⟩, by simp, by simp, by simp [Board.unspent], (fun _ h => nomatch h), (fun _ h => nomatch h)⟩,
      trivial, trivial⟩
  · rename_i c2
    exact ⟨trivial, fun h => c2 h.2⟩
theorem enrolled_spec {aes} (hX : Standard X aes) (h : At c b) (s : Small b) (S : U64) (m : Messages) :
    Coordinator.enrolled c S m ⦃ Gave id c (b.enrolled c.record S.val (owned m.val)) ⦄ := by
  have := umax hX.words
  have hp := h.core.row
  unfold Coordinator.enrolled Board.enrolled
  step with admits_spec hX.words hp S as ⟨a, ha⟩
  split
  swap
  · rw [if_pos (.inl (mt ha.2 ‹_›))]; exact (spec_ok _).2 ⟨rfl, moved_refl h⟩
  refine spec_bind (pool_spec h.core h.fit.pools.1 S) fun r hr => ?_
  rcases e : b.poolOf S.val with _ | i <;> rw [e] at hr
  swap
  · obtain ⟨j, rfl, -⟩ := hr
    rw [if_pos (.inr (by simp))]
    simpa [core.result.Result.is_ok] using ⟨rfl, moved_refl h⟩
  subst hr
  rw [if_neg (by simpa using ha.1 ‹_›)]
  simp only [core.result.Result.is_ok, bind_tc_ok, Bool.false_eq_true, if_false]
  refine spec_bind ((adds_holds X aes hX _ m hp).1 S) fun r hr => ?_
  rcases r with k | k <;> rcases e' : enrolSums c.record.profile S.val (owned m.val) with y | y <;> rw [e'] at hr <;> simp only [Matches] at hr <;>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame.from]
  · have := s.2.1; have := h.pools.length_eq
    step as ⟨v, hv⟩
    exact ⟨rfl, ⟨h.fixed, h.plain, hv ▸ forall₂_push h.pools (empty_pool S k y hr), h.batches, h.run, enrolled_fit h.fit (ha.1 ‹_›) e⟩, Same.refl c⟩
  · exact (spec_ok _).2 ⟨hr, moved_refl h⟩

theorem fields : Fields := fun aes hX => ⟨fun g t s hg => new_spec hX g t s hg, fun c b h => ⟨by rw [h.plain.1]; rfl, reschedule_spec h,
  (spec_ok _).2 (works h none fun _ h => nomatch h), discard_spec h, fun s S a short => order_spec hX.words h s S a short⟩⟩

end Refine.OutsideTables.Desk.Proof
