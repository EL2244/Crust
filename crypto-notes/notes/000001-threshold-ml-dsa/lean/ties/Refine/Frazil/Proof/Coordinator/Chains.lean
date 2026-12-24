import Refine.Frazil.Proof.Coordinator.Sums
import Refine.Frazil.Proof.Coordinator.Keepers
/-! # The parts of an answer, and the chains -/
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

/-- The chains of a list as bytes. -/
abbrev chs (r : coordinator.Run) : List Bytes := r.chains.val.map (bytes ·.val)
/-- The value holds the parts of the answers to the last Step. -/
structure IsParts (p : Profile) (f : Live) (x : coordinator.Parts) : Prop where
  bodies : x.bodies.val = f.bodies p
  masks : x.masks.val = f.masks p
  keys : x.keys.val = f.keys p
  keepers : x.keepers.val = f.keepers p
  first : x.first.val = f.bodiesFrom p
omit X in
theorem parts_le {p : Profile} {f : Live} (h : FitLive p f) : f.bodies p ≤ 16 ∧ f.masks p ≤ 16 ∧ f.keys p ≤ p.t.val ∧
    f.keepers p ≤ late p + 1 ∧ f.opened + f.bodies p ≤ f.named + f.asked := by
  have := h.order
  unfold Live.masks Live.keys Live.keepers Live.bodies
  by_cases c : Three p <;> simp only [c, if_true, if_false, true_and, false_and, not_true, not_false_iff, forall_true_left] at * <;>
    refine ⟨by omega, by omega, by split_ifs <;> omega, by first | omega | (split_ifs <;> omega), by omega⟩
omit X in
theorem bodyBytes_le {p : Profile} (hp : Served p) : termsBytes p ≤ 1900 ∧ bodyBytes p ≤ 3800 := by
  have := hp.sizes; have := hp.bundles_le; have := late_le hp
  unfold bodyBytes termsBytes; split_ifs <;> omega

theorem parts_spec {p r f} (hp : Served p) (hr : IsLive r f) (h : Three p → f.opened ≤ f.named) : coordinator.Run.parts r p ⦃ IsParts p f ⦄ := by
  obtain ⟨-, -, -, -, -, -, e1, e2, e3⟩ := hr.fields
  have := hp.sizes; have hb := Large.bytesSix_val
  have k3 : f.keys p ≤ p.t.val := by unfold Live.keys; split <;> omega
  have k4 : f.keepers p ≤ late p + 1 := by unfold Live.keepers; split <;> omega
  unfold coordinator.Run.parts
  have := late_le hp; have lw := lateWord_val p
  simp only [late_run, bind_tc_ok]
  step with three_spec p as ⟨t, ht⟩
  refine spec_bind (?_ : _ ⦃ (fun x : Usize × Usize => x.1.val = f.bodies p ∧ x.2.val = f.masks p) ⦄) ?_
  · unfold Live.masks Live.bodies
    split
    · have := h (ht.1 ‹_›)
      step as ⟨i, hi⟩
      rw [if_pos (ht.1 ‹_›), if_pos (ht.1 ‹_›)]; omega
    · rw [if_neg (mt ht.2 ‹_›), if_neg (mt ht.2 ‹_›), spec_ok]; exact ⟨e2, rfl⟩
  rintro ⟨bodies, masks⟩ ⟨b1, b2⟩
  dsimp only at b1 b2 ⊢
  refine spec_bind (?_ : _ ⦃ (fun x : Bool => (x = true ↔ f.opened = 0 ∧ 0 < f.bodies p)) ⦄) ?_
  · split <;> rw [spec_ok] <;> scalar_tac
  intro u hu
  step as ⟨i, hi⟩
  have ik : p.t.val * i.val = f.keys p := by
    unfold Live.keys; rw [hi]; cases u
    · rw [if_neg (by simpa using hu)]; rfl
    · rw [if_pos (hu.1 rfl)]; simp
  step as ⟨keys, hkeys⟩
  step as ⟨i1, hi1⟩
  refine spec_bind (?_ : _ ⦃ (fun x : Bool => (x = true ↔ Three p ∧ 0 < f.bodies p)) ⦄) ?_
  · split <;> rw [spec_ok]
    · have := ht.1 ‹_›; simp only [this, true_and]; scalar_tac
    · have := mt ht.2 ‹_›; simp [this]
  intro v hv
  step as ⟨i2, hi2⟩
  have jk : i1.val * i2.val = f.keepers p := by
    unfold Live.keepers; rw [hi2, hi1, lw]; cases v
    · rw [if_neg (by simpa using hv)]; rfl
    · rw [if_pos (hv.1 rfl)]; simp
  step as ⟨keepers, hkeepers⟩
  step as ⟨i3, hi3⟩
  step as ⟨i4, hi4⟩
  step as ⟨i5, hi5⟩
  exact ⟨b1, b2, by dsimp only; omega, by dsimp only; omega, by unfold Live.bodiesFrom; dsimp only; rw [hi5, hi3, hi4, hb, hkeys, hkeepers, ik, jk]⟩

omit X in
theorem cuts_eq {r f} (hr : IsLive r f) : coordinator.levers.Run.cuts r = ok (decide f.Cuts) := by
  have e : bytes r.shown.val = f.shown := hr.fields.2.2.2.2.1
  unfold coordinator.levers.Run.cuts Live.Cuts
  rw [← hr.cut.1, ← e]
  cases r.index <;> by_cases z : r.shown.val = [] <;> simp [alloc.vec.Vec.is_empty, bytes, z]
theorem bytes_of_spec (W : Words64) {p r f} (hp : Served p) (hr : IsLive r f) (h : FitLive p f) (c : ¬ f.Cuts) :
    coordinator.Run.bytes r p ⦃ n => n.val = f.answerBytes p ⦄ := by
  have e : bytes r.shown.val = f.shown := hr.fields.2.2.2.2.1
  have := parts_le h; have := bodyBytes_le hp; have := hp.sizes; have := late_le hp
  unfold coordinator.Run.bytes Live.answerBytes Live.masksFrom
  have hl := hp
  simp only [cuts_eq hr, c, bind_tc_ok, decide_false, Bool.false_eq_true, if_false]
  step with parts_spec hp hr (fun _ => h.order.1) as ⟨x, hx⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := hx
  step as ⟨b, hb⟩
  have hf : f.bodiesFrom p ≤ 32 * 25 + 37 * 11 := by unfold Live.bodiesFrom; omega
  split
  · rw [if_pos (by rw [← e, List.isEmpty_iff.1 (hb.symm.trans ‹b = true›)]; rfl)]; simp
  · rw [if_neg (by rw [← e]; exact fun k => ‹¬ _› (hb ▸ List.isEmpty_iff.2 (List.map_eq_nil_iff.1 k)))]
    step as ⟨i, hi⟩
    have : i.val * x.bodies.val ≤ 3800 * 16 := Nat.mul_le_mul (by omega) (by omega)
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    step with wide_bytes_spec x.masks 49#usize (by scalar_tac) as ⟨i3, hi3⟩
    step as ⟨i4, hi4⟩
    rw [hi4, hi2, hi1, hi, hi3, h1, h2, h5]

theorem start_spec (W : Words64) (r : coordinator.Run) (all : Slice Usize) (m : Messages) (count : Usize) (w : U64)
    (ha : count.val ≤ all.val.length) (hm : ∀ x ∈ m.val, 32 * count.val ≤ x.val.length) (hc : r.chains.val.length + count.val ≤ 2 ^ 20) :
    coordinator.Run.start r all m count w ⦃ r' => Rechained r r' ∧ chs r' = chs r ++
      (List.range count.val).map fun l => chainStart (bytes (if r.sealed.2 then r.d else r.first).val) (nats all.val)[l]! (xorAt (owned m.val) (32 * l) 32) ⦄ := by
  unfold coordinator.Run.start coordinator.Run.start_loop
  refine index_loop _ (fun k s => Rechained r s ∧ chs s = chs r ++
      (List.range k).map fun l => chainStart (bytes (if r.sealed.2 then r.d else r.first).val) (nats all.val)[l]! (xorAt (owned m.val) (32 * l) 32)) _ _ _ _ (by simp) ⟨⟨rfl⟩, by simp⟩ ?_ ?_
  · rintro i it it' s hi e ⟨h1, h2⟩
    have hl : s.chains.val.length = r.chains.val.length + i.val := by simpa using congrArg List.length h2
    simp only [coordinator.Run.start_loop.body, e, bind_tc_ok, holds_eq]
    step as ⟨a, ha'⟩
    step as ⟨b, hb⟩
    step as ⟨c, hc'⟩
    have c32 : c.val = 32 := by scalar_tac
    step with xor_at_spec m a c (fun x hx => by have := hm x hx; omega) as ⟨k, hk, _⟩
    have hf : s.first = r.first ∧ s.d = r.d ∧ s.sealed = r.sealed := by rw [h1.eq]; exact ⟨rfl, rfl, rfl⟩
    have one (y : Digest) (ey : y = if r.sealed.2 then r.d else r.first) : (do
        let i3 ← Slice.index_usize all i
        let a ← view.chain y i3 k.deref
        let v ← alloc.vec.Vec.push s.chains a
        ok (ControlFlow.cont (it', { s with chains := v }) : ControlFlow _ coordinator.Run)) ⦃ x => ∃ s', x = .cont (it', s') ∧ Rechained r s' ∧
          chs s' = chs r ++ (List.range (i.val + 1)).map fun l =>
            chainStart (bytes (if r.sealed.2 then r.d else r.first).val) (nats all.val)[l]! (xorAt (owned m.val) (32 * l) 32) ⦄ := by
      step as ⟨j, hj⟩
      step as ⟨d, hd⟩
      step as ⟨v, hv⟩
      refine ⟨_, rfl, h1.next _, ?_⟩
      simp only [chs] at h2 ⊢
      rw [hv, List.map_append, h2, List.range_succ, List.map_append, List.append_assoc]
      simp only [List.map_cons, List.map_nil, hd, ey]
      rw [deref_val, show bytes k.val = _ from hk, ha', c32, hj]
      simp [nats, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (show i.val < all.val.length by omega)]
    show (if s.sealed.2 = true then _ else _ : Result _) ⦃ _ ⦄
    split
    · exact one s.d (by rw [hf.2.1, ← hf.2.2, if_pos ‹_›])
    · exact one s.first (by rw [hf.1, ← hf.2.2, if_neg ‹_›])
  · rintro it it' s e h
    simp only [coordinator.Run.start_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, h⟩

/-- A keeper's key: the sum of the 37 bytes at place i of each message, if all of them decode. -/
abbrev keeperAt (m : List Bytes) (i : ℕ) : Option Bytes := ((cutAt m i 37).mapM (Large.unpackP 6)).map fun l => Large.sixBytes (l.map Large.sixFrom).sum
theorem keeper_spec (W : Words64) (r : coordinator.Run) (m : Messages) (g i : Usize) (w : U64) (hg : g.val < r.chains.val.length)
    (hm : ∀ x ∈ m.val, i.val + 37 ≤ x.val.length) :
    coordinator.Run.keeper r m g i w ⦃ b r' => Rechained r r' ∧ (b = true ↔ (keeperAt (owned m.val) i.val).isSome) ∧
      chs r' = (chs r).modify g.val fun ch => (keeperAt (owned m.val) i.val).elim ch (chainKept ch) ⦄ := by
  unfold coordinator.Run.keeper
  step with keeper_key_spec W m i hm as ⟨x, hx⟩
  unfold keeperAt
  rcases e : (cutAt (owned m.val) i.val 37).mapM (Large.unpackP 6) with _ | l <;> rw [e] at hx <;> rcases x with s | a <;>
    simp only [Option.map, orElse, Matches] at hx
  · exact (spec_ok _).2 ⟨⟨rfl⟩, by simp, (List.modify_id ..).symm⟩
  · step as ⟨k⟩
    simp only [holds_eq, bind_tc_ok, if_true]
    step with Large.encodeSix_spec W s (.new U8) (by simp) hx.1 as ⟨v, hv⟩
    step as ⟨a, ha⟩
    step as ⟨d, hd⟩
    step as ⟨y, back, hy, hb⟩
    refine ⟨⟨rfl⟩, by simp, ?_⟩
    simp only [chs, hb, alloc.vec.Vec.set_val_eq, List.map_set, hd, Option.map, Option.elim]
    rw [deref_val, hv, hx.2, ha]
    refine List.ext_getElem (by simp) fun n h1 h2 => ?_
    simp only [List.getElem_set, List.getElem_modify, List.getElem_map]
    split_ifs with c
    · subst c; simp [bytes]
    · rfl

theorem keepers_spec (W : Words64) (r : coordinator.Run) (m : Messages) (x : coordinator.Parts) (w : U64) (hg : x.keepers.val ≤ r.chains.val.length)
    (hm : ∀ y ∈ m.val, 32 * x.keys.val + 37 * x.keepers.val ≤ y.val.length) (hk : x.keys.val ≤ 32) (hk' : x.keepers.val ≤ 32) :
    coordinator.Run.keepers r m x w ⦃ b r' => Rechained r r' ∧
      (b = true ↔ (keeperKeys (owned m.val) (32 * x.keys.val) x.keepers.val).isSome) ∧
      ∀ keys ∈ keeperKeys (owned m.val) (32 * x.keys.val) x.keepers.val, chs r' = (chs r).mapIdx fun j ch => keys[j]?.elim ch (chainKept ch) ⦄ := by
  unfold coordinator.Run.keepers coordinator.Run.keepers_loop
  have hb := Large.bytesSix_val
  set key := fun g => keeperAt (owned m.val) (32 * x.keys.val + 37 * g) with hkey
  refine index_loop _ (fun k s => Rechained r s.1 ∧ (s.2 = true ↔ ∀ g < k, (key g).isSome) ∧
      chs s.1 = (chs r).mapIdx fun j ch => if j < k then (key j).elim ch (chainKept ch) else ch) _ _ _ (r, true) (by simp)
      ⟨⟨rfl⟩, by simp, by simp [mapIdx_id]⟩ ?_ ?_
  · rintro i it it' ⟨s, good⟩ hi e ⟨h1, h2, h3⟩
    have hi : i.val < x.keepers.val := hi
    have hl : s.chains.val.length = r.chains.val.length := by simpa using congrArg List.length h3
    simp only [coordinator.Run.keepers_loop.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨b, hb'⟩
    step as ⟨c, hc⟩
    have ec : c.val = 32 * x.keys.val + 37 * i.val := by rw [hc, ha, hb', hb]
    step with keeper_spec W s m i c w (by omega) (fun y hy => by have := hm y hy; omega) as ⟨t, s', k1, k2, k3⟩
    rw [ec] at k2 k3
    refine ⟨_, rfl, h1.trans k1, ?_, ?_⟩
    · simp only [Bool.and_eq_true, k2] at h2 ⊢
      rw [h2, Nat.forall_lt_succ_right]
    · dsimp only at h3 ⊢
      rw [k3, h3]
      refine List.ext_getElem (by simp) fun n h1 h2 => ?_
      simp only [List.getElem_modify, List.getElem_mapIdx]
      split_ifs <;> first | rfl | omega | (subst_vars; rfl)
  · rintro it it' ⟨s, good⟩ e ⟨h1, h2, h3⟩
    simp only [coordinator.Run.keepers_loop.body, e, bind_tc_ok]
    refine ⟨_, rfl, h1, ?_, fun keys hk => ?_⟩
    · rw [h2]; exact (mapM_range_isSome key _).symm
    · dsimp only at h3; rw [h3]
      refine List.ext_getElem (by simp) fun n h1 h2 => ?_
      simp only [List.getElem_mapIdx]
      rw [mapM_range_get hk n]
      split_ifs <;> rfl

theorem unwrap_spec (r : coordinator.Run) (i : Usize) (m : Messages) (h : m.val.length = r.chains.val.length) :
    coordinator.Run.unwrap r i m ⦃ v => owned v.val = List.zipWith (wrapped (bytes r.d.val) i.val) (chs r) (owned m.val) ∧
      v.val.map (·.val.length) = m.val.map (·.val.length) ⦄ := by
  unfold coordinator.Run.unwrap coordinator.Run.unwrap_loop
  refine spec_mono (each_loop _ (fun j y => wrapped (bytes r.d.val) i.val (chs r)[j]! y) m ?_ ?_) fun v hv => ⟨?_, hv.2⟩
  · intro j it it' s hj hl e
    simp only [coordinator.Run.unwrap_loop.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨v, back, hv, hb⟩
    simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok]
    step as ⟨y, hy, hy'⟩
    refine ⟨_, by rw [hb], ?_, ?_⟩
    · refine hy.trans ?_
      rw [getElem!_pos _ _ (by simp; omega), List.getElem_map, ha, hv]; rfl
    · rw [← hv]; exact hy'
  · intro it it' s e
    simp [coordinator.Run.unwrap_loop.body, e]
  · rw [hv.1]
    refine List.ext_getElem (by simp [owned, h]) fun n h1 h2 => ?_
    simp only [List.getElem_mapIdx, List.getElem_zipWith]
    rw [getElem!_pos]

theorem unlock_spec (W : Words64) {p r f} (he : Ends p r f) (hd : bytes r.d.val = f.d) (i : Usize) (hi : i.val < f.positions.length) (all : Slice Usize)
    (keys m : Messages) (h : m.val.length = all.val.length) (h' : m.val.length = keys.val.length) (hk : ∀ k ∈ keys.val, k.val.length ≤ 64) :
    coordinator.Run.unlock r i all keys m ⦃ v => owned v.val =
      ((nats all.val).zip ((owned keys.val).zip (owned m.val))).map (fun y => f.unlocked p i.val y.1 y.2.1 y.2.2) ∧
      v.val.map (·.val.length) = m.val.map (·.val.length) ⦄ := by
  have lp : r.positions.val.length = f.positions.length := by rw [← he.positions]; simp [pairs]
  unfold coordinator.Run.unlock coordinator.Run.unlock_loop
  refine spec_mono (each_loop _ (fun j y => f.unlocked p i.val (nats all.val)[j]! (owned keys.val)[j]! y) m ?_ ?_) fun v hv => ⟨?_, hv.2⟩
  · intro j it it' s hj hl e
    simp only [coordinator.Run.unlock_loop.body, e, bind_tc_ok, he.form.1, uncurry_apply_pair]
    step as ⟨n, kit, hn⟩
    have en : ident kit = f.positions[i.val]!.2 := by
      rw [← he.positions, getElem!_pos _ _ (by simp [pairs]; omega)]; simp only [pairs, List.getElem_map, ← hn]
    step as ⟨a, ha⟩
    step as ⟨k, hk'⟩
    step as ⟨v, back, hv, hb⟩
    simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok]
    step with ((digests_holds W).2.2.2.2.2 r.d r.d i a k.deref v.slice).2.2.2.2.2.2.2.1 (decide (Guarded p)) kit
      (by have := hk k (hk' ▸ List.getElem_mem _); rw [deref_val]; omega) as ⟨y, hy⟩
    refine ⟨_, by rw [hb], ?_, ?_⟩
    · refine hy.trans ?_
      rw [getElem!_pos (nats all.val) _ (by simp [nats]; omega), getElem!_pos (owned keys.val) _ (by simp [owned]; omega), ha, hv, hk', en, hd]
      simp only [nats, owned, List.getElem_map, deref_val, decide_eq_true_eq]; rfl
    · rw [← hv]; simpa [locked, under, xorBytes, Refine.Mldsa.read, bytes] using congrArg List.length hy
  · intro it it' s e
    simp [coordinator.Run.unlock_loop.body, e]
  · rw [hv.1]
    refine List.ext_getElem (by simp [owned, nats]; omega) fun n h1 h2 => ?_
    simp only [List.getElem_mapIdx, List.getElem_map, List.getElem_zip]
    rw [getElem!_pos, getElem!_pos]

theorem reject_spec (r : coordinator.Run) (keys : Messages) (w : U64) (h : keys.val.length = r.chains.val.length) :
    coordinator.Run.reject r keys w ⦃ r' => Rechained r r' ∧ chs r' = List.zipWith chainRejected (chs r) (owned keys.val) ⦄ := by
  unfold coordinator.Run.reject coordinator.Run.reject_loop
  refine index_loop _ (fun k s => Rechained r s ∧
      chs s = (chs r).mapIdx fun j ch => if j < k then chainRejected ch (owned keys.val)[j]! else ch) _ _ _ r (by simp)
      ⟨⟨rfl⟩, by simp [mapIdx_id]⟩ ?_ ?_
  · rintro i it it' s hi e ⟨h1, h3⟩
    have hi : i.val < keys.val.length := by simpa using hi
    have hl : s.chains.val.length = r.chains.val.length := by simpa using congrArg List.length h3
    simp only [coordinator.Run.reject_loop.body, e, bind_tc_ok]
    step as ⟨k, hk⟩
    step as ⟨u⟩
    simp only [holds_eq, bind_tc_ok]
    step as ⟨b, hb⟩
    step as ⟨len, hlen⟩
    have el : len.val = k.val.length := by scalar_tac
    step as ⟨a, ha⟩
    step as ⟨k', hk'⟩
    step as ⟨t, ht, _⟩
    step as ⟨d, hd⟩
    step as ⟨y, back, hy, hb⟩
    refine ⟨_, rfl, h1.next _, ?_⟩
    have a3 := congrArg (·[i.val]!) h3
    simp only [chs, hb, alloc.vec.Vec.set_val_eq, List.map_set, hd] at h3 a3 ⊢
    rw [h3]
    refine List.ext_getElem (by simp) fun n h1 h2 => ?_
    simp only [List.getElem_set, List.getElem_mapIdx]
    split_ifs <;> try first | rfl | omega
    subst_vars
    rw [getElem!_pos _ _ (by simpa using by omega), getElem!_pos _ _ (by simpa using by omega)] at a3
    simp only [List.getElem_mapIdx, List.getElem_map, lt_irrefl, if_false] at a3
    simp only [List.getElem_map, ← a3, ht, el, List.slice_zero_j, List.take_length]
    congr 1
    simp [owned, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  · rintro it it' s e ⟨h1, h3⟩
    simp only [coordinator.Run.reject_loop.body, e, bind_tc_ok]
    refine ⟨_, rfl, h1, ?_⟩
    rw [h3]
    refine List.ext_getElem (by simp [owned, h]) fun n h1 h2 => ?_
    simp only [List.getElem_mapIdx, List.getElem_zipWith]
    rw [if_pos (by simp at h1 ⊢; omega), getElem!_pos]

end Refine.Frazil.Desk.Proof
