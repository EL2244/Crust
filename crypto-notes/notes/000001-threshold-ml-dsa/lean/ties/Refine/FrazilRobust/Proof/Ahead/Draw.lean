import Refine.FrazilRobust.Proof.Ahead.End
/-! # The draw after Join -/
noncomputable section
namespace Refine.FrazilRobust.Proof.Ahead
open Aeneas Aeneas.Std Aeneas.Std.WP Result frazil_robust Refine.SeedEngine Refine.Frazil Classical
open Rust hiding vec
open frazil.profile (Profile)
open frazil.key (Group Share)
open seed_engine (Abort)
open seed_engine.keys (Keys Terms)
open seed_engine.run (Run)
open seed_engine.run.firm (Phase)
open Common (Bytes)
open Refine.SeedEngine.Large (P)
open frazil_robust.holder (Holder)
open frazil_robust.ahead (Ahead Nonce)
open frazil_robust.batch (Layout Opening)
open Refine.Frazil.Script (word vec)
open frazil.sources (Want)
open frazil_robust.commit (At)
open Refine.Frazil.Batch (at_slice planes_length)

/-! ## An attempt -/
theorem rising_lt {U j : ℕ} (h : j ∈ rising U) : j < 32 := List.mem_range.1 (List.mem_of_mem_filter h)
theorem mem_rising {U j : ℕ} : j ∈ rising U ↔ j < 32 ∧ U.testBit j := by simp [rising]
theorem keysOf_length {p} {a : Site} (h : a.Fits p) {j} (hj : j < 32) (m : a.members.testBit j) : (a.keysOf j).length = panelSize p 1 := by
  have := List.length_pos_of_mem (mem_rising.2 ⟨hj, m⟩)
  rw [Site.keysOf, List.length_cons, List.length_map, Site.others, List.length_erase_of_mem (mem_rising.2 ⟨hj, m⟩), ← h.panels.2.1, card]
  omega
theorem term_small {p} {a : Site} (h : a.Fits p) {j l} (hj : j < 32) (hl : l < 32) : (a.term j l).1 < 2 ^ 55 ∧ (a.term j l).2.1 = 0 := by
  have := h.numbers.2.1
  simp only [Site.term, termKey, attemptAt, and_true]; omega
theorem noise_small {p} {a : Site} (h : a.Fits p) {j} (hj : j < 32) : (a.noise j).1 < 2 ^ 55 ∧ (a.noise j).2.1 = 0 := by
  have := h.numbers.2.1
  simp only [Site.noise, noiseKey, attemptAt, and_true]; omega
theorem keysOf_small {p} {a : Site} (h : a.Fits p) {j} (hj : j < 32) : ∀ w ∈ a.keysOf j, w.1 < 2 ^ 55 ∧ w.2.1 = 0 := by
  intro w hw
  obtain rfl | hw := List.mem_cons.1 hw
  · exact noise_small h hj
  · obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hw
    exact term_small h hj (rising_lt (List.mem_of_mem_erase hl))
/-- The own keys of attempt y. -/
def ownOf (p : Profile) (s : items.Source) (j y : ℕ) : List Wish := if (siteOf p s y).members.testBit j then (siteOf p s y).keysOf j else []

variable [X : Ext] [L : Laws]
theorem site_fits (W : Words64) {g s} (R : Robust g.profile) (S : IsSource g s) {y} (hy : y < 128) : (siteOf g.profile s y).Fits g.profile := by
  have := ((L.sites W g R).1 s (word y) S (by rwa [word_val (by omega)])).2
  rwa [word_val (by omega)] at this
theorem site_spec (W : Words64) {g s} (R : Robust g.profile) (S : IsSource g s) (y : Usize) (hy : y.val < 128) :
    At.new g.profile s y ⦃ a => siteIn a = siteOf g.profile s y.val ∧ (siteIn a).Fits g.profile ⦄ :=
  spec_mono ((L.sites W g R).1 s y S hy).1 fun _ e => ⟨e, e ▸ site_fits W R S hy⟩
theorem sends_eq (W : Words64) {g : Group} (R : Robust g.profile) {a} (F : (siteIn a).Fits g.profile) {j : Usize} (hj : j.val < 32) :
    At.sends a 1#usize j = ok ((siteIn a).members.testBit j.val) := by
  obtain ⟨r, e, h⟩ := spec_imp_exists ((((L.sites W g R).2 a F).2 j hj).2.2 1#usize (by simp)).1
  rw [e, Bool.eq_iff_iff.2 h]; rfl
theorem own_length (W : Words64) {g s t} (R : Row g.profile t) (S : IsSource g s) {j y} (hj : j < 32) (hy : y < 128) :
    (ownOf g.profile s j y).length = if (siteOf g.profile s y).members.testBit j then g.profile.t.val else 0 := by
  unfold ownOf; split
  · rw [keysOf_length (site_fits W R.robust S hy) hj ‹_›, R.panel]
  · rfl

theorem own_keys_spec (W : Words64) {g s t} (R : Row g.profile t) (S : IsSource g s) (j : Usize) (hj : j.val < 32) :
    ahead.own_keys g.profile s j ⦃ r => r.val.map wish = (List.range s.order.attempts.val).flatMap (ownOf g.profile s j.val) ∧ r.val.length ≤ 2 ^ 12 ⦄ := by
  have C := counts_of W R.robust S
  have := C.attempts; have := R.n; have := usize_big
  unfold ahead.own_keys ahead.own_keys_loop
  refine index_loop _ (fun k (v : alloc.vec.Vec Want) => v.val.map wish = (List.range k).flatMap (ownOf g.profile s j.val) ∧ v.val.length ≤ 17 * k)
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' v hi e ⟨h, l⟩
    simp only [ahead.own_keys_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    refine spec_bind (site_spec W R.robust S i (by omega)) fun a ⟨ea, F⟩ => ?_
    have len := own_length W R S hj (y := i.val) (by omega)
    rw [sends_eq W R.robust F hj, bind_tc_ok, List.range_succ, List.flatMap_append, ← h, List.flatMap_singleton, ownOf, ← ea] at *
    split
    · refine spec_bind (((L.sites W g R.robust).2 a F).2 j hj).2.1 fun w hw => ?_
      rw [if_pos ‹_›, if_pos ‹_›, ← hw, List.length_map] at len
      refine spec_bind (extend_spec' _ (fun _ => rfl) v _ (by rw [deref_val]; omega)) fun u hu => (spec_ok _).2 ⟨_, rfl, ?_, ?_⟩
      · rw [hu, List.map_append, deref_val, hw]
      · rw [hu, List.length_append, deref_val]; omega
    · exact (spec_ok _).2 ⟨_, rfl, by simp, by omega⟩
  · rintro it it' v e ⟨h, l⟩
    simp only [ahead.own_keys_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, h, by omega⟩

omit X L in
theorem fresh_spec (d : draw.OfAttempt) (keys : Slice seed_engine.k.K) :
    ahead.fresh d keys ⦃ n _ => n = ⟨⟨vec []⟩, d, vec [], ⟨vec keys.val⟩, ⟨vec []⟩, ⟨salted (zeros 32)⟩⟩ ⦄ := by
  unfold ahead.fresh
  simp only [wrap_eq, bind_tc_ok, core.mem.take, draw.OfAttempt.Insts.CoreDefaultDefault.default, alloc.vec.Vec.Insts.CoreDefaultDefault.default,
    uncurry_apply_pair, copy_eq seed_engine.k.K.Insts.CoreCloneClone fun _ => rfl, toVec_nil, zero_salt]
  exact (spec_ok _).2 rfl

theorem nonces_spec (W : Words64) {g s t} (R : Row g.profile t) (S : IsSource g s) (j : Usize) (hj : j.val < 32) (drawn : Slice draw.OfAttempt)
    (keys : Slice seed_engine.k.K) (f : Wish → seed_engine.k.K) (hd : drawn.val.length = s.order.attempts.val)
    (hk : keys.val = ((List.range s.order.attempts.val).flatMap (ownOf g.profile s j.val)).map f) :
    ahead.nonces g.profile s j drawn keys ⦃ r _ => r.val = (List.range s.order.attempts.val).map fun y =>
      some ⟨⟨vec []⟩, drawn.val[y]!, vec [], ⟨vec ((ownOf g.profile s j.val y).map f)⟩, ⟨vec []⟩, ⟨salted (zeros 32)⟩⟩ ⦄ := by
  have C := counts_of W R.robust S
  have := C.attempts; have := R.n; have := usize_big
  unfold ahead.nonces ahead.nonces_loop
  refine index_loop _ (fun k (x : Slice draw.OfAttempt × alloc.vec.Vec (Option Nonce) × Usize) => x.1.val.length = drawn.val.length ∧
    (∀ y ≥ k, x.1.val[y]! = drawn.val[y]!) ∧ x.2.2.val = ((List.range k).flatMap (ownOf g.profile s j.val)).length ∧ x.2.2.val ≤ 17 * k ∧
    x.2.1.val = (List.range k).map fun y =>
      some ⟨⟨vec []⟩, drawn.val[y]!, vec [], ⟨vec ((ownOf g.profile s j.val y).map f)⟩, ⟨vec []⟩, ⟨salted (zeros 32)⟩⟩)
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' ⟨d, v, at'⟩ hi e ⟨ld, hd', ha, la, hv⟩
    dsimp only at ld hd' ha la hv
    have hi : i.val < s.order.attempts.val := by simpa [hd] using hi
    simp only [ahead.nonces_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    refine spec_bind (Array.index_usize_spec g.profile.panels 1#usize (by simp)) fun n hn => ?_
    have hn : n.val = g.profile.t.val := by rw [← R.panel, panelSize, SeedEngine.Proof.Gr.nats_at, hn, getElem!_pos]; rfl
    refine spec_bind (site_spec W R.robust S i (by omega)) fun a ⟨ea, F⟩ => ?_
    have len := own_length W R S hj (y := i.val) (by omega)
    rw [sends_eq W R.robust F hj, ea]
    simp only [lift_eq, bind_tc_ok]
    refine spec_bind (Pₘ := fun c : Usize => c.val = (ownOf g.profile s j.val i.val).length) ?_ fun c hc => ?_
    · rw [len]
      refine spec_mono (Usize.mul_spec ?_) fun c hc => ?_
      · rw [bool_val, hn]; cases (siteOf g.profile s i.val).members.testBit j.val <;> simp; omega
      · rw [hc, bool_val, hn]; cases (siteOf g.profile s i.val).members.testBit j.val <;> simp
    have lc : c.val ≤ 17 := by rw [hc, len]; split <;> omega
    step as ⟨o, back, ho, hb⟩
    step as ⟨k, hk'⟩
    obtain ⟨rest, split⟩ : ∃ rest, keys.val = ((List.range i.val).flatMap (ownOf g.profile s j.val)).map f ++ (ownOf g.profile s j.val i.val).map f ++ rest := by
      obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_lt hi
      rw [hk, hn, Nat.add_right_comm, List.range_add, List.range_succ]
      simp only [List.flatMap_append, List.map_append, List.flatMap_singleton]
      exact ⟨_, rfl⟩
    have lk : k.val ≤ keys.val.length := by rw [split]; simp only [List.length_append, List.length_map]; omega
    step as ⟨part, hp⟩
    have hp : part.val = (ownOf g.profile s j.val i.val).map f := by
      rw [hp, List.slice, split, List.append_assoc, List.drop_left' (by rw [List.length_map, ha]), List.take_left' (by rw [List.length_map]; omega)]
    refine spec_bind (fresh_spec o part) fun ⟨n, o'⟩ hn => ?_
    simp only [uncurry_apply_pair, push_eq v _ (by rw [hv]; simp; omega), bind_tc_ok]
    step as ⟨k', hk''⟩
    refine ⟨_, rfl, by simp [hb, ld], fun y hy => ?_, by simp [List.range_succ] at *; omega, by dsimp only; omega, ?_⟩
    · rw [hb, ← hd' y (by omega)]; simp [show i.val ≠ y by omega]
    · rw [toVec_val (by rw [hv]; simp; omega), hv, List.range_succ, List.map_append, List.map_singleton, hn, hp, ho, ← hd' _ le_rfl, getElem!_pos]
  · rintro it it' ⟨d, v, at'⟩ e ⟨-, -, -, -, hv⟩
    simp only [ahead.nonces_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, by simpa [hd] using hv⟩

omit X L in
theorem attempt_of {σ p κ y x} (h : DrewAttempt σ p κ y x) : epsilon (DrewAttempt σ p κ y) = x := by
  have z := epsilon_spec ⟨x, h⟩
  generalize epsilon (DrewAttempt σ p κ y) = u at z
  cases u; cases x
  congr 1
  exacts [vec_nats (z.mask.trans h.mask.symm), vec_nats (z.lanes.trans h.lanes.symm), vec_nats (z.r.trans h.r.symm), vec_nats (z.u.trans h.u.symm)]
omit X L in
theorem kit_of {σ κ y x} (h : DrewKit σ κ y x) : epsilon (DrewKit σ κ y) = x := by
  have z := epsilon_spec ⟨x, h⟩
  generalize epsilon (DrewKit σ κ y) = u at z
  cases u; cases x
  congr 1
  exacts [UScalar.eq_of_val_eq (z.1.trans h.1.symm), Std.Array.ext _ _ (nats_inj (z.2.trans h.2.symm))]
omit X L in
theorem listed_of {α : Type} [Inhabited α] {D : ℕ → α → Prop} {n l} (h : List.Forall₂ D (List.range n) l) : l.length = n ∧ ∀ y < n, D y l[y]! := by
  have len := h.length_eq
  rw [List.length_range] at len
  exact ⟨len.symm, fun y hy => by simpa [getElem!_pos l y (len ▸ hy)] using h.get (i := y) (by simpa using hy) (len ▸ hy)⟩

/-- **The draw.** -/
theorem draw_spec {aes} (E : Sound aes) {b : Bench} (H : FitHolder b.holder) (C : Core b) : Ahead.draw b.work b.holder ⦃ A' =>
    A' = (drawnAll aes b).work ∧ Core (drawnAll aes b) ∧ ∀ x ∈ A'.nonces.val, x.isSome ⦄ := by
  obtain ⟨A, h, m⟩ := b
  dsimp only at H ⊢
  have W := E.words
  have R := holder_row H
  have S : IsSource h.share.group A.source := C.source.1
  have N := counts_of W R.robust S
  have := N.attempts; have := N.kits; have := R.n; have me := holder_me H
  unfold Ahead.draw
  simp only [group_eq, me_eq, bind_tc_ok, lift_eq]
  refine spec_bind ((L.sources W).2.1 _ (by omega)) fun a ha => spec_bind ((L.sources W).2.1 _ (by omega)) fun b hb => ?_
  have la : a.val.length = A.source.order.attempts.val := by simpa using congrArg List.length ha
  have lb : b.val.length = A.source.order.kits.val := by simpa using congrArg List.length hb
  refine spec_bind (L.draws aes E h.keys _ A.source.rid A.source.slots a.deref b.deref H.holds.keys.1 R.robust R.serves N.slots.1 N.slots.2
    (by simp; omega) fun y hy => ?_) fun ⟨d, k⟩ ⟨hd, hk⟩ => ?_
  · simp only [deref_val, List.mem_append] at hy
    obtain c | c := hy
    · have := List.mem_range.1 (ha ▸ mem_nats c); omega
    · have := List.mem_range.1 (hb ▸ mem_nats c); omega
  rw [deref_val, ha] at hd
  rw [deref_val, hb] at hk
  obtain ⟨ld, hd⟩ := listed_of hd
  obtain ⟨lk, hk⟩ := listed_of hk
  refine spec_bind (own_keys_spec W R S _ (by omega)) fun w ⟨hw, lw⟩ => ?_
  have small : ∀ x ∈ w.val, x.block.val < 2 ^ 55 ∧ x.slot.val = 0 := fun x hx => by
    obtain ⟨y, hy, u⟩ := List.mem_flatMap.1 (hw ▸ List.mem_map_of_mem hx : wish x ∈ _)
    unfold ownOf at u; split at u
    · exact keysOf_small (site_fits W R.robust S (by have := List.mem_range.1 hy; omega)) (by omega) _ u
    · cases u
  refine spec_bind (L.expands _ aes E h.keys A.source.rid w.deref _ (L.seeded _ H.holds.keys.1) ⟨by simp; omega, by simpa using fun x hx => (small x hx).1⟩
    ⟨by simp [none_slice, vec_nil], by simp [none_slice, vec_nil]⟩ fun x hx => by rw [(small x (by simpa using hx)).2]; exact R.valid.2.2.2.2.1).1 fun x hx => ?_
  simp only [alloc.vec.Vec.deref_mut, uncurry_apply_pair]
  refine spec_bind (nonces_spec W R S _ (by omega) d.slice x.own_k.deref (fun w => asK ((ofBatch aes h.keys (bytes A.source.rid.val)).ownK w.1 w.2.2)) ld ?_)
    fun ⟨v, _⟩ hv => (spec_ok _).2 ?_
  · rw [deref_val, ← map_asK x.own_k.val, hx.ownK, ← hw, deref_val]; simp [wish]
  have hv : v.val = _ := hv
  have ev : v = (drawnAll aes ⟨A, h, m⟩).work.nonces := toVec_of (hv.trans (List.map_congr_left fun y hy => by
    have := attempt_of (hd y (List.mem_range.1 hy))
    simp only [ownOf, Bench.Member, Bench.site, Bench.group, Bench.me, apply_ite (List.map _), List.map_nil, this]
    split <;> simp [*] <;> rfl))
  have ek : k = (drawnAll aes ⟨A, h, m⟩).work.kits := congrArg zeroize.Zeroizing.mk (toVec_of (List.ext_getElem (by simp [lk]) fun y h1 h2 => by
    rw [List.getElem_map, List.getElem_range, kit_of (hk y (lk ▸ h1)), getElem!_pos]))
  have ev' : (off (drawnAll aes ⟨A, h, m⟩)).work.nonces.val = _ := (congrArg (·.val) ev.symm).trans hv
  refine ⟨by rw [ev, ek]; rfl, ⟨C.shelf, ⟨S, ?_⟩, ⟨.inr ?_, fun y n hn => ?_⟩, ?_, C.audited, trivial⟩, by simp [hv]⟩
  · rintro _ ⟨⟩
    rw [ev']
    exact ⟨by simp; omega, by simp +contextual [vec_nil]⟩
  · rw [ev']; simp [drawnAll, off]
  · simp only [heldNonce, ev', List.getElem?_map, Option.mem_def, Option.join_eq_some_iff, Option.map_eq_some_iff] at hn
    obtain ⟨y', hy', e⟩ := hn
    obtain ⟨hy, rfl⟩ := List.getElem?_eq_some_iff.1 hy'
    rw [List.getElem_range] at e
    rw [List.length_range] at hy
    cases e
    have z := hd y hy
    have l := own_length W R S (j := h.keys.me.val) (y := y) (by omega) (by omega)
    refine ⟨sized_of (z.mask ▸ residues_bounded ..), sized_of (z.lanes ▸ residues_bounded ..), ?_, sized_of (z.u ▸ residues_bounded ..), ?_⟩
    · exact (nats_length _).symm.trans ((congrArg List.length z.r).trans (planes_length ..))
    · show (vec _).val.length = _
      rw [toVec_val (by rw [List.length_map, l]; split <;> omega), List.length_map, l]; exact if_congr Iff.rfl rfl rfl
  · intro x hx
    replace hx : x ∈ k.val.val := ek ▸ hx
    obtain ⟨y, hy, rfl⟩ := List.getElem_of_mem hx
    rw [← getElem!_pos, (hk y (lk ▸ hy)).1]; exact ZMod.val_lt _

end Refine.FrazilRobust.Proof.Ahead
