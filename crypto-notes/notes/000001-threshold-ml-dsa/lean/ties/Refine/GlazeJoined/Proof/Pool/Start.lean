import Refine.GlazeJoined.Proof.Pool.Ready
/-! # What a member reads of its key at the start -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.GlazeJoined.Pooled.Sn
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust moulin_mpc glaze_joined
open Refine.MoulinUnaided.Wire (Wide asks ok_bind err_bind check_eq same_spec vec_at vec_clone Ends)
open Refine.Glaze (F Four cshake stream digest two eight four fp fourOf strs text Runs Canon Holds drawF draws)
open Refine.Mldsa (read Gives)
attribute [local irreducible] Glaze.Runs

open Refine.MoulinUnaided.Wire (block_mut pair_key)
open Refine.MoulinUnaided (secret_new secret_deref)
theorem set_eq (u v : alloc.vec.Vec Usize) :
    alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqUsize u v ⦃ b => b = true ↔ nats u.val = nats v.val ⦄ := by
  have inj : nats u.val = nats v.val ↔ u.val = v.val := (List.map_injective_iff.2 fun _ _ => UScalar.eq_of_val_eq).eq_iff
  rw [show alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqUsize u v = core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqUsize u.deref v.deref by
    simp [alloc.vec.partial_eq.PartialEqVec.eq, core.slice.cmp.PartialEqSlice.eq, UScalar.eq_equiv]]
  exact spec_mono (core.slice.cmp.PartialEqSlice.eq_homo_spec _ _ _ fun x y => by simp) fun b hb => by rw [hb, inj, Slice.eq_iff]; simp
/-- A block of 32 bytes that is written leaves the blocks before it. -/
theorem block_kept (v t : List U8) {i j : ℕ} (hj : j < i) (hv : 32 * i ≤ v.length) (r : List U8) :
    ((bytes (v.take (32 * i) ++ t ++ r)).drop (32 * j)).take 32 = ((bytes v).drop (32 * j)).take 32 := by
  have front : (bytes (v.take (32 * i))).length = 32 * i := by rw [bytes_length, List.length_take]; omega
  rw [bytes_append, bytes_append, List.append_assoc, List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by rw [List.length_drop]; omega)]
  simp only [bytes, List.map_take, List.drop_take, List.take_take]
  rw [min_eq_left (by omega)]
theorem block_new (v t : List U8) {i : ℕ} (hv : 32 * i ≤ v.length) (ht : t.length = 32) (r : List U8) :
    ((bytes (v.take (32 * i) ++ t ++ r)).drop (32 * i)).take 32 = bytes t := by
  have front : (bytes (v.take (32 * i))).length = 32 * i := by rw [bytes_length, List.length_take]; omega
  rw [bytes_append, bytes_append, List.append_assoc, List.drop_left' front, List.take_left' (by rw [bytes_length]; exact ht)]
variable [X : glaze_joined.Ext]
theorem key_deref (K : keys.Key) : keys.Key.Insts.CoreOpsDerefDerefKeyParts.deref K = ok K := rfl
theorem by_place_spec (K : keys.Key) (few : K.set.val.length ≤ 128) (h : ∀ j ∈ nats K.set.val, j < K.pairs.val.length) (nd : (nats K.set.val).Nodup) :
    pool.by_place K ⦃ v => ByPlace (nats K.set.val) ((nats K.set.val).idxOf K.id.val) (strs K.pairs.val) (bytes (alloc.vec.Vec.val v)) ⦄ := by
  have big := usize_big; have key := pair_key
  have ln : (nats K.set.val).length = K.set.val.length := by simp [nats]
  unfold pool.by_place pool.by_place_loop
  simp only [key_deref, bind_tc_ok]
  step as ⟨m, hm⟩
  refine spec_bind (alloc.vec.from_elem_spec _ _ _ rfl) fun z hz => ?_
  simp only [secret_new, bind_tc_ok]
  refine index_loop _ (fun i (v : alloc.vec.Vec U8) => v.val.length = 32 * K.set.val.length ∧ ∀ p < i, p ≠ (nats K.set.val).idxOf K.id.val →
    ((bytes v.val).drop (32 * p)).take 32 = (strs K.pairs.val)[(nats K.set.val)[p]!]!) _ _ _ _ (by simp) ⟨by simp [hz.1, hm, key], nofun⟩ ?_ ?_
  · rintro i it it' v hi e ⟨lv, hv⟩
    have hi : i.val < K.set.val.length := by simpa using hi
    have at' : (nats K.set.val)[i.val]! = (K.set.val[i.val]!).val := by simp [nats, hi]
    simp only [pool.by_place_loop.body, e, bind_tc_ok, key_deref, moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut, Std.uncurry_apply_pair,
      vec_at K.set hi]
    split
    swap
    · rename_i c
      have c : (K.set.val[i.val]!).val = K.id.val := by simpa [UScalar.eq_equiv] using c
      have : (nats K.set.val).idxOf K.id.val = i.val := by rw [← c, ← at', getElem!_pos _ _ (ln ▸ hi)]; exact nd.idxOf_getElem _ _
      exact (spec_ok _).2 ⟨_, rfl, lv, fun j hj ne => hv j (by omega) ne⟩
    step as ⟨a, ha⟩; step as ⟨j, hj⟩; step as ⟨b, hb⟩
    rw [key] at ha hb
    obtain ⟨u, back, eu, lu, hback⟩ := block_mut v (a := a) (b := b) (by omega) (by omega)
    have lt : (K.set.val[i.val]!).val < K.pairs.val.length := h _ (by rw [← at', getElem!_pos _ _ (ln ▸ hi)]; exact List.getElem_mem _)
    simp only [eu, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨y, hy⟩
    simp only [Std.lift, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨t, ht⟩
    have lt' : t.val.length = 32 := by simp [ht]
    refine ⟨_, rfl, by rw [hback t lt']; simp [lt']; omega, fun k hk ne => ?_⟩
    rw [hback t lt', ha]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with c | rfl
    · rw [block_kept _ _ c (by omega), hv k c ne]
    · rw [block_new _ _ (by omega) lt', at', Glaze.strs_index _ _ lt, ht, hy, to_slice_val]
  · rintro it it' v e ⟨lv, hv⟩
    simp only [pool.by_place_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by rw [bytes_length, lv, ln], fun p hp => hv p (by simpa [ln] using hp)⟩
theorem engine_keys_spec (keys : Slice U8) (own : Usize) {n : ℕ} (few : n ≤ 128) (len : keys.length = 32 * n) :
    pool.engine_keys keys own ⦃ v => (alloc.vec.Vec.val v).length = 32 * n ∧ ∀ j < n, j ≠ own.val → ((bytes (alloc.vec.Vec.val v)).drop (32 * j)).take 32 =
      read (stream cshake "glaze-joined/engine-pair" [((bytes keys.val).drop (32 * j)).take 32]) 0 32 ⦄ := by
  have big := usize_big; have key := pair_key
  unfold pool.engine_keys pool.engine_keys_loop
  refine spec_bind (alloc.vec.from_elem_spec _ _ _ rfl) fun z hz => ?_
  simp only [secret_new, bind_tc_ok]
  step as ⟨m, hm⟩
  have hm : m.val = n := by rw [hm, key, Slice.len_val, len]; omega
  refine index_loop _ (fun i (v : alloc.vec.Vec U8) => v.val.length = 32 * n ∧ ∀ j < i, j ≠ own.val → ((bytes v.val).drop (32 * j)).take 32 =
    read (stream cshake "glaze-joined/engine-pair" [((bytes keys.val).drop (32 * j)).take 32]) 0 32) _ _ _ _ (by simp) ⟨by simp [hz.1, len], nofun⟩ ?_ ?_
  · rintro i it it' v hi e ⟨lv, hv⟩
    simp only [pool.engine_keys_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    split
    swap
    · rename_i c
      have : i.val = own.val := by simpa using c
      exact (spec_ok _).2 ⟨_, rfl, lv, fun j hj ne => hv j (by omega) ne⟩
    step as ⟨a, ha⟩; step as ⟨j, hj⟩; step as ⟨b, hb⟩
    rw [key] at ha hb
    refine spec_bind (piece (y := keys) (by omega)) fun s ⟨hs, ls⟩ => ?_
    rw [show b.val - a.val = 32 by omega] at hs ls
    simp only [Std.lift, bind_tc_ok, Std.uncurry_apply_pair]
    refine spec_bind (Glaze.draw_new_spec (named _ (by simp)) _ (by simp [ls])) fun d hd => ?_
    simp only [parts, to_slice_val, Array.make, List.map_cons, List.map_nil, Array.from_val, hs, ha] at hd
    obtain ⟨u, back, eu, lu, hback⟩ := block_mut v (a := a) (b := b) (by omega) (by omega)
    simp only [moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut, eu, bind_tc_ok, Std.uncurry_apply_pair]
    step with Glaze.fill_spec d u hd as ⟨_, t, lt, ht, _⟩
    have lu : u.length = 32 := lu
    rw [lu] at lt ht
    refine ⟨_, rfl, by rw [hback t lt]; simp [show t.val.length = 32 from lt]; omega, fun k hk ne => ?_⟩
    rw [hback t lt, ha]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with c | rfl
    · rw [block_kept _ _ c (by omega), hv k c ne]
    · rw [block_new _ _ (by omega) lt, ht]
  · rintro it it' v e h
    simp only [pool.engine_keys_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, hm ▸ h⟩
theorem place_spec (K : keys.Key) (v : alloc.vec.Vec Usize) (nd : (nats v.val).Nodup) :
    pool.Request.place_of_loop ⟨0#usize, v.len⟩ K v v.len ⦃ r => r.val = (nats v.val).idxOf K.id.val ⦄ := by
  have len : (nats v.val).length = v.val.length := by simp [nats]
  unfold pool.Request.place_of_loop
  refine index_loop _ (fun i (x : Usize) => x.val = if (nats v.val).idxOf K.id.val < i then (nats v.val).idxOf K.id.val else v.val.length)
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' x hi e h
    have hi : i.val < v.val.length := by simpa using hi
    have at' : (nats v.val)[i.val]'(len ▸ hi) = (v.val[i.val]!).val := by simp [nats, hi]
    simp only [pool.Request.place_of_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, vec_at _ hi, key_deref]
    split
    · rename_i c
      have : (nats v.val).idxOf K.id.val = i.val := by rw [← c, ← at']; exact nd.idxOf_getElem _ _
      exact (spec_ok _).2 ⟨_, rfl, by rw [this, if_pos (by omega)]⟩
    · rename_i c
      refine (spec_ok _).2 ⟨_, rfl, h.trans (if_congr ⟨by omega, fun lt => lt_of_le_of_ne (by omega) fun same => c ?_⟩ rfl rfl)⟩
      exact UScalar.eq_of_val_eq (by rw [← at']; simp only [← same]; exact List.getElem_idxOf _)
  · intro it it' x e h
    simp only [pool.Request.place_of_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    refine (spec_ok _).2 ⟨_, rfl, h.trans ?_⟩
    have := List.idxOf_le_length (a := K.id.val) (l := nats v.val)
    split_ifs with c
    · rfl
    · simp at c; omega
theorem setting_clone (s : listing.Setting) : listing.Setting.Insts.CoreCloneClone.clone s = ok s := by
  have arr {N} (x : Std.Array U8 N) : core.array.CloneArray.clone core.clone.CloneU8 x = ok x := by
    obtain ⟨y, e, h⟩ := spec_imp_exists (core.array.CloneArray.clone_spec core.clone.CloneU8 x fun _ _ => rfl)
    rw [e, ← h]
  unfold listing.Setting.Insts.CoreCloneClone.clone form.Layout.Insts.CoreCloneClone.clone
  rw [vec_clone _ _ fun _ => rfl]
  simp only [Std.lift, bind_tc_ok, arr, core.clone.impls.CloneUsize.clone, core.clone.impls.CloneBool.clone]
variable (w : Wide) {a : Ask} (ok' : Sane a)
include ok'
/-- The key serves the request. -/
def Serves (a : Ask) (κ : Key) : Prop := κ.id ∈ a.set ∧ (∀ j ∈ a.set, j < κ.pairs.length) ∧ κ.group = a.group ∧ κ.set = a.set ∧
  le 1 κ.row = a.sn.take 1 ∧ κ.form = a.form ∧ Apart κ.pairs κ.set κ.id
theorem place_of_spec {q : pool.Request} (s : SettingIs a q.setting) (ef : formOf q.form = a.form) (K : keys.Key) (ν) :
    q.place_of K ⦃ r => Ends (fun j _ => j.val = a.set.idxOf K.id.val) r (demand .Task (Serves a (keyWith K ν))) ⦄ := by
  have big := usize_big; have two := ok'.few; have len := s.len
  have no {P : Prop} {R : Usize → Unit → Prop} (h : ¬ P) : ok (core.result.Result.Err error.Abort.Task) ⦃ r => Ends R r (demand .Task P) ⦄ := by
    rw [demand, MoulinUnaided.Wire.check, if_neg h]; exact (spec_ok _).2 rfl
  have lp : (keyWith K ν).pairs.length = K.pairs.val.length := by simp [keyWith, strs]
  unfold pool.Request.place_of
  refine spec_bind (place_spec K _ (s.set ▸ ok'.nodup)) fun j hj => ?_
  rw [s.set] at hj
  simp only [key_deref, bind_tc_ok]
  refine spec_bind (Pₘ := fun b : Bool => b = true ↔ K.id.val ∈ a.set ∧ ∀ k ∈ a.set, k < K.pairs.val.length) ?_ fun b hb => ?_
  · have mem : j.val < a.set.length ↔ K.id.val ∈ a.set := by rw [hj]; exact List.idxOf_lt_length_iff
    split
    · refine spec_bind (Usize.sub_spec (by simp; omega)) fun i ⟨hi, _⟩ => ?_
      have hi : i.val = a.set.length - 1 := by rw [hi, ← len]; simp
      have last := s.at (p := i.val) (by omega)
      rw [vec_at _ (by omega), bind_tc_ok]
      refine (spec_ok _).2 ?_
      rw [getElem!_pos a.set _ (by omega)] at last
      rw [decide_eq_true_iff, and_iff_right (mem.1 (by scalar_tac))]
      refine ⟨fun h k hk => ?_, fun h => by have := h _ (List.getElem_mem (show i.val < _ by omega)); scalar_tac⟩
      obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hk
      have : a.set[n] ≤ a.set[i.val]'(by omega) := by
        rcases (show n ≤ i.val by omega).eq_or_lt with rfl | c
        exacts [le_rfl, (List.pairwise_iff_getElem.1 (List.isChain_iff_pairwise.1 ok'.up) _ _ hn (by omega) c).le]
      scalar_tac
    · exact (spec_ok _).2 ⟨nofun, fun h => absurd (mem.2 h.1) (by scalar_tac)⟩
  cases b <;> simp only [check_is, asks, bind_tc_ok, if_true, if_false, array_eq]
  · exact no fun h => absurd (hb.2 ⟨h.1, lp ▸ h.2.1⟩) nofun
  obtain ⟨mem, room⟩ := hb.1 rfl
  refine spec_bind (Pₘ := fun b : Bool => b = true ↔ (keyWith K ν).group = a.group ∧ (keyWith K ν).set = a.set ∧ le 1 (keyWith K ν).row = a.sn.take 1) ?_ fun b h2 => ?_
  · simp only [keyWith, ← s.group, ← s.set, ← s.sn, bytes_inj, decide_eq_true_eq]
    split
    · rename_i c
      refine spec_bind (set_eq _ _) fun b3 h3 => ?_
      split
      · step as ⟨u, hu⟩
        rw [and_iff_right (congrArg _ c), and_iff_right (h3.1 ‹_›), Rust.le_one, bytes, ← List.map_take, List.take_one, List.head?_eq_getElem?,
          List.getElem?_eq_getElem (by simp), ← hu]
        exact (bytes_inj (a := [K.row]) (b := [u])).trans (by simp) |>.symm
      · exact (spec_ok _).2 ⟨nofun, fun h => absurd (h3.2 h.2.1) ‹_›⟩
    · rename_i c
      exact (spec_ok _).2 ⟨nofun, fun h => absurd ((Array.eq_iff _ _).2 h.1) c⟩
  cases b <;> simp only [asks, bind_tc_ok, if_true, if_false]
  · exact no fun h => absurd (h2.2 ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩) nofun
  refine spec_bind (Pₘ := fun b : Bool => b = true ↔ (keyWith K ν).form = a.form) ?_ fun b h3 => ?_
  · unfold form.Form.Insts.CoreCmpPartialEqForm.eq
    simp only [keyWith, ← ef, formOf, Prod.mk.injEq, ← UScalar.eq_equiv]
    split <;> simp_all
  cases b <;> simp only [asks, bind_tc_ok, if_true, if_false]
  · exact no fun h => absurd (h3.2 h.2.2.2.2.2.1) nofun
  refine spec_bind (keys_apart_spec _ _ _ (by simpa using room _ mem)) fun b h4 => ?_
  simp only [deref_val] at h4
  cases b <;> simp only [asks, bind_tc_ok, if_true, if_false]
  · exact no fun h => absurd (h4.2 h.2.2.2.2.2.2) nofun
  obtain ⟨g1, g2, g3⟩ := h2.1 rfl
  rw [demand, MoulinUnaided.Wire.check, if_pos ⟨mem, lp ▸ room, g1, g2, g3, h3.1 rfl, h4.1 rfl⟩]
  exact (spec_ok _).2 hj
include w
theorem lister_spec {s} (h : SettingIs a s) (K : keys.Key) (ν) (hk : Glaze.Small 31 (Glaze.ip K.tested.kappa)) (mem : K.id.val ∈ a.set) {j : Usize}
    (hj : j.val = a.set.idxOf K.id.val) (c : Digest) : pool.lister s j K c ⦃ x => Fresh a x ⟨keyWith K ν, bytes c.val, [], [], [], [], [],
      ⟨zeros 64, zeros 64, zeros 64, a.set, K.id.val, a.group, a.sn, a.blocks, a.per, [], [], [], [], [], a.set.map 0, [], [], [], 0⟩⟩ ⦄ := by
  have seat : j.val < a.set.length := hj ▸ List.idxOf_lt_length_of_mem mem
  have me : a.set[j.val]! = K.id.val := by rw [getElem!_pos a.set _ seat]; simp only [hj, List.getElem_idxOf]
  unfold pool.lister listing.Lister.new listing.first_turn
  refine spec_bind (kappa_spec K hk) fun k hk' => ?_
  simp only [Std.lift, bind_tc_ok, Std.uncurry_apply_pair, LawfulMonad.bind_assoc, setting_clone, h.tossed, Bool.false_eq_true, if_false, Array.to_slice_mut]
  step as ⟨s2, h2⟩; step as ⟨s5, h5⟩
  refine spec_bind (alloc.vec.from_elem_spec _ _ _ rfl) fun v hv => spec_bind (empty_spec w ok' h seat) fun r ⟨r1, r2, r3⟩ => ?_
  rw [Glaze.array_zeroize _ 0#i32 (fun _ => rfl), bind_tc_ok]
  rw [me] at r1 r2
  refine (spec_ok _).2 ⟨⟨h, mem, hj, ?_, r1⟩, rfl, ?_, by simp [hv.1, h.secret], r2, r3⟩
  · refine Eq.trans (congrArg ints ?_) hk'
    rw [h2]; simp [Array.from_slice]
  · rw [h5]; simp [Array.from_slice]

end Refine.GlazeJoined.Pooled.Sn
