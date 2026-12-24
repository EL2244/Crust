import Refine.NunatakCores.Proof.Sign.Residues
import Refine.NunatakCores.Proof.Sign.ReleaseWords
/-! # The release -/
noncomputable section
namespace Refine.NunatakCores.Proof.Sign
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine nunatak_cores Refine.SeedEngine Refine.SeedEngine.Proof Fips204
open Refine.SeedEngine.Batch (listed)
open Common (Bytes)
open Refine.Mldsa (read rq Gives AllRed vq)
variable [X : nunatak_cores.Ext]

open Refine.SeedEngine.Proof.Roots (vget)

omit X in
theorem released_length {a : items.Attempt} {u : List U8} (hm : a.mask.val.length = 1280) (hu : u.length = 1280) :
    (released a (bytes u)).length = 1280 := by simp [released, hm, hu]
omit X in
theorem released_get {a : items.Attempt} {u : List U8} (hm : a.mask.val.length = 1280) (hu : u.length = 1280) {i : ℕ} (hi : i < 1280) :
    (released a (bytes u))[i]! = 8 * (a.mask.val[i]!).val + (u[i]!).val := by
  rw [getElem!_pos _ _ (by rw [released_length hm hu]; exact hi), getElem!_pos a.mask.val i (by omega), getElem!_pos u i (by omega)]
  simp [released, bytes]

/-- One pad of w bits at each place. -/
def padded (P : Pads) (s : String) (i w : ℕ) (x : List ℤ) (l : ℕ) : List ℤ :=
  List.zipWith (fun (v : ℤ) (p : ℕ) => v + P.sign l * p) x (split w x.length (number (read (P.tape s i l) 0 (x.length * w / 8))))
omit X in
theorem padded_length (P s i w x l) : (padded P s i w x l).length = x.length := by simp [padded, split]
omit X in
theorem padded_get (P s i w) {x : List ℤ} (l) (h : x.length = 1280) {j : ℕ} (hj : j < 1280) : (padded P s i w x l)[j]! =
    x[j]! + P.sign l * (number (read (P.tape s i l) 0 (160 * w)) / 2 ^ (w * j) % 2 ^ w : ℕ) := by
  rw [getElem!_pos _ _ (by rw [padded_length]; omega), getElem!_pos x j (by omega)]
  simp only [padded, split, List.getElem_zipWith, List.getElem_map, List.getElem_range, h, show 1280 * w / 8 = 160 * w by omega]
omit X in
theorem folded_length (P s i w) (L : List ℕ) (x : List ℤ) : (L.foldl (padded P s i w) x).length = x.length := by
  induction L generalizing x with
  | nil => rfl
  | cons l L ih => rw [List.foldl_cons, ih, padded_length]

theorem pads_loop {st sh layer n} (h : Ready st sh layer n) (L : view.Limits) (v : alloc.vec.Vec U32) (w : Usize)
    (others : alloc.vec.Vec Usize) (pad : alloc.vec.Vec U8) {x : List ℤ} (h1 : 1 ≤ w.val) (h2 : w.val ≤ 31)
    (ho : nats others.val = (pads st sh layer).others) (hpad : pad.val.length = 32 * w.val) (hx : x.length = 1280)
    (hv : Agree v.val fun i => x[i]!) :
    sign.Step.release_loop2 ⟨0#usize, others.len⟩ st sh.group.profile sh.group.holders sh.group.kid sh.group.pk sh.group.tr sh.group.a
      sh.group.t sh.me sh.s1 sh.s2 sh.tag sh.bit_tag sh.tags sh.bit_tags sh.sigmas sh.own sh.origin sh.setup layer L v w others pad
      ⦃ r _ => Agree r.val fun i => ((pads st sh layer).others.foldl
        (padded (pads st sh layer) (stepName sh.group.profile.stages.val st.number.val) st.number.val w.val) x)[i]! ⦄ := by
  unfold sign.Step.release_loop2
  refine index_loop _ (fun k (z : alloc.vec.Vec U32 × alloc.vec.Vec U8) => z.2.val.length = 32 * w.val ∧ Agree z.1.val fun i =>
    (((nats others.val).take k).foldl
      (padded (pads st sh layer) (stepName sh.group.profile.stages.val st.number.val) st.number.val w.val) x)[i]!)
    _ _ _ _ (by simp) ⟨hpad, by simpa using hv⟩ ?_ ?_
  · rintro k it it' ⟨r, b⟩ hk e ⟨l, hr⟩
    have hk : k.val < others.val.length := by simpa using hk
    dsimp only at l hr
    have el : (nats others.val)[k.val]'(by simpa using hk) = (others.val[k.val]!).val := by
      rw [getElem!_pos others.val _ hk]; simp [nats]
    have hl : (others.val[k.val]!).val < n := others_lt h _ (ho ▸ el ▸ List.getElem_mem _)
    simp only [sign.Step.release_loop2.body, e, bind_tc_ok, uncurry_apply_pair]
    rw [vget others k hk, bind_tc_ok]
    refine spec_bind (stream_spec h L _ hl) fun s hs => ?_
    simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok, uncurry_apply_pair]
    refine spec_bind (shift_words_spec r.slice s b.slice w _ h1 h2 hs l hr) ?_
    rintro ⟨r', s', b'⟩ ⟨l', hr'⟩
    simp only [uncurry_apply_pair] at l' hr' ⊢
    refine (spec_ok _).2 ⟨_, rfl, l', hr'.1, fun i hi => (hr'.2 i hi).trans ?_⟩
    dsimp only
    rw [List.take_add_one, List.getElem?_eq_getElem (by simpa using hk), Option.toList_some, List.foldl_concat,
      padded_get _ _ _ _ _ ((folded_length ..).trans hx) hi, el]
    simp only [Pads.sign, pads, padsOf, decide_eq_true_eq, UScalar.lt_equiv]
    rfl
  · rintro it it' ⟨r, b⟩ e ⟨l, hr⟩
    simp only [sign.Step.release_loop2.body, e, bind_tc_ok, uncurry_apply_pair]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [List.take_of_length_le (by simp), ho] at hr
    exact hr

theorem release_bits_raw (W : Words64) {st sh layer n} (h : Ready st sh layer n) (L : view.Limits) (a : items.Attempt) (u : Slice U8)
    (out : alloc.vec.Vec U8) (w : Usize) (hw : profile.Profile.release_bits sh.group.profile = ok (some w)) (h1 : 1 ≤ w.val) (h2 : w.val ≤ 31)
    (hm : a.mask.val.length = 1280) (hu : u.val.length = 1280) (ho : out.val.length < 2 ^ 60) :
    sign.Step.release st sh layer L a u out ⦃ r => bytes r.val = bytes out.val ++
      (pads st sh layer).values (stepName sh.group.profile.stages.val st.number.val) st.number.val w.val (released a (bytes u.val)) ⦄ := by
  unfold sign.Step.release
  have hN := nonce_val
  step as ⟨v0, hv0⟩
  refine spec_bind (first_loop a u v0 hm hu (by rw [hv0, List.length_replicate, hN])) ?_
  rintro ⟨a', v1⟩ ⟨rfl, hv1⟩
  simp only [uncurry_apply_pair] at hv1 ⊢
  rw [hw, bind_tc_ok]
  dsimp only
  refine spec_bind (others_spec h L) fun others ho' => ?_
  step as ⟨c, hc⟩
  step as ⟨pad, hpad⟩
  refine spec_bind (pads_loop h L v1 w others pad h1 h2 ho' (by rw [hpad, List.length_replicate, hc]) (released_length hm hu)
    ⟨hv1.1, fun i hi => by dsimp only; rw [released_get hm hu hi]; exact hv1.2 i hi⟩) ?_
  rintro ⟨v2, pad'⟩ hv2
  simp only [uncurry_apply_pair] at hv2 ⊢
  refine spec_bind (wipe_vec _ (fun _ => ⟨_, rfl⟩) pad') fun _ _ => ?_
  refine spec_bind (last_loop v2 w h2 hv2.1) fun v3 ⟨l3, hv3⟩ => ?_
  refine spec_bind (ct.open_slice_spec _ _) fun _ _ => ?_
  refine spec_mono (put_values_spec W out _ w ho (by simp [l3]) (by omega) fun y hy => ?_) fun r hr => ?_
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
    rw [deref_val] at hi
    have := hv3 i (by omega)
    rw [getElem!_pos v3.val i hi] at this
    simp only [deref_val, this]
    exact Nat.mod_lt _ (by positivity)
  · rw [hr, Pads.values, deref_val]
    congr 2
    have lf := (folded_length (pads st sh layer) (stepName sh.group.profile.stages.val st.number.val) st.number.val w.val
      (pads st sh layer).others _).trans (released_length hm hu)
    refine List.ext_getElem (by rw [List.length_map, nats_length, l3]; exact lf.symm) fun i p1 p2 => ?_
    have hi : i < 1280 := by simpa [l3] using p1
    have e1 := hv3 i hi
    have e2 := (hv2.2 i hi).of_dvd (pow_dvd_pow 2 (show w.val ≤ 32 by omega))
    dsimp only at e2
    rw [getElem!_pos v3.val i (by omega)] at e1
    rw [getElem!_pos (List.foldl _ _ _) i (by omega)] at e2
    rw [List.getElem_map]
    refine (show _ = v3.val[i].val by simp [nats]).trans (e1.trans ?_)
    refine Eq.trans ?_ (congrArg Int.toNat e2)
    rw [← Int.toNat_natCast (_ % _)]; push_cast; rfl
theorem release_q_raw (W : Words64) {st sh layer n} (h : Ready st sh layer n) (L : view.Limits) (a : items.Attempt) (u : Slice U8)
    (out : alloc.vec.Vec U8) {b : Bytes} (hw : profile.Profile.release_bits sh.group.profile = ok none)
    (hm : a.mask.val.length = 1280 ∧ ∀ x ∈ a.mask.val, 0 ≤ x.val ∧ x.val < 2 ^ 16) (hu : u.val.length = 1280)
    (hj : a.joint.val.length = 1280 ∧ Red a.joint.val) (ho : out.val.length < 2 ^ 60)
    (e : (pads st sh layer).residues (stepName sh.group.profile.stages.val st.number.val) st.number.val
      (List.zipWith (fun (x : ℤ) (y : U32) => (x : SeedEngine.Fq) + 8 * weight pointQ 0 st.signers.val sh.me.val * res y)
        (released a (bytes u.val)) a.joint.val) = some b) :
    sign.Step.release st sh layer L a u out ⦃ r => bytes r.val = bytes out.val ++ b ⦄ := by
  unfold sign.Step.release
  have hN := nonce_val
  step as ⟨v0, hv0⟩
  refine spec_bind (first_loop a u v0 hm.1 hu (by rw [hv0, List.length_replicate, hN])) ?_
  rintro ⟨a', v1⟩ ⟨rfl, hv1⟩
  simp only [uncurry_apply_pair] at hv1 ⊢
  rw [hw, bind_tc_ok]
  dsimp only
  refine spec_bind (lagrangeQ_spec st.signers sh.me (by have := h.small; have := h.me; omega)) fun i hi => ?_
  refine spec_bind (mulQ_spec 8#u32 i (x := 8) ⟨by decide, by simp [res]⟩ hi) fun wt hwt => ?_
  have exact : ∀ i < 1280, IsQ v1.val[i]! (((released a' (bytes u.val))[i]! : ℤ) : SeedEngine.Fq) := fun i hi => by
    have e1 := hv1.2 i hi
    have b1 := hm.2 a'.mask.val[i]! (by rw [getElem!_pos a'.mask.val i (by omega)]; exact List.getElem_mem _)
    have b2 : (u.val[i]!).val < 2 ^ 8 := (u.val[i]!).hBounds
    have b3 : (v1.val[i]!).val < 2 ^ 32 := (v1.val[i]!).hBounds
    dsimp only at e1
    have e2 : ((v1.val[i]!).val : ℤ) = 8 * (a'.mask.val[i]!).val + (u.val[i]!).val := by unfold Int.ModEq at e1; omega
    refine ⟨by show _ < 8380417; omega, ?_⟩
    rw [released_get hm.1 hu hi, ← e2, res, Int.cast_natCast]
  refine spec_bind (joint_loop a' v1 wt hwt hj hv1.1 exact) fun v2 ⟨l2, hv2⟩ => ?_
  have lz : (List.zipWith (fun (x : ℤ) (y : U32) => (x : SeedEngine.Fq) + 8 * weight pointQ 0 st.signers.val sh.me.val * res y)
      (released a' (bytes u.val)) a'.joint.val).length = 1280 := by simp [released_length hm.1 hu, hj.1]
  refine send_residues_spec W h L v2 out ?_ (by rw [lz]; norm_num) ho e
  refine List.ext_getElem (by rw [List.length_map, nats_length, l2, lz]) fun i p1 p2 => ?_
  have hi : i < 1280 := by simpa [l2] using p1
  obtain ⟨q1, q2⟩ := hv2 i hi
  rw [getElem!_pos v2.val i (by omega)] at q1 q2
  rw [getElem!_pos (released _ _) i (by rw [released_length hm.1 hu]; exact hi), getElem!_pos a'.joint.val i (by omega)] at q2
  rw [List.getElem_map, List.getElem_zipWith, ← q2, res, ZMod.val_natCast_of_lt q1]
  simp [nats]

end Refine.NunatakCores.Proof.Sign
