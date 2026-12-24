import Refine.Frazil.Proof.Commit.Pads
import Refine.Frazil.Proof.View.Times
/-! # A holder's Commit -/
noncomputable section
namespace Refine.Frazil.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Refine.SeedEngine Classical
open frazil.profile (Profile)
open frazil.key (Group Share)
open seed_engine (Abort)
open Common (Bytes Vec)
open Refine.SeedEngine.Proof
open Refine.Mldsa (Gives)
attribute [-step] Proof.late_spec Proof.signs_spec Proof.all_spec Proof.folds_spec Proof.small_spec Proof.slot_spec
attribute [-step] Proof.held_spec Proof.primes_spec Proof.modulus_spec Proof.lanes_spec Proof.stored_lanes_spec Proof.bundles_spec
attribute [-step] Proof.first_cell_spec Proof.arc_spec Proof.piece_spec Proof.panel_spec Proof.garblers_spec Proof.row_panel_spec
attribute [-step] Proof.in_slot_spec Proof.order_fits_spec
attribute [local step] Proof.all_served Proof.folds_served Proof.small_served Proof.slot_served Proof.held_served Proof.primes_served Proof.modulus_served
attribute [local step] Proof.lanes_served Proof.bundles_served Proof.first_cell_served Proof.arc_served Proof.piece_served Proof.in_slot_served Proof.order_fits_served

theorem commit_seed_spec (sh : Share) (s : String) (fresh : Array U8 48#usize) (g : Digest) (i : Usize) (h : Label s) :
    commit.seed sh (toStr s) fresh g i ⦃ r => bytes r.val = freshSeed sh s (bytes fresh.val) (bytes g.val) i.val ⦄ := by
  unfold commit.seed
  simp only [lift, bind_tc_ok, core.array.Array.index, core.ops.index.IndexSlice, core.slice.index.Slice.index,
    core.slice.index.SliceIndexRangeFullSlice.index]
  refine spec_mono (digest_spec s _ h) fun r hr => ?_
  rw [hr, freshSeed, ← cast8, ← cast16]
  simp [joined, parts, Array.make]

namespace Commit
theorem tops_spec (x : Slice U32) (r : Usize) (hr : r.val ≤ 13) (hx : ∀ y ∈ nats x.val, y < q) :
    commit.tops x r ⦃ y => nats y.val = (nats x.val).map fun d => 2 ^ r.val * d / q ⦄ := by
  have low := low_of hx
  have ov : commit.OVER ⦃ o => o.val = 2201172575746 ⦄ := by
    have Q := Refine.Mldsa.Q_val
    unfold commit.OVER
    step as ⟨a, ha⟩
    simp [U128.size, U128.numBits] at ha
    simp only [lift, bind_tc_ok]
    have : (UScalar.cast .U128 mldsa.ring.Q).val = 8380417 := by scalar_tac
    step as ⟨b, hb⟩
    step as ⟨c, hc⟩
    rw [hc, hb, ha, this]
  have small : 2 ^ r.val ≤ 2 ^ 13 := Nat.pow_le_pow_right (by omega) hr
  unfold commit.tops commit.tops_loop
  refine spec_mono (Gr.each_loop _ (fun i (y : U32) => y.val = 2 ^ r.val * (x.val[i]!).val / q) _ _ (by simp) ?_ ?_) fun y ⟨l, e, _⟩ => ?_
  · intro i it it' y hi nx l e
    have hi : i.val < x.val.length := by simpa using hi
    simp only [commit.tops_loop.body, nx, bind_tc_ok, lift]
    step as ⟨a, ha⟩
    obtain rfl : a = x.val[i.val]! := by rw [ha, ← e, getElem!_pos]
    have lt : (x.val[i.val]!).val < 8380417 := low _
    have b := Nat.mul_le_mul lt.le small
    step as ⟨s, hs⟩
    have es : s.val = (x.val[i.val]!).val * 2 ^ r.val := by
      rw [hs, U32.cast_U64_val_eq, Nat.shiftLeft_eq, Nat.mod_eq_of_lt]; simp only [U64.size, U64.numBits, UScalarTy.numBits]; omega
    step with ov as ⟨o, ho⟩
    have ew : (core.num.U128.wrapping_mul (UScalar.cast .U128 s) o).val = s.val * 2201172575746 := by
      rw [core.num.U128.wrapping_mul_val_eq, Scalar.size_eq, ho, show (UScalar.cast .U128 s).val = s.val by scalar_tac]
      exact Nat.mod_eq_of_lt (by show _ < 2 ^ 128; omega)
    step as ⟨z, hz⟩
    step as ⟨w, hw⟩
    refine ⟨_, ?_, by rw [hw]⟩
    rw [UScalar.cast_val_eq, hz, ew, Nat.shiftRight_eq_div_pow, Nat.mul_comm (2 ^ r.val), ← es]
    show s.val * 2201172575746 / 2 ^ 64 % 2 ^ 32 = s.val / 8380417
    have top : s.val / 8380417 ≤ 8192 := by omega
    have e := Nat.div_add_mod s.val 8380417
    have l := Nat.mod_lt s.val (show 0 < 8380417 by norm_num)
    generalize s.val / 8380417 = m, s.val % 8380417 = ρ at *
    rw [Nat.div_eq_of_lt_le (k := m) (by omega) (by omega)]
    omega
  · intro it it' y nx
    simp [commit.tops_loop.body, nx]
  · refine List.ext_getElem (by simp [l]) fun i h1 h2 => ?_
    have hi : i < x.val.length := by simpa [l] using h1
    have := e i (by simpa using hi)
    rw [getElem!_pos y.val i (by omega), getElem!_pos x.val i hi] at this
    simpa only [nats, List.getElem_map] using this

theorem top_lt {r d : ℕ} (h : d < q) : 2 ^ r * d / q < 2 ^ r :=
  Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm q]; exact Nat.mul_lt_mul_of_pos_left h (Nat.two_pow_pos _))
theorem cut_digits : commit.levers.DIGITS.val = 8 := by simp [commit.levers.DIGITS]
theorem put_spec (W : Words64) (wide : zeroize.Zeroizing (alloc.vec.Vec U32)) (narrow : Slice U32) (r : Usize) (out : alloc.vec.Vec U8)
    (hw : ∀ y ∈ nats wide.val.val, y < q) (lw : wide.val.val.length ≤ 1280) (ln : narrow.val.length ≤ 1536) (hr : r.val ≤ 13)
    (hn : ∀ c ∈ narrow.val, c.val < 2 ^ r.val) (ho : out.val.length < 2 ^ 55) : commit.levers.put wide narrow r out ⦃ o =>
      bytes o.val = bytes out.val ++ pack 8 ((nats wide.val.val).map fun d => 2 ^ 8 * d / q) ++ pack r.val (nats narrow.val) ⦄ := by
  have eight := cut_digits
  simp only [commit.levers.put, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, lift, bind_tc_ok,
    alloc.vec.Vec.deref_mut, uncurry_apply_pair]
  refine spec_bind (tops_spec _ _ (by omega) hw) fun s es => ?_
  have es : nats s.val = (nats wide.val.val).map fun d => 2 ^ 8 * d / q := by rw [es, eight]; rfl
  have ls : s.val.length ≤ 1280 := by rw [← nats_length, es, List.length_map, nats_length]; exact lw
  step
  step
  refine spec_bind (put_values_spec W out _ _ (by omega) (by rw [deref_val, vec_mk_val]; omega) (by omega) fun c hc => ?_) fun o e => ?_
  · rw [deref_val, vec_mk_val] at hc
    have hc : c.val ∈ nats s.val := List.mem_map_of_mem hc
    rw [es] at hc
    obtain ⟨d, hd, e⟩ := List.mem_map.1 hc
    rw [eight, ← e]; exact top_lt (hw d hd)
  replace e : bytes o.val = bytes out.val ++ pack 8 (nats s.val) := by simpa only [deref_val, vec_mk_val, eight] using e
  have lo := congrArg List.length e
  simp only [List.length_append, bytes_length, pack, le, List.length_map, List.length_range, nats_length] at lo
  exact spec_mono (put_values_spec W o narrow r (by omega) (by omega) (by omega) hn) fun o' e' => by rw [e', e, es]

theorem streams_spec (sh : Share) (layer : Slice (Array U8 32#usize)) (g : Digest) (hl : layer.val.length = sh.group.profile.n.val) :
    commit.streams sh layer g ⦃ s => Pads s.val sh.group.profile.n.val (commitTape sh (layer.val.map (bytes ·.val)) (bytes g.val)) fun _ => 0 ⦄ := by
  have := layer.property
  unfold commit.streams commit.streams_loop
  refine index_loop _ (fun k (s : alloc.vec.Vec mldsa.keccak.Stream) =>
    Pads s.val k (commitTape sh (layer.val.map (bytes ·.val)) (bytes g.val)) fun _ => 0) _ _ _ _ (by simp) ⟨rfl, fun _ h => by simp at h⟩ ?_ ?_
  · intro l it it' s hl' nx hs
    simp only [commit.streams_loop.body, nx, bind_tc_ok, lift]
    have ends : (if sh.me < l then ok (Array.make 2#usize [UScalar.cast .U8 sh.me, UScalar.cast .U8 l])
        else ok (Array.make 2#usize [UScalar.cast .U8 l, UScalar.cast .U8 sh.me]) : Result (Array U8 2#usize)) ⦃ e =>
        bytes e.val = le 1 (min sh.me.val l.val) ++ le 1 (max sh.me.val l.val) ⦄ := by
      split
      · rw [spec_ok, min_eq_left (by scalar_tac), max_eq_right (by scalar_tac), ← cast8, ← cast8]; rfl
      · rw [spec_ok, min_eq_right (by scalar_tac), max_eq_left (by scalar_tac), ← cast8, ← cast8]; rfl
    refine spec_bind ends fun e he => ?_
    step as ⟨key, hkey⟩
    refine spec_bind (prf_spec key "frazil/commit" _ ⟨by decide +kernel, by decide +kernel⟩) fun st hst => ?_
    have ls := hs.1
    step as ⟨s', hs'⟩
    refine ⟨_, rfl, by simp [hs', ls], fun k hk => ?_⟩
    simp only [hs', List.getElem_append]
    split
    · exact hs.2 k _
    · obtain rfl : k = l.val := by simp [hs'] at hk; omega
      rw [List.getElem_singleton, commitTape, getElem!_pos _ _ (by simp; omega), List.getElem_map, ← hkey, List.append_assoc _ (le 1 _), ← he]
      simpa [joined, parts, Array.make] using hst
  · intro it it' s nx hs
    simp only [commit.streams_loop.body, nx, bind_tc_ok, spec_ok]
    exact ⟨s, rfl, hs⟩

/-- The product with A, on polynomials that hold x. -/
theorem times_flat (g : Group) (hg : GroupOn Served g) (y out : Slice Refine.Mldsa.Poly) (v : List U32) (x : Vec 5 Common.Fq) (hv : Below Common.q v x)
    (ly : y.val.length = 5) (ey : ∀ i < 5, ∀ k < 256, (y.val[i]!).val[k]! = v[256 * i + k]!) (lo : out.val.length = 6) :
    mldsa.ring.Matrix.times g.a y out ⦃ s => s.val.length = 6 ∧ Below Common.q (s.val.flatMap (·.val)) ((matrix g).app x) ⦄ := by
  obtain ⟨lv, ev⟩ := View.below_get.1 hv
  have ex : Fips204.flat (Refine.Mldsa.vq y.val 5) = x := funext fun n => by
    have := n.isLt
    simp only [Fips204.flat, Refine.Mldsa.vq, Refine.Mldsa.rq, Fin.getElem_fin, Vector.getElem_ofFn, Fin.coe_divNat, Fin.coe_modNat]
    rw [ey _ (by omega) _ (by omega), Nat.div_add_mod, ev n, ZMod.natCast_zmod_val]
  have red : Refine.Mldsa.AllRed y.val 5 := ⟨ly.ge, fun i hi k hk => by
    rw [ey i hi k hk]; exact (ev ⟨256 * i + k, by omega⟩).trans_lt (ZMod.val_lt _)⟩
  refine spec_mono (Refine.Mldsa.times_spec g.a (hat g) y _ hg.matrix.2 red lo.ge) fun s ⟨hr, hs, same⟩ => ?_
  have ls : s.val.length = 6 := same.1.trans lo
  refine ⟨ls, View.below_get.2 ⟨by rw [(View.flat_get _).1, ls], fun n => ?_⟩⟩
  have := n.isLt
  have e := congrFun (congrArg Fips204.flat hs) n
  rw [Fips204.matrixVectorNTT_intt, Fips204.flat_matrixVector, ex] at e
  have e2 : (matrix g).app x n = ((s.val[n.val / 256]!).val[n.val % 256]!.val : Common.Fq) := by
    refine Eq.trans ?_ (e.symm.trans ?_)
    · simp only [Common.Mat.app, matrix]
      refine Finset.sum_congr rfl fun j _ => congrArg (fun a => Common.ringMul a _ j _) (funext fun k => ?_)
      simp only [Fips204.toMat, Fips204.untransform, Fin.getElem_fin, Vector.getElem_map, Vector.get_eq_getElem]
    · simp only [Fips204.flat, Refine.Mldsa.vq, Refine.Mldsa.rq, Fin.getElem_fin, Vector.getElem_ofFn, Fin.coe_divNat, Fin.coe_modNat]
  rw [(View.flat_get _).2 _ (by omega), e2, ZMod.val_natCast, Nat.mod_eq_of_lt (hr.2 _ (by omega) _ (by omega))]
theorem image_spec (sh : Share) (x : items.Nonce) (hg : GroupOn Served sh.group) (hx : Sized 1280 q x.mask.val) :
    commit.image sh.group x.mask.deref ⦃ r => r.val.val.length = 6 ∧ nats (r.val.val.flatMap (·.val)) = image sh x ⦄ := by
  have big := usize_big
  have lv := hx.1
  have hv : Below Common.q x.mask.val (n := 5 * 256) fun k => ((nats x.mask.val)[k.val]! : Common.Fq) := View.below_get.2 ⟨lv, fun i => by
    rw [ZMod.val_natCast, Gr.nats_at, Nat.mod_eq_of_lt (low_of (fun y hy => by
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy; exact hx.2 z hz) _)]⟩
  unfold commit.image
  dsimp only
  have zeros (n : Usize) : alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneU32) (Array.repeat 256#usize 0#u32) n
      ⦃ v => v.val.length = n.val ⦄ := by
    have : (core.clone.CloneArray 256#usize core.clone.CloneU32).clone (Array.repeat 256#usize 0#u32) = ok (Array.repeat 256#usize 0#u32) := by
      obtain ⟨r, e, rfl⟩ := spec_imp_exists (core.array.CloneArray.clone_spec core.clone.CloneU32 (Array.repeat 256#usize 0#u32) fun _ _ => rfl)
      exact e
    step as ⟨v, hv⟩
    simp [hv]
  refine spec_bind (zeros _) fun m lm => ?_
  simp only [zeroize.Zeroizing.new, bind_tc_ok]
  refine spec_bind (zeros _) fun o lo => ?_
  have lm : m.val.length = 5 := lm
  simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, lift, bind_tc_ok,
    alloc.vec.Vec.deref_mut, uncurry_apply_pair, core.slice.SliceArray.as_flattened_mut, core.slice.SliceArray.as_flattened]
  rw [dif_pos (by rw [(View.flat_get _).1]; show 256 * m.val.length ≤ _; omega)]
  simp only [bind_tc_ok, uncurry_apply_pair]
  step with core.slice.Slice.copy_from_slice.step_spec as ⟨s2, h2⟩
  · rw [Slice.length, Slice.length, Slice.from_val, (View.flat_get _).1, deref_val, lv]; show 256 * m.val.length = _; omega
  refine spec_bind (times_flat sh.group hg _ _ x.mask.val _ hv (by rw [deref_val, vec_mk_val, Slice.from_val, List.length_mapIdx]; exact lm) (fun i hi k hk => ?_) lo) fun s ⟨ls, es⟩ => (spec_ok _).2 ⟨ls, es⟩
  rw [deref_val, vec_mk_val, Slice.from_val, getElem!_pos _ i (by rw [List.length_mapIdx]; exact hi.trans_eq lm.symm), List.getElem_mapIdx, dif_pos (by simp [h2]; omega)]
  simp [h2, hk]

variable [X : Ext]
theorem both_spec {aes τ t h u} (hX : Real X aes) (sh : Share) (x : items.Nonce) (a : Usize) (seed : Digest) (pads : Slice mldsa.keccak.Stream)
    (out : alloc.vec.Vec U8) (hs : ShareOn Served sh) (hx : FitNonce sh.group.profile sh.me.val τ a.val x) (ha : a.val < 2 ^ 32)
    (hp : Pads pads.val sh.group.profile.n.val t h) (ho : out.val.length < 2 ^ 55) (e : attemptMessage sh t x a.val (bytes seed.val) h = some u) :
    commit.both sh (x, a) seed pads out ⦃ pads' out' => Pads pads'.val sh.group.profile.n.val t u.2 ∧ bytes out'.val = bytes out.val ++ u.1 ∧
      u.1.length = commitBytes sh.group.profile a.val sh.me.val ⦄ := by
  have row := hs.group.row
  have sz := row.sizes
  have dg := row.digits_le
  have big := usize_big
  obtain ⟨y, hy, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 e
  have inputs (i : ℕ) (hi : i < 2) (wire : List U32) (l : wire.length = places i) (w : Low wire) :
      Inputs sh x i wire [] (noiseOf sh (bytes seed.val) i) :=
    ⟨hX.words, row, hs.me, hi, hx.slot ▸ Nat.mod_lt _ (by omega), (hx.points i hi).1, ⟨l, w⟩, fun _ h => absurd h (Nat.not_lt_zero _), fun _ => noise_lt row hi _ _ _⟩
  unfold commit.both
  refine spec_bind (image_spec sh x hs.group hx.mask) fun m ⟨lm, eim⟩ => ?_
  refine spec_bind (terms_spec (u := y) hX sh x a 0#usize x.mask.deref seed pads (inputs 0 (by omega) _ (by rw [deref_val]; exact hx.mask.1)
    (low_of fun y hy => by rw [deref_val] at hy; obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy; exact hx.mask.2 z hz)) ha hp
    (by rw [deref_val]; exact hy)) fun ⟨wide, pads1⟩ ⟨w1, w2, w3, w4⟩ => ?_
  simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, lift, bind_tc_ok,
    alloc.vec.Vec.deref_mut, uncurry_apply_pair, core.slice.SliceArray.as_flattened]
  have lf := (View.flat_get m.val.val).1
  rw [dif_pos (by rw [deref_val, lf]; omega), bind_tc_ok]
  refine spec_bind (terms_spec (u := z) hX sh x a 1#usize _ seed pads1 (inputs 1 (by omega) _ (by rw [Slice.from_val, deref_val, lf, lm]; rfl)
    (low_of fun y hy => by
      rw [Slice.from_val, deref_val, eim] at hy
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hy
      exact ZMod.val_lt _)) ha w2 (by rw [Slice.from_val, deref_val, eim]; exact hz)) fun ⟨narrow, pads2⟩ ⟨n1, n2, n3, n4⟩ => ?_
  simp only [uncurry_apply_pair]
  refine spec_bind (tops_spec _ _ dg.2.1 (n1 ▸ n3)) fun s es => ?_
  have es : nats s.val = z.1.map fun d => 2 ^ sh.group.profile.digits.val * d / q := by rw [es]; exact congrArg _ n1
  have h0 : _ ≤ 1280 := sent_le (a := 0) (x := a.val) (j := sh.me.val) row
  have h1 : _ ≤ 1536 := sent_le (a := 1) (x := a.val) (j := sh.me.val) row
  have w4 : y.1.length = (sentPlaces sh.group.profile 0 a.val sh.me.val).length := w4
  have n4 : z.1.length = (sentPlaces sh.group.profile 1 a.val sh.me.val).length := n4
  have plen (w : ℕ) (l : List ℕ) : (pack w l).length = (l.length * w + 7) / 8 := by simp [pack]
  have low : ∀ c ∈ s.val, c.val < 2 ^ sh.group.profile.digits.val := fun c hc => by
    have hc : c.val ∈ nats s.val := List.mem_map_of_mem hc
    rw [es] at hc
    obtain ⟨d, hd, e⟩ := List.mem_map.1 hc
    exact e ▸ top_lt (n3 d hd)
  have ls : s.val.length ≤ 1536 := by rw [← nats_length, es, List.length_map]; omega
  rw [pulls_cut, bind_tc_ok]
  split
  · have c : Pulls sh.group.profile 3 := of_decide_eq_true ‹_›
    refine spec_bind (put_spec hX.words wide _ _ out (w1 ▸ w3) (by rw [← nats_length, w1]; omega) (by rwa [deref_val, vec_mk_val]) (by omega)
      (by rwa [deref_val, vec_mk_val]) ho) fun o e => (spec_ok _).2 ⟨n2, ?_, ?_⟩
    · rw [e, deref_val, w1, if_pos c, List.append_assoc, ← es]; rfl
    · rw [if_pos c, List.length_append, plen, plen, List.length_map, List.length_map, w4, n4, commitBytes, wideBytes, if_pos c]; omega
  have c : ¬ Pulls sh.group.profile 3 := by simpa using ‹¬ decide (Pulls sh.group.profile 3) = true›
  rw [if_neg c]
  step
  step
  refine spec_bind (put_values_spec hX.words out _ 23#usize (by omega) (by rw [deref_val, ← nats_length, w1]; omega) (by simp) fun c hc => ?_)
    fun o ho' => ?_
  · rw [deref_val] at hc
    exact (w3 _ (w1 ▸ List.mem_map_of_mem hc)).trans (by decide)
  rw [deref_val, w1] at ho'
  have lo := congrArg List.length ho'
  rw [List.length_append, bytes_length, bytes_length, plen] at lo
  have lo : o.val.length = out.val.length + (y.1.length * 23 + 7) / 8 := lo
  refine spec_bind (put_values_spec hX.words o _ sh.group.profile.digits (by omega)
    (by rw [deref_val, vec_mk_val]; omega) (by omega) (by rwa [deref_val, vec_mk_val])) fun o' ho'' => ?_
  have ho'' : bytes o'.val = bytes o.val ++ pack sh.group.profile.digits.val (nats s.val) := by simpa only [deref_val, vec_mk_val] using ho''
  rw [es, ho', List.append_assoc] at ho''
  exact (spec_ok _).2 ⟨n2, ho'', by rw [List.length_append, plen, plen, List.length_map, w4, n4, commitBytes, wideBytes, if_neg c]⟩
end Commit
open Commit
variable [X : Ext]

theorem commit_send_spec {aes τ b} (hX : Real X aes) (sh : Share) (layer : Slice (Array U8 32#usize)) (g : Digest) (nonces : Slice items.Nonce)
    (fresh : Array U8 48#usize) (out : alloc.vec.Vec U8) (hs : ShareOn Served sh) (hl : layer.val.length = sh.group.profile.n.val)
    (hn : nonces.val.length ≤ 2 ^ 16) (ho : out.val.length < 2 ^ 50)
    (hx : ∀ a (h : a < nonces.val.length), FitNonce sh.group.profile sh.me.val τ a nonces.val[a])
    (hb : commitMessage sh (layer.val.map (bytes ·.val)) (bytes g.val) (bytes fresh.val) nonces.val = some b) :
    commit.send sh layer (g, nonces) fresh out ⦃ r => bytes r.val = bytes out.val ++ b ∧
      b.length = ∑ a ∈ Finset.range nonces.val.length, commitBytes sh.group.profile a sh.me.val ⦄ := by
  obtain ⟨u, e, rfl⟩ := Option.map_eq_some_iff.1 hb
  set t := commitTape sh (layer.val.map (bytes ·.val)) (bytes g.val)
  set f := fun (s : Bytes × Heads) (x : items.Nonce × ℕ) => (attemptMessage sh t x.1 x.2
    (x.1.seed.elim (freshSeed sh "frazil/noise" (bytes fresh.val) (bytes g.val) x.2) (bytes ·.val)) s.2).map fun r => (s.1 ++ r.1, r.2) with hf
  unfold commit.send
  refine spec_bind (streams_spec sh layer g hl) fun pads hp => ?_
  unfold commit.send_loop
  refine index_loop _ (fun k (s : alloc.vec.Vec U8 × alloc.vec.Vec mldsa.keccak.Stream) => ∃ y,
    (nonces.val.zipIdx.take k).foldlM f ([], fun _ => 0) = some y ∧ bytes s.1.val = bytes out.val ++ y.1 ∧ Pads s.2.val sh.group.profile.n.val t y.2 ∧
    y.1.length = ∑ a ∈ Finset.range k, commitBytes sh.group.profile a sh.me.val ∧ y.1.length ≤ k * 2 ^ 13) _ _ _ _ (by simp)
    ⟨_, rfl, by simp, hp, rfl, le_rfl⟩ ?_ ?_
  · rintro k it it' ⟨o, s⟩ hk nx ⟨y, hy, h1, h2, h3, h4⟩
    dsimp only at h1 h2
    have hk : k.val < nonces.val.length := by simpa using hk
    obtain ⟨y', hy'⟩ := foldlM_prefix (List.take_prefix (k.val + 1) _) e
    have cut : nonces.val.zipIdx.take (k.val + 1) = nonces.val.zipIdx.take k.val ++ [(nonces.val[k.val], k.val)] := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by simpa using hk)]; simp
    have step' := hy'
    rw [cut, foldlM_concat, hy, Option.bind_some] at step'
    obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.1 step'
    simp only [commit.send_loop.body, nx, bind_tc_ok]
    step as ⟨n, en⟩
    refine spec_bind (Pₘ := fun seed : Digest => bytes seed.val =
      nonces.val[k.val].seed.elim (freshSeed sh "frazil/noise" (bytes fresh.val) (bytes g.val) k.val) (bytes ·.val)) ?_ fun seed hseed => ?_
    · rw [← en]
      rcases n.seed with _ | z
      · exact commit_seed_spec sh "frazil/noise" fresh g k ⟨by decide +kernel, by decide +kernel⟩
      · exact (spec_ok _).2 rfl
    simp only [zeroize.Zeroizing.new, bind_tc_ok]
    step as ⟨x, ex⟩
    simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, lift, bind_tc_ok, alloc.vec.Vec.deref_mut, uncurry_apply_pair]
    have lo := congrArg List.length h1
    rw [List.length_append, bytes_length, bytes_length] at lo
    refine spec_bind (both_spec (u := r) hX sh x k seed _ o hs (ex ▸ hx _ hk) (by omega) h2 (by omega) (by rw [hseed, ex]; exact hr))
      fun ⟨s', o'⟩ ⟨g1, g2, g3⟩ => (spec_ok _).2 ⟨_, rfl, _, hy', by rw [g2, h1, List.append_assoc], g1, ?_, ?_⟩
    · rw [List.length_append, Finset.sum_range_succ, h3, g3]
    · have := commitBytes_lt hs.group.row k.val sh.me.val
      rw [List.length_append, g3]; omega
  · rintro it it' ⟨o, s⟩ nx ⟨y, hy, h1, -, h3, -⟩
    rw [List.take_of_length_le (by simp), e] at hy
    obtain rfl := Option.some.inj hy
    simp only [commit.send_loop.body, nx, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, h1, h3⟩

end Refine.Frazil.Proof
