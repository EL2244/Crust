import Refine.GlazeJoined.Proof.Prove.Close
/-! # The witness -/
noncomputable section
namespace Refine.GlazeJoined.Prover
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze_joined Classical Finset
open Common (Bytes)
open Mldsa (Gives read)
open Glaze (F Four Flow Runs Words64 Holds Canon cshake fp fourOf ip text strs stream digest two eight rounded roundedUp)
open Glaze.Argument (After Fps used eval)
open glaze_proof.field (Fp)
open Rust.Scalar
attribute [local irreducible] Glaze.Runs

attribute [local irreducible] shellT kcT fT partT valsT valuesT Has leafPlaces laterPlaces phiT before
theorem entries_get (x : Leaf) (h : x.a.length = 257) (i : Fin 4) : x.entries.getD (259 + i) 0 = x.e i ∧ x.entries.getD (263 + i) 0 = x.mu i := by
  have l : (residues x.a).length = 257 := by simpa [residues] using h
  unfold Leaf.entries
  generalize residues x.a = A at l
  constructor
  · rw [List.getD_append _ _ _ _ (by simp; omega), List.getD_append_right _ _ _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega)]
    simp [l, -List.ofFn_succ]
  · rw [List.getD_append_right _ _ _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega)]
    simp [l, -List.ofFn_succ]
theorem start_has (z v : List Fp) (b : relation.Block) (hb : Words b.nu.val) (z1 : z.length = 256) (z2 : Words z)
    (z3 : (z.take 128).map fp = hat (ints b.kappa.val)) (hv : v = .replicate 833 Fp.ZERO) : ∃ g, Has ((v.setSlice! 0 (z.take 128)).setSlice! 128 b.nu.val) 833 g ∧
      (∀ i < 128, g i = (hat (blockOf b).kappa).getD i 0) ∧ ∀ j : Fin 4, g (128 + j) = (blockOf b).nu j := by
  have lz : (z.take 128).length = 128 := by rw [List.length_take, z1]; rfl
  have lv : v.length = 833 := by rw [hv, List.length_replicate]
  have e := two_slices v (z.take 128) b.nu.val (by simp only [lz, lv, b.nu.property]; decide)
  rw [lz] at e
  have h := (Holds.append ⟨fun w m => z2 w (List.mem_of_mem_take m), z3⟩ (four_holds _ hb)).append
    (Holds.drop (show Holds v (.replicate 833 0) from hv ▸ Holds.replicate _ Glaze.zero_canon Glaze.zero_fp) (128 + b.nu.val.length))
  have k := Has.of h
  rw [← h.length, ← e, List.length_setSlice!, List.length_setSlice!, lv] at k
  refine ⟨_, k, fun i hi => ?_, fun j => ?_⟩
  · rw [List.append_assoc, List.getD_append _ _ _ _ (by rw [hat_len]; omega)]; rfl
  · rw [List.getD_append _ _ _ _ (by simp [hat_len]; omega), List.getD_append_right _ _ _ _ (by rw [hat_len]; omega), hat_len,
      List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
    simp [blockOf]
theorem small_byte (x y : U8) : (UScalar.cast .U64 (x ||| y)).val / 32 = 0 ↔ x.val < 32 ∧ y.val < 32 := by
  have : (UScalar.cast .U64 (x ||| y)).val = x.val ||| y.val := by simp
  rw [this, Nat.div_eq_zero_iff_lt (by norm_num)]
  exact ⟨fun h => ⟨Nat.lt_of_le_of_lt Nat.left_le_or h, Nat.lt_of_le_of_lt Nat.right_le_or h⟩, fun h => Nat.or_lt_two_pow (n := 5) h.1 h.2⟩
theorem shuffle {a b c d e f g : Prop} : ((((a ∧ b) ∧ c ∧ d) ∧ e) ∧ f) ∧ g ↔ (a ∧ b ∧ c ∧ d ∧ f ∧ g) ∧ e := by tauto
theorem has_range (g : ℕ → F) {v : List Fp} {n : ℕ} (h : Holds v ((List.range n).map g)) : Has v n g := by
  have := Has.of h
  rw [List.length_map, List.length_range] at this
  exact this.congr fun i hi => by rw [List.getD_eq_getElem _ _ (by simpa using hi)]; simp

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
theorem witness_spec {s L} (hs : InputOk s L) (hf : (input s).Formed) (b : relation.Block) (hb : Words b.nu.val) (x) (hx : LeafOk x) (radius : I64) :
    relation.witness s b x radius ⦃ w off => (off.val = 0 ↔ Fits (blockOf b) (input s) (leafOf x) radius.val) ∧ (off.val = 0 →
      Agrees L w.val.val (valuesT L (blockOf b) (input s) (leafOf x) radius.val) ∧ Glaze.sq (ints x.a.val) ≤ 4101 ^ 2) ⦄ := by
  have t := test_facts hs.1
  have P := places
  have big := usize_big
  have la : (leafOf x).a.length = 257 := by simp [leafOf]
  obtain ⟨f1, -, -, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15⟩ := id hf
  simp only [input, numbersOf] at f1 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  unfold relation.witness
  simp only [zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, lift, bind_tc_ok, uncurry_apply_pair, core.hint.black_box]
  step with end_spec hs.1 as ⟨n, en⟩
  step with alloc.vec.from_elem_spec _ _ n (clone_fp _) as ⟨v, ev, lv⟩
  step as ⟨u, bk, u1, u2, u3⟩
  step with kappa_hat_spec b.kappa as ⟨z, z1, z2, z3⟩
  step as ⟨w, w1, w2⟩
  step as ⟨w', ew⟩
  have l1 : (bk w').val.length = 833 := by rw [u3, List.length_setSlice!]; exact lv.trans en
  step as ⟨q, bk2, q1, q2, q3⟩
  step as ⟨q', eq⟩
  obtain ⟨g0, h0, g01, g02⟩ := start_has z.val.val v.val b hb z1 z2 z3 (en ▸ ev)
  have h0 : Has (bk2 q').val 833 g0 := by rw [q3, eq, vec_slice, u3, ew, w1, P.1, to_slice_val]; exact h0
  generalize bk2 q' = v0 at h0
  clear q1 q2 q3 eq l1 w1 w2 ew u1 u2 u3 ev lv z1 z2 z3
  step with entries_spec x hx as ⟨zz, e1, e2⟩
  obtain ⟨leaf⟩ := zz
  try dsimp only at e1 e2 ⊢
  step with leaf_loop v0 leaf h0 ⟨e1, e2⟩ as ⟨zz, h1⟩
  obtain ⟨v1⟩ := zz
  try dsimp only at h1 ⊢
  have le : leafPlaces.length = (leafOf x).entries.length := by rw [leaf_len, ← e1.length, e2]
  have g11 (i : ℕ) (hi : i < 267) := fold_zip leafPlaces (leafOf x).entries g0 leaf_nodup le i (by rwa [leaf_len])
  have g12 (p : ℕ) (hp : p ∉ leafPlaces) := fold_other (leafPlaces.zip (leafOf x).entries) g0 p fun m => hp (zip_fst _ _ _ m)
  generalize List.foldl _ g0 _ = g1 at h1 g11 g12
  have gE (p : Fin 4) : g1 (264 + p) = (leafOf x).e p ∧ g1 (529 + p) = (leafOf x).mu p := by
    rw [← (leaf_get p p.2).1, ← (leaf_get p p.2).2, g11 _ (by omega), g11 _ (by omega)]; exact entries_get _ la p
  step as ⟨j0, ej0⟩
  step as ⟨j1, ej1⟩
  step as ⟨i4, e4⟩
  step as ⟨i6, e6⟩
  step with linked_spec hs (alloc.vec.Vec.deref v1) (by rw [deref_val]; exact h1) as ⟨i9, e9⟩
  have e9 : i9.val = 0 ↔ Links (blockOf b) (input s) (leafOf x) := by
    rw [e9]
    refine forall_congr' fun j => ?_
    have k (i : ℕ) (hi : i < 132) : g1 i = g0 i := g12 i fun m => by have := (leaf_mem i).1 m; omega
    rw [(gE j).2, k _ (by omega), g02, sum_congr rfl fun p _ => by rw [(gE p).1],
      sum_congr (s₁ := range 128) rfl fun i hi => by rw [k i (by have := mem_range.1 hi; omega), g01 i (mem_range.1 hi)]]
  step with norm_loop x.a _ as ⟨off1, norm, o1, hn⟩
  step with kappa_loop b.kappa off1 as ⟨off2, o2⟩
  have o2 : off2.val = 0 ↔ Base (blockOf b) (leafOf x) radius.val ∧ Links (blockOf b) (input s) (leafOf x) := by
    have a : (UScalar.cast .U64 i4).val = 0 ↔ j0.val < 32 ∧ j1.val < 32 := by
      rw [← small_byte, show (UScalar.cast .U64 i4).val = i4.val by simp, e4, Nat.shiftRight_eq_div_pow]; simp
    have c : i6.val = 0 ↔ 0 ≤ radius.val ∧ radius.val < 2 ^ 15 := by rw [e6, shr_eq]; omega
    rw [o2, o1, or_zero, or_zero, a, hcast_zero, c, e9, ej0, ej1]
    simp only [Base, leafOf, blockOf, getElem!_pos x.j.val 0 (by simp), getElem!_pos x.j.val 1 (by simp)]
    exact shuffle
  clear o1 e9 e4 e6
  simp only [alloc.vec.Vec.deref_mut, uncurry_apply_pair]
  step with shell_spec hs x v1.slice (g := g1) h1 as ⟨lo, hi, s8, p1, p2, p3, h2⟩
  step with whole_spec b.kappa as ⟨z1, ez⟩
  have c1 : Glaze.Small 1 (ip s.c) := fun v m => by have := f15 v m; omega
  step with Glaze.mul_sparse_small s.c z1.val 32 (by omega) c1 (ez ▸ adjoined_small fun v m => by
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 m; have := bnd32 y; rw [abs_lt]; omega) as ⟨kc, ek, _⟩
  have ek' : ints kc.val = kcT (blockOf b) (input s) := by rw [← Glaze.ip_toList, ek, ez]; unfold kcT; rfl
  step with rotate_spec (alloc.vec.Vec.deref s.rotation) x.a (by simpa using f1) as ⟨zz, ef⟩
  obtain ⟨f⟩ := zz
  try dsimp only at ef ⊢
  have ef : ints f.val = fT (input s) (leafOf x) := by rw [ef, deref_val]; unfold fT; rfl
  have lf : f.val.length = 257 := by have := congrArg List.length ef; unfold fT at this; simpa using this
  have fb := f_any s x
  have bb : 0 ≤ s.numbers.b.val * s.numbers.b.val ∧ s.numbers.b.val * s.numbers.b.val ≤ 45200 * 45200 := ⟨by positivity, by nlinarith⟩
  step as ⟨room, er⟩
  step with room_loop kc f lf room (by rw [abs_le]; omega) as ⟨room1, inner, r1, r2⟩
  step as ⟨i10, e10⟩
  have v13 := (sign_and (not_sign (e10.trans (shr_sign _ rfl))) room1).2
  have b13 := bnd64 room1
  have v14 : (IScalar.hcast .U128 (room1 &&& ~~~i10)).val = room1.val.toNat := by
    rw [IScalar.hcast_val_eq, v13]; simp only [UScalarTy.numBits]; split <;> omega
  step as ⟨i15, e15⟩
  have b15 : i15.val < 2 ^ 32 := by rw [e15, v14, Nat.sqrt_lt']; omega
  have vp : (UScalar.hcast .I64 i15).val = i15.val := by rw [UScalar.hcast_val_eq]; exact bmod_id' (n := 63) (by omega)
  have ep : (UScalar.hcast .I64 i15).val = room1.val.sqrt := by rw [vp, e15, v14]; rfl
  generalize UScalar.hcast .I64 i15 = pad at vp ep
  step as ⟨y6, ey⟩
  have e6 : y6.val = (fT (input s) (leafOf x))[256]! := by rw [← ef, ints_get _ _ (by omega), ey]
  have C : relation.CUT_BITS.val = 20 := by simp [relation.CUT_BITS]
  step as ⟨i19, e19⟩
  step as ⟨c19, ec⟩
  have vc : c19.val = 2 ^ 19 := by rw [ec, e19, C, shl64 _ _ (by simp)]; simp
  step as ⟨n1, en1⟩
  rw [C] at en1
  have bn : |n1.val| ≤ 2 ^ 43 := by
    have := bnd64 (core.num.I64.wrapping_add (core.num.I64.wrapping_add inner (core.num.I64.wrapping_mul pad y6)) c19)
    rw [en1, shr_eq, abs_le]; omega
  step with residues_spec s.c.to_slice (fun v m => by
    have := f15 v.val (by rw [← Vector.mem_toList_iff, Glaze.ip_toList]; exact List.mem_map_of_mem (by simpa using m)); omega) as ⟨v10, e10'⟩
  step with at_roots_spec v10 _ e10' (by simp [residues]) as ⟨c, hc⟩
  step as ⟨s11, e11, l11⟩
  step with residues_spec s11 (fun v m => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (List.mem_of_mem_take (show v ∈ f.val.take 256 by rw [e11] at m; exact m))
    have := fb i; rwa [← ef, ints_get _ _ hi] at this) as ⟨v12, e12⟩
  step with at_roots_spec v12 _ e12 (by simpa [residues] using l11) as ⟨phi, hphi⟩
  step as ⟨k256, k1, k2⟩
  step with Glaze.inverse_spec k256 k1 as ⟨part, c2, vpart⟩
  step with phi_loop ⟨s8⟩ c phi part h2 (has_range _ hc) (has_range _ hphi) c2 as ⟨zz, h5⟩
  obtain ⟨v5⟩ := zz
  try dsimp only at h5 ⊢
  replace h5 := h5.congr (g' := fun p => if 136 ≤ p ∧ p < 264 then phiT (input s) (leafOf x) (p - 136) else
      Function.update (fun p => if L.bits + 17 ≤ p ∧ p < L.bits + 80 then if p - (L.bits + 17) = shellT (input s) (leafOf x) then 1 else 0 else g1 p) 270
        (if firstT (input s) (leafOf x) = 31 then 1 else 0) p) fun p _ => by
    split
    · unfold phiT
      rw [zeta_inv _ (by omega), vpart, k2, div_eq_mul_inv, ← ef, e11, to_slice_val, ← Glaze.ip_toList]
      simp only [ints, List.slice, List.drop_zero, List.map_take, Nat.sub_zero]; rfl
    · unfold shellT; rfl
  clear hc hphi e12 e10' h2 vpart k1 k2 e11 l11 c2 v13 v14 e15 b13 e10 h1 h0 g12 g01 g02 e1 e2
  have vr := and_low' radius 32767#i64 (k := 15) (by simp) rfl
  step with Glaze.from_i64_spec (radius &&& 32767#i64) (by rw [vr, abs_lt]; omega) as ⟨r, cr, er'⟩
  step with Glaze.from_i64_spec pad (by rw [abs_lt]; omega) as ⟨x2, c3, e2'⟩
  step as ⟨y6', ey'⟩
  have : y6' = y6 := ey'.trans ey.symm
  subst this
  step with Glaze.from_i64_spec y6' (e6 ▸ fb 256) as ⟨x3, c4, e3'⟩
  step with Glaze.from_i64_spec n1 (by omega) as ⟨x4, c5, e4'⟩
  have l5 : v5.val.length = 833 := by unfold Has at h5; exact h5.1
  step as ⟨_, b1, _, eb1⟩
  subst eb1
  step as ⟨_, b2, _, eb2⟩
  subst eb2
  step as ⟨_, b3, _, eb3⟩
  subst eb3
  step as ⟨_, b4, _, eb4⟩
  subst eb4
  have h9 := (((Has.vset h5 relation.at.PAD c3 e2').vset relation.at.RADIUS cr er').vset relation.at.LAST c4 e3').vset relation.at.N1 c5 e4'
  generalize alloc.vec.Vec.set _ relation.at.N1 x4 = w9 at h9
  rw [P.2.1, P.2.2.1, P.2.2.2.2.2.1, P.2.2.2.2.2.2.1, vr, e6] at h9
  replace h9 : Has w9.val 833 (before L (input s) (leafOf x) g1 pad.val (radius.val % 2 ^ 15) (fT (input s) (leafOf x))[256]! n1.val) := by
    unfold before; exact h9
  clear h5
  have l9 : w9.val.length = 833 := by unfold Has at h9; exact h9.1
  step with Glaze.from_i64_spec s.numbers.constant (by omega) as ⟨x5, c6, e5'⟩
  step with Glaze.from_i64_spec s.numbers.m0 (by rw [abs_lt]; omega) as ⟨x6, c7, e6'⟩
  step as ⟨x7, e7⟩
  have h7 := e7 ▸ h9.get (i := relation.at.N1.val) (by omega)
  replace h7 : Canon x7 ∧ fp x7 = n1.val := ⟨h7.1, by rw [h7.2, P.2.2.2.2.2.2.1]; unfold before; exact Function.update_self ..⟩
  step with Glaze.mul_spec x6 x7 c7 h7.1 as ⟨x8, c8, e8⟩
  step with Glaze.from_i64_spec s.numbers.m1 (by rw [abs_lt]; omega) as ⟨x9, c9, e9⟩
  step with Glaze.mul_spec x9 r c9 cr as ⟨x10, c10, e10⟩
  step with Glaze.add_spec x8 x10 c8 c10 as ⟨x11, c11, e11'⟩
  step with Glaze.mul_spec r x11 cr c11 as ⟨x12, c12, e12'⟩
  step with Glaze.sub_spec x5 x12 c6 c12 as ⟨pr, c13, e13⟩
  step as ⟨i24, e24⟩
  have v25 : (UScalar.cast .Usize i24).val = s.attempt.val % 4 := by
    rw [UScalar.cast_val_eq, e24]; exact Nat.mod_eq_of_lt ((Nat.mod_lt _ (by omega)).trans_le (Nat.pow_le_pow_right (by omega) (by
      simp only [UScalarTy.numBits]; cases System.Platform.numBits_eq <;> omega) : 2 ^ 2 ≤ _))
  step as ⟨i26, e26⟩
  step as ⟨x13, e14⟩
  have h13 := e14 ▸ h9.get (i := i26.val) (by omega)
  have cs : Canon s.score := hs.2.2 _ (by simp)
  step with Glaze.sub_spec s.score x13 cs h13.1 as ⟨x14, c14, e16⟩
  step with Glaze.sub_spec x14 pr c14 c13 as ⟨x15, c15, e17⟩
  step with Glaze.centered_spec x15 c15 as ⟨slack, es⟩
  have NR : relation.NORM.val = 4101 := by simp [relation.NORM]
  step as ⟨nn, enn⟩
  step as ⟨sh, esh⟩
  step as ⟨i36, e36⟩
  step as ⟨c19', ec'⟩
  obtain rfl : c19' = c19 := IScalar.eq_of_val_eq (by rw [ec', ec, e36, e19])
  refine spec_mono (bits_loop s.numbers hs.1 (by omega) w9 h9 off2 _ _ _ (by simp)) ?_
  rintro ⟨wf, off⟩ ⟨k5, k6⟩
  refine close (by omega) le g11 o2 (fun base => ?_) k5 k6
  obtain ⟨kb, sk⟩ := product_facts hf b x _ kc ek' base z1.val ez
  have rr : radius.val % 2 ^ 15 = radius.val := Int.emod_eq_of_lt base.2.2.1 base.2.2.2.1
  have rm : room1.val = roomT (blockOf b) (input s) := by rw [r1 kb, er, ek', ← pow_two]; rfl
  refine ⟨rm ▸ ep, values_agree hf norm lo hi room1 inner pad y6' n1 slack radius s.numbers.n1 s.numbers.slack c19' nn sh ⟨rfl, rfl⟩
    ⟨vc, by rw [enn, NR]; rfl⟩ base la (hn base.2.2.2.2.1) ⟨by unfold shellT; exact p1, by unfold shellT; exact p2, p3⟩ rm sk ep e6
    (fun u v => ?_) en1 ?_ (C ▸ esh)⟩
  · have fb' (t : ℕ) : |(fT (input s) (leafOf x))[t]!| ≤ 2 ^ 36 := (fT_le _ _ 4101 (rot_le s) (entry_le (by norm_num) v) t).trans (by norm_num)
    have := r2 (fun t => by rw [ek']; exact (entry_le f8.le u t).trans (f9.trans (by norm_num))) (ef ▸ fb')
    rw [ek', ef] at this
    exact ⟨this.1, this.2, e6 ▸ fb' 256⟩
  · have m : s.attempt.val % 4 < 4 := Nat.mod_lt _ (by omega)
    rw [es, e17, e16, e13, e12', e11', e10, e9, e8, h7.2, e6', e5', er', vr, rr, h13.2, show i26.val = 264 + s.attempt.val % 4 by omega,
      before_leaf (by omega) _ ((leaf_mem _).2 (by omega)), (gE ⟨_, m⟩).1]
    push_cast; rfl

end Refine.GlazeJoined.Prover
