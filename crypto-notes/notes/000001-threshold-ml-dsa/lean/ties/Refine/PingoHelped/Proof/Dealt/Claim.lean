import Refine.PingoHelped.Proof.Dealt.Places
import Refine.PingoHelped.Proof.Dealt.Bodies
/-! # The claims of relation and link -/
noncomputable section
namespace Refine.PingoHelped.Dealt
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical glaze_helped Refine.Pingo
open pingo (Abort)
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Glaze (Runs)
open AdjoinRoot (of)
open dealt ControlFlow

open Glaze (Fed)
namespace Pt
theorem norm_spec : pingo.relation.NORM ⦃ r => r.val = 8200 ⦄ := by
  unfold pingo.relation.NORM
  have D : pingo.params.DIRECTION_BITS.val = 13 := by simp [pingo.params.DIRECTION_BITS]
  step as ⟨i, hi⟩
  have : i.val = 8192 := by rw [hi, D]; simp [I64.size, I64.numBits]; decide
  step as ⟨r, hr⟩
  omega
theorem on_congr {c P P' l z w z'} (h : IsClaim c (.on P l z)) (e : P = P') (hz : IsK w z') : IsClaim { c with z := w } (.on P' l z') :=
  ⟨e ▸ h.1, e ▸ h.2.1, hz⟩
theorem one_shl {ty} (k : UScalar ty) (n : ℕ) (e : k.val = n) (h : n < 64) : 1#u64 <<< k ⦃ r => r.val = 2 ^ n ⦄ := by
  step as ⟨r, hr⟩
  rw [hr, e, Nat.shiftLeft_eq, one_mul]
  exact Nat.mod_eq_of_lt (by simpa [U64.size, U64.numBits] using Nat.pow_lt_pow_right (by norm_num : 1 < 2) h)
variable (hw : Words64)
include hw
theorem limbs_spec {A st} {b : Slice fp.Ext} {x : Slice fp.Fp} {γ u four c P z M} {most : zeroize.Zeroizing (Std.Array fp.Fp 3#usize)} (hA : IsPublic A st)
    (hb : AreK b.val γ) (hx : AreFp x.val u) (lb : 29 ≤ γ.length) (lx : 309 ≤ u.length) (h4 : IsFp four ((4 : ℤ) : Fp)) (hmost : AreFp most.val.val M)
    (_ : M.length = 3) (q2 : Has c P z) (lP : P.length < 2 ^ 10) : let r (t : ℕ) : Fp := u[257 + t]! + ((List.ofFn A.shifts)[t]! : ℕ) - 2 ^ 17 * u[291 + t]!
    relation.claim_loop ⟨0#usize, 2#usize⟩ st.shifts b x c four most ⦃ c' =>
      Has c' (P ++ (List.range' 0 2).map fun t => (r t, γ[1 + t]! * of _ (4 * (M[t]! - r t)))) z ⦄ := by
  intro r
  have := @usize_big
  have sh := hA.2.2.2.2.2.2
  have LI : relation.rule.LIMB.val = 1 := by simp [relation.rule.LIMB]
  unfold relation.claim_loop
  refine place_loop _ _ _ _ 2 (by simp) q2 (by omega) ?_ ?_
  · intro i it it' c Q _ hi en lQ q
    have hi : i.val < 2 := hi
    have U : relation.at.U.val = 257 := by simp [relation.at.U]
    have W : relation.at.WRAP.val = 291 := by simp [relation.at.WRAP]
    simp only [relation.claim_loop.body, en, bind_tc_ok, uncurry_apply_pair, lift, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
    step as ⟨j, ej⟩
    step with slice_get hx j (257 + i.val) (by omega) (by omega) as ⟨f, g⟩
    step with arr_get st.shifts i (by simpa using hi) as ⟨s, es⟩
    step with fsmall hw (UScalar.cast .U64 s) ((List.ofFn A.shifts)[i.val]! : ℕ) (by
      rw [← sh.1, es, getElem!_pos st.shifts.val _ (by simpa using hi), getElem!_pos (nats _) _ (by simpa using hi)]; simp [nats]) as ⟨f1, g1⟩
    step with fadd hw g g1 as ⟨f2, g2⟩
    step with one_shl attempt.LIMB_BITS 17 (by simp [attempt.LIMB_BITS]) (by norm_num) as ⟨j3, e3⟩
    step with fsmall hw j3 (2 ^ 17) (by omega) as ⟨f3, g3⟩
    step as ⟨j4, e4⟩
    step with slice_get hx j4 (291 + i.val) (by omega) (by omega) as ⟨f4, g4⟩
    step with fmul hw g3 g4 as ⟨f5, g5⟩
    step with fsub hw g2 g5 as ⟨rk, g6⟩
    replace g6 : IsFp rk (r i.val) := IsFp.eq g6 (by simp only [r]; push_cast; rfl)
    step as ⟨j5, e5⟩
    step with slice_get hb j5 (1 + i.val) (by omega) (by omega) as ⟨w, gw⟩
    step with farr_get hmost i (by simp; omega) as ⟨f6, g7⟩
    step with fsub hw g7 g6 as ⟨f7, g8⟩
    step with fmul hw h4 g8 as ⟨f8, g9⟩
    step with kscale hw gw g9 as ⟨w1, g10⟩
    step with push_spec hw q g6 g10 (by omega) as ⟨c', q'⟩
    exact ⟨_, rfl, q'.eq (by simp [r]) rfl⟩
  · intro it it' c en; simp only [relation.claim_loop.body, en, bind_tc_ok, uncurry_apply_pair, spec_ok]
set_option maxHeartbeats 1000000 in
theorem claim_spec {n A a st} {b : Slice fp.Ext} {x κ tw : Slice fp.Fp} {last γ u k t z} (hn : IsNumbers n a) (hA : IsPublic A st) (hb : AreK b.val γ)
    (hx : AreFp x.val u) (hk : AreFp κ.val k) (ht : AreFp tw.val t) (hl : IsK last z) (lb : 29 ≤ γ.length) (lx : 309 ≤ u.length)
    (lk : k.length = 128) (lt : t.length = 13) :
    relation.claim a st b x κ tw last ⦃ c => IsClaim c (claimOf n A γ u k t z) ∧ (claimOf n A γ u k t z).x.length = 437 ∧
      (claimOf n A γ u k t z).y.length = 437 ⦄ := by
  have := @usize_big
  obtain ⟨n1, -, n3, b0, b1, -, b3⟩ := id hn
  have vb : (IScalar.cast .I128 a.b).val = n.b := by simpa using n1
  have vt : (IScalar.cast .I128 a.theta).val = n.theta := by simpa using n3
  have bb : 0 ≤ n.b ^ 2 ∧ n.b ^ 2 < 2 ^ 40 := ⟨by positivity, by nlinarith⟩
  have bt := abs_lt.1 b3
  have LI : relation.rule.LIMB.val = 1 := by simp [relation.rule.LIMB]
  have CU : relation.CUT.val = 36 := by simp [relation.CUT]
  unfold relation.claim
  simp only [lift, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
  step with new_spec hw relation.LEVELS (by simp [relation.LEVELS]) as ⟨c, hc⟩
  step with fsmall hw 4#u64 4 (by simp) as ⟨four, h4⟩
  step with slice_get hx relation.at.RADIUS 259 (by simp [relation.at.RADIUS]) (by omega) as ⟨radius, hrad⟩
  step with slice_get hx relation.at.PAD 260 (by simp [relation.at.PAD]) (by omega) as ⟨pad, hpad⟩
  step with slice_get hx relation.at.PRODUCT 261 (by simp [relation.at.PRODUCT]) (by omega) as ⟨psi, hpsi⟩
  step with slice_get hx relation.at.HIGH 262 (by simp [relation.at.HIGH]) (by omega) as ⟨high, hhigh⟩
  refine spec_bind (squares_spec hw hA hb hx hk lb lx lk hc) fun c1 q1 => ?_
  simp only [claimOf]
  generalize hP : List.ofFn _ ++ List.ofFn _ ++ [_] ++ List.map _ (List.range 27) = P at q1 ⊢
  have lP : P.length = 413 := by
    rw [← hP, List.length_append, List.length_append, List.length_append, List.length_ofFn, List.length_ofFn, List.length_map, List.length_range]; rfl
  clear hP
  generalize he : (fun l => if l = 0 then 1 - ∑ j ∈ Finset.range 15, u[293 + j]! else u[292 + l]!) = e
  have he' (l) : (if l = 0 then 1 - ∑ j ∈ Finset.range 15, u[293 + j]! else u[292 + l]!) = e l := by rw [← he]
  simp only [he']
  refine spec_bind (bits_spec' hw hb hx lb lx q1 (by omega) e fun l => (he' l).symm) ?_
  rintro ⟨most, c2⟩ ⟨q2, lB, hmost⟩
  generalize bitPlaces _ _ = Bs at q2 lB ⊢
  simp only [uncurry_apply_pair]
  generalize hM : [∑ l ∈ Finset.range 16, e l * (limit 0 l - 1 : ℤ), _, _] = M at hmost
  refine spec_bind (limbs_spec hw hA hb hx lb lx h4 hmost (by rw [← hM]; rfl) q2 (by rw [List.length_append]; omega)) fun c3 q3 => ?_
  generalize hQ : P ++ Bs ++ List.map _ (List.range' _ 2) = Q at q3
  have l3 : Q.length = 434 := by rw [← hQ]; simp [lP, lB]
  step with slice_get hb relation.rule.DOWN 9 (by simp [relation.rule.DOWN]) (by omega) as ⟨e, h_e⟩
  step with slice_get hb relation.rule.UP 8 (by simp [relation.rule.UP]) (by omega) as ⟨e1, h_e1⟩
  step with ksub hw h_e h_e1 as ⟨e2, h_e2⟩
  step with fmul hw h4 hpsi as ⟨f, h_f⟩
  step with kscale hw h_e2 h_f as ⟨both, h_both⟩
  step with slice_get hb relation.rule.RADIUS 3 (by simp [relation.rule.RADIUS]) (by omega) as ⟨e3, h_e3⟩
  step with farr_get hmost 2#usize (by simp) as ⟨f1, h_f1⟩
  step with fsub hw h_f1 hrad as ⟨f2, h_f2⟩
  step with fmul hw h4 h_f2 as ⟨f3, h_f3⟩
  step with kscale hw h_e3 h_f3 as ⟨e4, h_e4⟩
  step with kadd hw h_e4 h_both as ⟨e5, h_e5⟩
  refine spec_bind (push_spec hw q3 hrad h_e5 (by simp only [List.length_append, List.length_singleton, l3]; norm_num)) fun c4 q4 => ?_
  step with slice_get hb relation.rule.HIGH 7 (by simp [relation.rule.HIGH]) (by omega) as ⟨e6, h_e6⟩
  step with one_shl attempt.LIMB_BITS 17 (by simp [attempt.LIMB_BITS]) (by norm_num) as ⟨i, h_i⟩
  step as ⟨i1, h_i1⟩
  step with fsmall hw i1 (2 ^ 17 - 1) (by omega) as ⟨f4, h_f4⟩
  step with fsub hw h_f4 hhigh as ⟨f5, h_f5⟩
  step with fmul hw h4 h_f5 as ⟨f6, h_f6⟩
  step with kscale hw h_e6 h_f6 as ⟨e7, h_e7⟩
  refine spec_bind (push_spec hw q4 hhigh h_e7 (by simp only [List.length_append, List.length_singleton, l3]; norm_num)) fun c5 q5 => ?_
  refine spec_bind (close_spec q5 hl (by simp only [List.length_append, List.length_singleton, l3]; norm_num)) fun c6 q6 => ?_
  step as ⟨i3, h_i3⟩
  step as ⟨b2, h_b2⟩
  · rw [h_i3, vb]; have : 4 * n.b * n.b = 4 * n.b ^ 2 := by ring
    scalar_tac
  · rw [h_i3, vb]; have : 4 * n.b * n.b = 4 * n.b ^ 2 := by ring
    scalar_tac
  have vb2 : b2.val = 4 * n.b ^ 2 := by rw [h_b2, h_i3, vb]; ring
  step as ⟨i6, h_i6⟩
  step as ⟨i7, h_i7⟩
  step with fsigned hw i7 (4 * n.theta + 1) (by omega) (by rw [abs_lt]; omega) as ⟨theta, h_theta⟩
  step with one_shl relation.CUT 36 (by simp [relation.CUT]) (by norm_num) as ⟨i8, h_i8⟩
  step with fsmall hw i8 (2 ^ 36) (by omega) as ⟨f7, h_f7⟩
  step with fmul hw h_f7 hpsi as ⟨f8, h_f8⟩
  step with one_shl relation.LOW 19 (by simp [relation.LOW]) (by norm_num) as ⟨i9, h_i9⟩
  step with fsmall hw i9 (2 ^ 19) (by omega) as ⟨f9, h_f9⟩
  step with fmul hw h_f9 hhigh as ⟨f10, h_f10⟩
  step with fadd hw h_f8 h_f10 as ⟨f11, h_f11⟩
  step with slice_get hx relation.at.LOW 263 (by simp [relation.at.LOW]) (by omega) as ⟨f12, h_f12⟩
  step with fadd hw h_f11 h_f12 as ⟨f13, h_f13⟩
  step as ⟨i10, h_i10⟩
  step with one_shl i10 35 (by omega) (by norm_num) as ⟨i11, h_i11⟩
  step with fsmall hw i11 (2 ^ 35) (by omega) as ⟨f14, h_f14⟩
  step with fsub hw h_f13 h_f14 as ⟨parts, h_parts⟩
  refine spec_bind (known_spec hw hn hA hx ht lx lt) fun f15 h_f15 => ?_
  step with fmul hw h4 h_f15 as ⟨known, h_known⟩
  step with slice_get hb relation.rule.NORM 0 (by simp [relation.rule.NORM]) (by omega) as ⟨e8, h_e8⟩
  step with norm_spec as ⟨i12, h_i12⟩
  step as ⟨i13, h_i13⟩
  simp only [h_i12] at h_i13
  step with norm_spec as ⟨i14, h_i14⟩
  step as ⟨i15, h_i15⟩
  simp only [h_i13, h_i14] at h_i15
  step as ⟨i16, h_i16⟩
  step with fsmall hw (IScalar.hcast .U64 i16) (4 * 8200 ^ 2 + 1) (by rw [uc _ (by omega) (by omega) (by decide)]; omega) as ⟨f16, h_f16⟩
  step with kscale hw h_e8 h_f16 as ⟨e9, h_e9⟩
  step with kadd hw q6.2.2 h_e9 as ⟨e10, h_e10⟩
  step with slice_get hb relation.rule.LIMB 1 (by simp [relation.rule.LIMB]) (by omega) as ⟨e11, h_e11⟩
  step as ⟨i18, h_i18⟩
  step with slice_get hb i18 2 (by omega) (by omega) as ⟨e12, h_e12⟩
  step with kadd hw h_e11 h_e12 as ⟨e13, h_e13⟩
  step with slice_get hb relation.rule.RADIUS 3 (by simp [relation.rule.RADIUS]) (by omega) as ⟨e14, h_e14⟩
  step with kadd hw h_e13 h_e14 as ⟨e15, h_e15⟩
  step with slice_get hb relation.rule.HIGH 7 (by simp [relation.rule.HIGH]) (by omega) as ⟨e16, h_e16⟩
  step with kadd hw h_e15 h_e16 as ⟨e17, h_e17⟩
  step with ksub hw h_e10 h_e17 as ⟨e18, h_e18⟩
  step with slice_get hb relation.rule.PAD_LONG 4 (by simp [relation.rule.PAD_LONG]) (by omega) as ⟨e19, h_e19⟩
  step as ⟨i19, h_i19⟩
  step with fsigned hw i19 (4 * n.b ^ 2 + 1) (by omega) (by rw [abs_lt]; omega) as ⟨f17, h_f17⟩
  step with kscale hw h_e19 h_f17 as ⟨e20, h_e20⟩
  step with kadd hw h_e18 h_e20 as ⟨e21, h_e21⟩
  step with slice_get hb relation.rule.PAD_SHORT 5 (by simp [relation.rule.PAD_SHORT]) (by omega) as ⟨e22, h_e22⟩
  step as ⟨i20, h_i20⟩
  step with fsigned hw i20 (4 * n.b ^ 2 - 1) (by omega) (by rw [abs_lt]; omega) as ⟨f18, h_f18⟩
  step with fsmall hw 8#u64 8 (by simp) as ⟨f19, h_f19⟩
  step with fmul hw h_f19 hpad as ⟨f20, h_f20⟩
  step with fsub hw h_f18 h_f20 as ⟨f21, h_f21⟩
  step with kscale hw h_e22 h_f21 as ⟨e23, h_e23⟩
  step with kadd hw h_e21 h_e23 as ⟨e24, h_e24⟩
  step with slice_get hb relation.rule.SPLIT 6 (by simp [relation.rule.SPLIT]) (by omega) as ⟨e25, h_e25⟩
  step with kscale hw h_e25 h_parts as ⟨e26, h_e26⟩
  step with kadd hw h_e24 h_e26 as ⟨e27, h_e27⟩
  step with slice_get hb relation.rule.UP 8 (by simp [relation.rule.UP]) (by omega) as ⟨e28, h_e28⟩
  step with fsub hw h_known h_theta as ⟨f22, h_f22⟩
  step with kscale hw h_e28 h_f22 as ⟨e29, h_e29⟩
  step with kadd hw h_e27 h_e29 as ⟨e30, h_e30⟩
  step with slice_get hb relation.rule.DOWN 9 (by simp [relation.rule.DOWN]) (by omega) as ⟨e31, h_e31⟩
  step with fadd hw h_known h_theta as ⟨f23, h_f23⟩
  step with kscale hw h_e31 h_f23 as ⟨e32, h_e32⟩
  step with ksub hw h_e30 h_e32 as ⟨e33, h_e33⟩
  refine ⟨?_, by simp [Claim.on, lP, lB], by simp [Claim.on, lP, lB]⟩
  refine on_congr q6 ?_ (IsK.eq h_e33 ?_)
  · rw [← hQ, ← hM]
    clear * - lP
    simp [List.range'_succ, List.ofFn_succ]
    simp only [map_ofNat]
    ring
  · clear * - lP
    simp only [Claim.on]
    push_cast
    simp only [map_add, map_sub, map_mul, map_one, map_pow, map_ofNat]
    ring
theorem link_claim_spec (m : Usize) (hm : m.val < 2 ^ 20) {b : Slice fp.Ext} {tw halves : Slice fp.Fp} {last γ t h z} (hb : AreK b.val γ)
    (ht : AreFp tw.val t) (hh : AreFp halves.val h) (hl : IsK last z) (lb : t.length + h.length ≤ γ.length) (ls : γ.length < 2 ^ 30) :
    link.claim m b tw halves last ⦃ c => IsClaim c (linkClaim γ t h z) ⦄ := by
  unfold link.claim
  have l1 := ht.length_eq; have l2 := hh.length_eq; have := @usize_big
  step with levels_spec hw m hm as ⟨k, ek⟩
  step with new_spec hw k (by have := levels_small hm; omega) as ⟨c, hc⟩
  let P (n : ℕ) := (List.range n).map fun i => ((t ++ h)[i]!, γ[i]! * of _ (t ++ h)[i]!)
  have lP (n) : (P n).length = n := by simp [P]
  have snoc {c : fold.Claim} {n u x} (q : Has c (P n ++ [(x, u * of _ x)]) (((P n).map (·.2)).sum + u * of _ x)) (e1 : u = γ[n]!) (e2 : x = (t ++ h)[n]!) :
      Has c (P (n + 1)) ((P (n + 1)).map (·.2)).sum := q.eq (by simp [P, List.range_succ, e1, e2]) (by simp [P, List.range_succ, e1, e2])
  refine spec_bind (Pₘ := fun c => Has c (P t.length) ((P t.length).map (·.2)).sum) ?_ fun c1 h1 => ?_
  · unfold link.claim_loop0
    refine index_loop _ (fun n c => Has c (P n) ((P n).map (·.2)).sum) _ _ _ _ (by simp) hc ?_ ?_
    · intro i it it' c hi en q
      have hi : i.val < t.length := by simpa [l1] using hi
      simp only [link.claim_loop0.body, en, bind_tc_ok, uncurry_apply_pair]
      step with slice_get hb i _ rfl (by omega) as ⟨e, he⟩
      step with slice_get ht i _ rfl hi as ⟨f, hf⟩
      step with bit_spec hw q he hf (by rw [lP]; omega) as ⟨c', q'⟩
      exact ⟨_, rfl, snoc q' rfl (List.getElem!_append_left _ _ _ hi).symm⟩
    · intro it it' c en q
      simp only [link.claim_loop0.body, en, bind_tc_ok, uncurry_apply_pair, spec_ok]
      exact ⟨_, rfl, by simpa [l1] using q⟩
  refine spec_bind (Pₘ := fun c => Has c (P (t.length + h.length)) ((P (t.length + h.length)).map (·.2)).sum) ?_ fun c2 h2 => ?_
  · unfold link.claim_loop1
    refine index_loop _ (fun n c => Has c (P (t.length + n)) ((P (t.length + n)).map (·.2)).sum) _ _ _ _ (by simp) (by simpa using h1) ?_ ?_
    · intro i it it' c hi en q
      have hi : i.val < h.length := by simpa [l2] using hi
      simp only [link.claim_loop1.body, en, bind_tc_ok, uncurry_apply_pair]
      step as ⟨j, ej⟩
      step with slice_get hb j (t.length + i.val) (by simpa [l1] using ej) (by omega) as ⟨e, he⟩
      step with slice_get hh i _ rfl hi as ⟨f, hf⟩
      step with bit_spec hw q he hf (by rw [lP]; omega) as ⟨c', q'⟩
      exact ⟨_, rfl, snoc (n := t.length + i.val) q' rfl (by rw [List.getElem!_append_right _ _ _ (by omega), Nat.add_sub_cancel_left])⟩
    · intro it it' c en q
      simp only [link.claim_loop1.body, en, bind_tc_ok, uncurry_apply_pair, spec_ok]
      exact ⟨_, rfl, by simpa [l2] using q⟩
  rw [linkClaim, bit_places γ (t ++ h) (by simpa using lb), List.length_append]
  exact close_spec h2 hl (by rw [lP]; omega)
omit hw
theorem opening_spec {A st} (hA : IsPublic A st) (masked : Slice U8) (hm : Short masked) :
    relation.opening st masked ⦃ x => Fed x "pingo/dealt-rows" (opening A (bytes masked.val)) ⦄ := by
  obtain ⟨e1, s1, -, -, -, -, -, -, e2, e3⟩ := hA
  simp only [Short, Slice.length] at s1 hm
  unfold relation.opening
  simp only [lift, bind_tc_ok]
  refine spec_bind (Glaze.fed_labelled "pingo/dealt-rows" _ (by decide) (by decide) (by decide)) fun x h0 => ?_
  step with Glaze.fed_string h0 st.«name» (by omega) as ⟨x1, h1⟩
  step with Glaze.fed_array h1 (core.num.U16.to_le_bytes st.sent) (by simp) as ⟨x2, h2⟩
  step with Glaze.fed_array h2 (core.num.U16.to_le_bytes st.chi) (by simp) as ⟨x3, h3⟩
  refine spec_mono (Glaze.fed_string h3 masked (by omega)) fun y hy => ?_
  simpa [opening, u16_to_le, e1, e2, e3, two] using hy
theorem link_opening_spec {S st} (hS : IsLink S st) (parities halves : Slice U8) (h1 : Short parities) (h2 : Short halves) :
    link.opening st parities halves ⦃ x => Fed x "pingo/dealt-link-rows" (linkOpening S (bytes parities.val) (bytes halves.val)) ⦄ := by
  obtain ⟨e1, e2, e3, e4, s1⟩ := hS
  simp only [Short, Slice.length] at s1 h1 h2
  unfold link.opening
  simp only [lift, bind_tc_ok]
  refine spec_bind (Glaze.fed_labelled "pingo/dealt-link-rows" _ (by decide) (by decide) (by decide)) fun x g0 => ?_
  step with Glaze.fed_array g0 st.tr (by simp) as ⟨x1, g1⟩
  step with Refine.Pingo.number_spec st.party as ⟨a, ha⟩
  step with Glaze.fed_array g1 a (by simp) as ⟨x2, g2⟩
  step with Glaze.fed_array g2 st.root (by simp) as ⟨x3, g3⟩
  step with Glaze.fed_string g3 st.pool (by omega) as ⟨x4, g4⟩
  step with Glaze.fed_string g4 parities (by omega) as ⟨x5, g5⟩
  refine spec_mono (Glaze.fed_string g5 halves (by omega)) fun y hy => ?_
  simpa [linkOpening, e1, e2, e3, e4, ha] using hy
include hw
theorem link_sizes (m : Usize) (hm : m.val < 2 ^ 20) : link.width m ⦃ r => r.val = width m.val ⦄ ∧ link.bits m ⦃ r => r.val = tested m.val ⦄ ∧
    link.levels m ⦃ r => r.val = levels m.val ⦄ ∧ link.entries m ⦃ r => r.val = entries m.val ⦄ ∧ link.sharings m ⦃ r => r.val = sharings m.val ⦄ ∧
    width m.val ≤ 20 ∧ levels m.val ≤ 21 ∧ tested m.val < 2 ^ levels m.val := by
  have w := width_small hm; have l := levels_small hm
  refine ⟨width_spec hw m hm, bits_spec hw m hm, levels_spec hw m hm, entries_spec' hw m hm, ?_, w, l, Nat.le_pow_clog (by norm_num) _⟩
  unfold link.sharings
  have := @usize_big
  step with entries_spec' hw m hm as ⟨e, he⟩
  step with levels_spec hw m hm as ⟨k, hk⟩
  unfold entries at he
  step*
  unfold sharings entries; omega
omit hw in
theorem named (l : String) (h : l ∈ ["pingo/dealt-sums", "pingo/dealt-link-sums", "pingo/dealt-tests", "pingo/dealt-fold", "pingo/dealt-link-fold"]) :
    Named (Rust.toStr l) l := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> exact ⟨(toStr_bytes _ (by decide)).trans (by decide), by decide, by decide⟩
theorem proof_weights (h : Digest) (sums : Slice U8) (hl : Short sums) : Runs (relation.weights h sums)
    (weights "pingo/dealt-sums" (bytes h.val) (bytes sums.val) 125) fun r y => bytes r.1.val = y.1 ∧ AreK r.2.val y.2 ∧ y.2.length = 125 := by
  unfold relation.weights relation.EQUATIONS
  have := rows_count
  have r : relation.rule.ROWS.val = 29 := by simp [relation.rule.ROWS]
  refine Runs.step ?_
  step as ⟨n, hn⟩
  have e : n.val = 125 := by omega
  exact e ▸ weights_runs hw (named _ (by simp)) h sums hl n (by omega)
theorem link_weights (m : Usize) (hm : m.val < 2 ^ 20) (h : Digest) (sums : Slice U8) (hl : Short sums) : Runs (link.weights m h sums)
    (weights "pingo/dealt-link-sums" (bytes h.val) (bytes sums.val) (tested m.val + 256)) fun r y =>
      bytes r.1.val = y.1 ∧ AreK r.2.val y.2 ∧ y.2.length = tested m.val + 256 := by
  unfold link.weights
  have := rows_count; have := tests_count; have := width_small hm; have := @usize_big
  refine Runs.step ?_
  step with bits_spec hw m hm as ⟨b, hb⟩
  have : tested m.val < 2 ^ 21 := by unfold tested; omega
  refine Runs.step ?_
  step as ⟨i, hi⟩
  refine Runs.step ?_
  step as ⟨n, hn⟩
  have e : n.val = tested m.val + 256 := by omega
  exact e ▸ weights_runs hw (named _ (by simp)) h sums hl n (by omega)
omit hw in
theorem bit_of_bytes (l : List U8) (i : ℕ) (h : i / 8 < l.length) : (number (bytes l)).testBit i = (l[i / 8]).val.testBit (i % 8) := by
  induction l generalizing i with
  | nil => simp at h
  | cons a l ih =>
    have ba : a.val < 2 ^ 8 := by scalar_tac
    rw [bytes_cons, number_cons, byte_val, Nat.add_comm, show 256 = 2 ^ 8 by norm_num, Nat.testBit_two_pow_mul_add _ ba]
    split
    · simp [show i / 8 = 0 by omega, show i % 8 = i by omega]
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 8 := ⟨i - 8, by omega⟩
      rw [Nat.add_sub_cancel, ih j (by simp at h; omega)]
      simp [show (j + 8) / 8 = j / 8 + 1 by omega]
/-- t gives row number k of the tests next. -/
def Tested (t : link.Tests) (tr : Bytes) (party m k : ℕ) : Prop :=
  Gives t.1 (stream cshake "pingo/dealt-tests" [tr, two party]) (k * ((m + 7) / 8)) ∧ t.2.length = (m + 7) / 8
omit hw in
theorem tests_new (tr : Digest) (party m : Usize) : link.Tests.new tr party m ⦃ t => Tested t (bytes tr.val) party.val m.val 0 ⦄ := by
  unfold link.Tests.new
  simp only [lift, bind_tc_ok]
  step with Refine.Pingo.number_spec party as ⟨a, ha⟩
  refine spec_bind (xof_two (named _ (by simp)) tr.to_slice a.to_slice (by simp) (by simp)) fun d hd => ?_
  step as ⟨n, hn⟩
  step as ⟨v, _, lv⟩
  exact ⟨by simpa [ha] using hd, by simp only [lv, hn]; simp⟩
omit hw in
theorem tests_row {t tr party m k} (h : Tested t tr party m k) (out : Slice I32) (ho : out.length = m) : link.Tests.row t out ⦃ t' r =>
    Tested t' tr party m (k + 1) ∧ ints r.val = (List.range m).map fun s => if s ∈ picked tr party m k then 1 else 0 ⦄ := by
  obtain ⟨s, v⟩ := t
  obtain ⟨g, lv⟩ := h
  dsimp only at g lv
  unfold link.Tests.row
  simp only [uncurry_apply_pair, lift, alloc.vec.Vec.deref_mut, bind_tc_ok]
  refine spec_bind (Mldsa.squeeze_spec s v.slice g) ?_
  rintro ⟨s2, b⟩ ⟨g1, g2, g3⟩
  have lb : b.val.length = (m + 7) / 8 := g1.trans lv
  rw [show v.slice.val.length = (m + 7) / 8 from lv] at g2 g3
  simp only [uncurry_apply_pair]
  let G (i : ℕ) : ℤ := if i ∈ picked tr party m k then 1 else 0
  refine spec_bind (Pₘ := fun r => ints r.val = (List.range m).map G) ?_ fun r hr => (spec_ok _).2 ⟨⟨by rwa [Nat.succ_mul], lb⟩, hr⟩
  unfold link.Tests.row_loop
  refine index_loop _ (fun n (r : Slice I32) => r.length = m ∧ ∀ i < n, (ints r.val)[i]! = G i) _ _ _ _ (by simp) ⟨ho, by simp⟩ ?_ ?_
  · intro i it it' r hi en ⟨lr, hr⟩
    have hi : i.val < m := by simpa [ho] using hi
    simp only [link.Tests.row_loop.body, en, bind_tc_ok, uncurry_apply_pair, lift]
    step as ⟨j, ej⟩
    have lj : j.val < (⟨b⟩ : alloc.vec.Vec U8).val.length := by rw [vec_mk_val]; omega
    step as ⟨u, eu⟩
    step as ⟨j2, e2⟩
    step as ⟨w, ew⟩
    step as ⟨r', er⟩
    have bw : w.val < 256 := by scalar_tac
    have vx : (UScalar.hcast .I32 w &&& 1#i32).val = G i.val := by
      have q : (number (bytes b.val)).testBit i.val = u.val.testBit j2.val := by
        rw [bit_of_bytes b.val i.val (by omega), e2, eu]; simp only [vec_mk_val, ej]
      rw [Scalar.i32_and_low _ _ (k := 1) (by norm_num) (by simp), hc32 _ (by omega)]
      simp only [G, picked, Finset.mem_filter, Finset.mem_range, hi, true_and, ← g2, q]
      rw [Nat.testBit_eq_decide_div_mod_eq, ← Nat.shiftRight_eq_div_pow, ← ew]
      simp only [decide_eq_true_eq]
      split_ifs <;> omega
    refine ⟨_, rfl, by simpa [er] using lr, fun n hn => ?_⟩
    have st : ints r'.val = (ints r.val).set i.val (G i.val) := by rw [er, ← vx]; simp [ints, List.map_set]
    rw [st]
    by_cases c : n = i.val
    · rw [c, List.set_getElem!_eq _ _ _ _ ⟨by simpa [lr] using hi, rfl⟩]
    · rw [List.set_getElem!_ne _ _ _ _ (by omega)]; exact hr n (by omega)
  · intro it it' r en ⟨lr, hr⟩
    simp only [link.Tests.row_loop.body, en, bind_tc_ok, uncurry_apply_pair, spec_ok]
    refine ⟨_, rfl, List.ext_getElem (by simpa using lr) fun i h1 h2 => ?_⟩
    have := hr i (by simpa [ho] using h2)
    rw [getElem!_pos (ints r.val) i h1] at this
    simpa using this
end Pt

end Refine.PingoHelped.Dealt
