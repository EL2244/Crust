import Refine.Pingo.Proof.Entries.Parts
/-! # The entries of a proof -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Rust.Scalar Finset En
open _root_.Pingo.Relation (Entry)
open Squares (Roots)

/-- A number in its range, or zero. -/
def En.cut (b : ℕ) (v : ℤ) : ℤ := if 0 ≤ v ∧ v < 2 ^ b then v else 0
/-- The entries that the code writes, also where the test fails. -/
def En.coded (x : Squares.Secrets) (r : Coin.Row) (P : Relation.Public) : Entry → ℤ :=
  let y := Squares.rest (cut 66 (r.theta - x.gap r P) * cut 66 (r.theta + x.gap r P))
  fun | .inr (.root1 t) => Squares.scan (4 * cut 18 x.slack + 1) 20 32 t
      | .inr .y1 => y.1 | .inr .y2 => y.2.1 | .inr .z => y.2.2
      | e => (x.filled r P).entry e
section
variable {x : Squares.Secrets} {r P}
theorem En.filled_later (e) : (x.filled r P).entry (.inr e) = x.later r P e := rfl
theorem En.coded_root3 (t) : coded x r P (.inr (.root3 t)) = x.later r P (.root3 t) := by rw [← filled_later]; simp only [coded]
theorem En.coded_root4 (t) : coded x r P (.inr (.root4 t)) = x.later r P (.root4 t) := by rw [← filled_later]; simp only [coded]
theorem En.coded_root5 (t) : coded x r P (.inr (.root5 t)) = x.later r P (.root5 t) := by rw [← filled_later]; simp only [coded]
theorem En.coded_root6 (t) : coded x r P (.inr (.root6 t)) = x.later r P (.root6 t) := by rw [← filled_later]; simp only [coded]
end

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem entries_coded (hw : Words64) {d r st nm P w x} (hr : OnRow d r) (hp : IsPublic st nm P) (hs : IsSecret w x P)
    (hx : x.Honest r P) : relation.entries d st w ⦃ v ok => (ok = true ↔ x.Passes r P) ∧ ints v.val = order (coded x r P) ⦄ := by
  obtain ⟨-, -, pc, bc, pm, bm, psh, pse⟩ := hp
  obtain ⟨sa, su, ssh, sr, sk, sn, ss, ba, bk, bn⟩ := hs
  obtain ⟨aU, aW, aS, aR, aP, aPr, aG, aH, aC, aQ⟩ := at_vals
  have hB := hr.1.Bt; have hH := hr.1.half; have hT := hr.1.theta
  have bB := hr.bounds.Bt.2; obtain ⟨bH, bT⟩ := hr.bounds.half
  have rb := RANK_BITS_val; have sb := SCORE_BITS_val
  obtain ⟨G, eG⟩ : ∃ G : ℕ → ℤ, G = ((order (coded x r P))[·]!) := ⟨_, rfl⟩
  have g : ∀ e : Entry, G e.index = coded x r P e := fun e => by rw [eG]; exact order_at _ e
  have A : ∀ j (hj : j < 257), (w.a.val[j]!).val = x.a ⟨j, hj⟩ := fun j hj => by
    rw [getElem!_pos w.a.val j (by simpa using hj)]; exact intsAre_get sa j hj _
  have S : ∀ l (hl : l < 13), ((w.sums.val[l]!).val : ℤ) = x.sums ⟨l, hl⟩ := fun l hl => by
    have := congrArg (·[l]?) ss
    rw [getElem!_pos w.sums.val l (by simpa using hl)]
    simpa [nats, hl, -List.ofFn_succ] using this
  obtain ⟨lm, em⟩ := flat_get P.matrix pm
  obtain ⟨p0, p1, p2, p3⟩ := Squares.Secrets.pad_mem hx
  have r1 : x.room r P ≤ (r.Bt : ℤ) ^ 2 := Squares.Secrets.room_le
  have b2 : (r.Bt : ℤ) ^ 2 ≤ 2 ^ 38 := by nlinarith
  have q0 := sq_nonneg (x.pad r P)
  obtain ⟨k1, k2, k3⟩ := x.shell_mem P
  obtain ⟨k4, k5⟩ := x.rank_mem P
  obtain ⟨k6, k7⟩ := x.rank_number P
  obtain ⟨⟨u0, u1⟩, ⟨s0, s1⟩, ⟨d0, d1⟩⟩ := And.intro hx.u (And.intro hx.shift hx.radius)
  have bE : (Scores.ends (x.shell P) : ℤ) ≤ 98377 ∧ (Scores.start (x.shell P) : ℤ) ≤ 2 ^ 32 := by
    have : ∀ l < 16, Scores.ends l ≤ 98377 ∧ Scores.start l ≤ 2 ^ 32 := by decide +kernel
    exact_mod_cast this _ k1
  have d2 : 0 ≤ x.radius * (Scores.ends (x.shell P) - x.radius) := mul_nonneg (by omega) (by omega)
  have d3 : x.radius * (Scores.ends (x.shell P) - x.radius) < 2 ^ 32 := by nlinarith [sq_nonneg (Scores.ends (x.shell P) - 2 * x.radius)]
  have := @usize_big
  clear pm ss sa
  unfold relation.entries
  step as ⟨n311, e311⟩
  step as ⟨out, ho⟩
  obtain ⟨C, hC⟩ : ∃ C : Prop, C := ⟨True, trivial⟩
  have a0 : Ag C G out.val fun _ => False := ⟨by simp [ho, e311], fun _ _ h => h.elim⟩
  step with whole_spec w.kappa sk (fun t => by have := bk t; omega) as ⟨full, hfull⟩
  step with kc_spec st.c full pc bc hfull (whole_small bk) as ⟨kc, hkc⟩
  step with long_spec kc (fun j hj => (hkc j hj).2) as ⟨long, hlong⟩
  have vl : long.val = ∑ k, x.kc P k ^ 2 := by
    rw [hlong, ← Fin.sum_univ_eq_sum_range (fun j => (kc.val[j]!).val ^ 2)]
    exact sum_congr rfl fun k _ => by rw [(hkc k k.2).1]; rfl
  step as ⟨i1, e1⟩
  step as ⟨i2, e2⟩
  have pr : i1.val * i2.val = (r.Bt : ℤ) ^ 2 := by rw [e1, e2, c128, hB, pow_two]
  have q1 := sq_nonneg (r.Bt : ℤ)
  step as ⟨i3, e3⟩
  have vr : i3.val - long.val = x.room r P := by rw [e3, pr, vl]; rfl
  step as ⟨i4, e4⟩
  step with within_spec i4 62#u32 0#u128 (by simp) as ⟨i5, bad, e5, hbad⟩
  rw [e4, vr] at e5 hbad
  have z0 : bad.val = 0 := hbad.2 ⟨trivial, by omega, by show _ < (2 : ℤ) ^ 62; omega⟩
  rw [if_pos ⟨by omega, by show _ < (2 : ℤ) ^ 62; omega⟩] at e5
  step as ⟨room, eroom⟩
  have vroom : room.val = x.room r P := by rw [eroom, i128 _ (by omega), e5]
  step as ⟨i6, e6⟩
  have v6 : (i6.val : ℤ) = x.room r P := by rw [e6, u128 _ (by omega), vroom]
  step with Glaze.isqrt_spec as ⟨i7, e7⟩
  have v7 : (i7.val : ℤ) = x.pad r P := by rw [e7, Squares.Secrets.pad, Squares.isqrt, ← v6]; rfl
  step as ⟨pad, epad⟩
  have vpad : pad.val = x.pad r P := by rw [epad, i128 _ (by omega), v7]
  step with product_spec st.rotation w.a kc pad out (fun j => if h : j < 257 then x.key r P ⟨j, h⟩ else 0) lm
    (fun i hi j hj => by rw [em ⟨i, hi⟩ ⟨j, hj⟩]; exact (bm ..).le) (fun j hj => by rw [A j hj]; exact ba _)
    (fun j hj => by rw [dif_pos (by omega), (hkc j hj).1]; exact (Fin.snoc_castSucc (α := fun _ => ℤ) _ _ ⟨j, hj⟩).symm)
    (by rw [vpad, dif_pos (by omega)]; exact (Fin.snoc_last (α := fun _ => ℤ) _ _).symm)
    (fun j hj => by
      rw [dif_pos hj]
      by_cases c : j < 256
      · have := (hkc j c).2
        rw [(hkc j c).1] at this
        exact (congrArg abs (Fin.snoc_castSucc (α := fun _ => ℤ) _ _ ⟨j, c⟩)).trans_le this
      · obtain rfl : j = 256 := by omega
        exact (congrArg abs (Fin.snoc_last (α := fun _ => ℤ) _ _)).trans_le (by rw [abs_le]; omega))
    (fun j hj => by rw [A j hj]; exact (g (.inl (.dir ⟨j, hj⟩))).symm) a0 as ⟨out1, norm, prod, a1, vnorm, bnorm, vprod, bprod⟩
  have vn : 8200 ^ 2 - norm.val = x.slack := by
    rw [vnorm, ← Fin.sum_univ_eq_sum_range (fun j => (w.a.val[j]!).val ^ 2), Squares.Secrets.slack]
    exact congrArg _ (sum_congr rfl fun k _ => by rw [A k k.2])
  have vp : prod.val = x.product r P := by
    rw [vprod, ← Fin.sum_univ_eq_sum_range (fun i => (if h : i < 257 then x.key r P ⟨i, h⟩ else 0) *
      ∑ j ∈ range 257, (st.rotation.val[i * 257 + j]!).val * (w.a.val[j]!).val), Squares.Secrets.product]
    refine sum_congr rfl fun i _ => ?_
    rw [dif_pos i.2, ← Fin.sum_univ_eq_sum_range (fun j => (st.rotation.val[i.val * 257 + j]!).val * (w.a.val[j]!).val)]
    exact congrArg _ (sum_congr rfl fun j _ => by rw [em i j, A j j.2])
  clear vnorm vprod hlong
  step with shells_spec w.shell (by omega) out1 (fun l hl => by rw [ssh]; exact g (.inr (.shell ⟨l, hl⟩))) a1
    as ⟨out2, bound, last, nmd, a2, vbound, vlast, vnmd⟩
  rw [ssh] at vbound vlast
  step as ⟨i8, e8⟩
  step as ⟨i9, e9⟩
  step as ⟨bad1, eb1, _⟩
  have z1 : bad1.val = 0 := by
    rw [eb1, UScalar.val_or, z0, e9, u64 _ (by rw [e8, Sq.sign_not (c := True) (by simpa using vnmd)]; simp)]; rfl
  step as ⟨sum, esum⟩
  step as ⟨i10, e10, _⟩
  have v10 : i10.val = 2 ^ 32 := by rw [e10, rb]; simp [U64.size, U64.numBits]
  step as ⟨i11, e11, _⟩
  step as ⟨i12, e12, _⟩
  have v12 : i12.val = sum.val % 2 ^ 32 := by rw [e12, UScalar.val_and, e11, v10]; exact Nat.and_two_pow_sub_one_eq_mod ..
  step as ⟨rank, erank⟩
  have vrank : rank.val = x.rank P := by
    rw [erank, i128 _ (by omega), v12, Squares.Secrets.rank, Scores.rank, ← su, ← psh, esum]; push_cast; rfl
  step as ⟨i13, e13⟩
  rw [abs_lt] at bn
  step as ⟨i14, e14, _⟩
  have v14 : i14.val = 2 ^ 63 * x.n := by
    rw [e14, e13, c128, sn, Int.shiftLeft_eq, size128i]; show Int.bmod (_ * 2 ^ 63) _ = _
    rw [b128 (by omega) (by omega), mul_comm]
  step as ⟨i15, e15⟩
  step as ⟨i16, e16⟩
  step as ⟨i17, e17⟩
  have b17 := abs_le.1 (mul_abs (show |x.radius| ≤ 2 ^ 17 by rw [abs_le]; omega) (vp ▸ bprod))
  have v17 : i17.val = x.radius * x.product r P := by
    rw [e17, core.num.I128.wrapping_mul_val_eq, e16, c128, sr, vp, mul_comm]; exact b128 (by omega) (by omega)
  step as ⟨gap, egap⟩
  have vgap : gap.val = x.gap r P := by rw [egap, e15, v14, v17, hH]; rfl
  step as ⟨i18, e18⟩
  step with Sd.mask_of_spec as ⟨i19, e19⟩
  step as ⟨i20, e20⟩
  have v18 : i18.val = st.sent.val := by rw [e18, i64]
  have v20 : i20.val = i19.val := by rw [e20, i64]
  have b18 : st.sent.val < 2 ^ 16 := st.sent.hBounds
  have b19 : i19.val < 2 ^ 16 := i19.hBounds
  have vmask : (i19.val : ℤ) = x.mask := by
    rw [e19, ← Fin.sum_univ_eq_sum_range (fun l => 2 ^ l * ((w.sums.val[l]!).val % 2)), Squares.Secrets.mask]; push_cast
    exact sum_congr rfl fun l _ => by rw [S l l.2]
  step as ⟨i21, e21⟩
  step as ⟨carry, ecarry⟩
  have vcarry : carry.val = P.sent.val + x.mask - x.n := by rw [ecarry, e21, v18, v20, vmask, pse, sn]
  step as ⟨i22, e22, _⟩
  have v22 : i22.val = 2 ^ 13 := by rw [e22, sb]; simp only [I64.size, I64.numBits]; decide
  step as ⟨i23, e23⟩
  step as ⟨i24, e24, _⟩
  step as ⟨i25, e25⟩
  step as ⟨bad2, eb2, _⟩
  have z2 : bad2.val = 0 := by
    rw [eb2, UScalar.val_or, z1, e25, u64 _ (by rw [e24]; exact low13 _ _ (by omega) (vcarry ▸ Squares.Secrets.carry_exact hx.sent))]; rfl
  step with a2.write params.at.U (by omega) as ⟨_, w1, hw1⟩
  step as ⟨i26, e26⟩
  step as ⟨i27, e27, _⟩
  have a3 := hw1 i26 fun _ => by rw [e26, i128 _ (by omega), su, aU]; exact (g (.inl .u)).symm
  step with a3.write params.at.WRAP (by omega) as ⟨_, w2, hw2⟩
  step as ⟨i28, e28⟩
  have v27 : i27.val = sum.val / 2 ^ 32 := by rw [e27, rb, Nat.shiftRight_eq_div_pow]
  have a4 := hw2 i28 fun _ => by
    rw [e28, i128 _ (by omega), aW, v27, esum]; push_cast; rw [su, psh]; exact (g (.inr .wrap)).symm
  step with a4.write params.at.RADIUS (by omega) as ⟨_, w3, hw3⟩
  step as ⟨i29, e29⟩
  have a5 := hw3 i29 fun _ => by rw [e29, c128, sr, aR]; exact (g (.inr .radius)).symm
  step with a5.write params.at.PAD (by omega) as ⟨_, w4, hw4⟩
  have a6 := hw4 pad fun _ => by rw [vpad, aP]; exact (g (.inr .pad)).symm
  step with a6.write params.at.PRODUCT (by omega) as ⟨_, w5, hw5⟩
  have a7 := hw5 prod fun _ => by rw [vp, aPr]; exact (g (.inr .product)).symm
  step with a7.write params.at.GAP (by omega) as ⟨_, w6, hw6⟩
  have a8 := hw6 gap fun _ => by rw [vgap, aG]; exact (g (.inr .gap)).symm
  step with En.halves_spec w.sums _ (fun l hl => by rw [S l hl]; exact g (.inr (.half ⟨l, hl⟩))) a8 as ⟨out9, a9⟩
  step as ⟨i30, e30, _⟩
  step with a9.write params.at.CARRY (by omega) as ⟨_, w7, hw7⟩
  step as ⟨i31, e31⟩
  have a10 := (hw7 i31 fun _ => by rw [e31, c128, e30, sb, shr_eq, vcarry, aC]; exact (g (.inr .carry)).symm).mono (D' := (· < 292))
    fun j hj => by simp only [false_or]; omega
  have gl : ∀ e : Relation.Later, G e.index = coded x r P (.inr e) := fun e => g (.inr e)
  have bgap : -2 ^ 110 < gap.val ∧ gap.val < 2 ^ 110 := by omega
  generalize w7 i31 = out10 at a10 ⊢
  clear * - hw hC a10 gl eG z2 bnorm vn vbound vlast vrank sr vroom vpad vgap hT bT bB aQ p0 p1 p2 p3 r1 b2 q0 k1 k3 k4 k5 k6 k7 d0 d1 d2 d3 bE bgap this
  have sc := (scans hw).2.1
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at sc
  obtain ⟨sN, sP, -, sR⟩ := sc
  step with norm_spec as ⟨i32, e32⟩
  step with norm_spec as ⟨i33, e33⟩
  have pr2 : i32.val * i33.val = 8200 ^ 2 := by rw [e32, e33]; rfl
  step as ⟨i34, e34⟩
  step as ⟨i35, e35⟩
  step as ⟨i36, e36⟩
  rw [abs_le] at bnorm
  have v36 : i36.val = x.slack := by
    rw [e36, c128, e35, core.num.I64.wrapping_sub_val_eq, e34, pr2, ← vn]; exact Sq.b64 (by omega) (by omega)
  step with within_spec i36 18#u32 bad2 (by simp) as ⟨j1, c1, ej1, hc1⟩
  obtain ⟨l1, m1⟩ := kept ej1 v36
  rw [v36] at hc1
  have l1' : j1.val < 2 ^ 18 := l1
  step with odd_spec j1 (by omega) as ⟨t1, ho1⟩
  step as ⟨n1, en1, _⟩
  obtain ⟨o1, o1'⟩ := ho1 n1 en1
  step with deref_spec as ⟨s1, back1, es1, hback1⟩
  step as ⟨u1, eu1⟩
  rw [← eu1] at o1'
  step with three_at hw u1 _ sN (by decide) (by omega) (by omega) (by omega) as ⟨y1, hy1⟩
  rw [o1', ← o1] at hy1
  step as ⟨z1, ez1⟩
  subst ez1
  step with put_roots s1 (es1 ▸ a10) params.at.SQUARES y1 n1 c1 _ hy1 (Squares.short.1 _ (by omega) (by omega) (by omega)) (by omega) (by omega) (by omega)
    (fun c t => by
      rw [aQ, o1]; push_cast; rw [ej1, v36]
      exact (show G (Relation.Later.root1 t).index = Squares.scan (4 * cut 18 x.slack + 1) 20 32 t from gl (.root1 t)).symm) as ⟨s1', c1', g1, hc1'⟩
  replace g1 := g1.mono (D' := (· < 295)) fun j hj => by omega
  clear hy1 o1 o1' ho1 en1 eu1 l1 l1' m1 ej1 es1
  step as ⟨i40, e40⟩
  step as ⟨i41, e41⟩
  step as ⟨i42, e42⟩
  rw [mul_assoc] at k7
  have v42 : i42.val = x.rank P * (Scores.start (x.shell P) - 1 - x.rank P) := by
    rw [e42, core.num.I128.wrapping_mul_val_eq, e41, core.num.I128.wrapping_sub_val_eq, e40, c128, vbound, vrank]
    show (_ * Int.bmod _ (2 ^ 128)).bmod (2 ^ 128) = _
    rw [b128 (x := _ - _) (by omega) (by omega), b128 (by omega) (by omega)]
  step with within_spec i42 62#u32 c1' (by simp) as ⟨j3, c3, ej3, hc3⟩
  obtain ⟨l3, m3⟩ := kept ej3 v42
  rw [v42] at hc3
  have l3' : j3.val < 2 ^ 62 := l3
  step with odd_spec j3 (by omega) as ⟨t3, ho3⟩
  step as ⟨n3, en3, _⟩
  obtain ⟨o3, o3'⟩ := ho3 n3 en3
  step with deref_spec as ⟨s3, back3, es3, hback3⟩
  step as ⟨p3, ep3⟩
  have vp3 : p3.val = 295 := by omega
  step as ⟨u3, eu3⟩
  rw [← eu3] at o3'
  step with four_spec hw u3 as ⟨y3, hy3⟩
  rw [o3', ← o3] at hy3
  step as ⟨z3, ez3⟩
  subst ez3
  step with put_roots s3 (by rw [es3, hback1]; exact g1) p3 y3 n3 c3 _ hy3 ((Squares.fourSquares _ (by omega) (by omega) (by omega)).1) (by omega) (by omega) (by omega)
    (fun c t => by
      rw [vp3, o3]; push_cast; rw [m3 k6 (by show _ < (2 : ℤ) ^ 62; omega)]
      rw [← mul_assoc]; exact (congrFun Squares.Secrets.later_root3 t).symm.trans ((gl (.root3 t)).trans (coded_root3 t)).symm) as ⟨s3', c3', g3, hc3'⟩
  replace g3 := g3.mono (D' := (· < 299)) fun j hj => by omega
  clear hy3 o3 o3' ho3 en3 eu3 l3 l3' m3 ej3 es3
  step as ⟨i47, e47⟩
  step as ⟨i48, e48⟩
  step as ⟨i49, e49⟩
  have v49 : i49.val = x.radius * (Scores.ends (x.shell P) - x.radius) := by
    rw [e49, c128, e48, core.num.I64.wrapping_mul_val_eq, e47, core.num.I64.wrapping_sub_val_eq, vlast, sr]
    show (_ * Int.bmod _ (2 ^ 64)).bmod (2 ^ 64) = _
    rw [Sq.b64 (x := _ - _) (by omega) (by omega), Sq.b64 (by omega) (by omega)]
  step with within_spec i49 32#u32 c3' (by simp) as ⟨j4, c4, ej4, hc4⟩
  obtain ⟨l4, m4⟩ := kept ej4 v49
  rw [v49] at hc4
  have l4' : j4.val < 2 ^ 32 := l4
  step with odd_spec j4 (by omega) as ⟨t4, ho4⟩
  step as ⟨n4, en4, _⟩
  obtain ⟨o4, o4'⟩ := ho4 n4 en4
  step with deref_spec as ⟨s4, back4, es4, hback4⟩
  step as ⟨p4, ep4⟩
  have vp4 : p4.val = 299 := by omega
  step as ⟨u4, eu4⟩
  rw [← eu4] at o4'
  step with three_at hw u4 _ sR (by decide) (by omega) (by omega) (by omega) as ⟨y4, hy4⟩
  rw [o4', ← o4] at hy4
  step as ⟨z4, ez4⟩
  subst ez4
  step with put_roots s4 (by rw [es4, hback3]; exact g3) p4 y4 n4 c4 _ hy4 (by rw [o4]; push_cast; rw [m4 d2 d3, ← mul_assoc]; exact Squares.radii.1 _ k1 _ d0 d1) (by omega) (by omega) (by omega)
    (fun c t => by
      rw [vp4, o4]; push_cast; rw [m4 d2 d3]
      rw [← mul_assoc]; exact (congrFun Squares.Secrets.later_root4 t).symm.trans ((gl (.root4 t)).trans (coded_root4 t)).symm) as ⟨s4', c4', g4, hc4'⟩
  replace g4 := g4.mono (D' := (· < 302)) fun j hj => by omega
  clear hy4 o4 o4' ho4 en4 eu4 l4 l4' m4 ej4 es4
  step as ⟨i54, e54⟩
  have v54 : i54.val = x.pad r P ^ 2 := by
    rw [e54, core.num.I128.wrapping_mul_val_eq, vpad, ← pow_two]; exact b128 (by omega) (by omega)
  step as ⟨left, eleft⟩
  have vleft : left.val = x.room r P - x.pad r P ^ 2 := by rw [eleft, vroom, v54]
  step with within_spec left 22#u32 c4' (by simp) as ⟨j5, c5, ej5, hc5⟩
  obtain ⟨l5, m5⟩ := kept ej5 vleft
  rw [vleft] at hc5
  have l5' : j5.val < 2 ^ 22 := l5
  step with odd_spec j5 (by omega) as ⟨t5, ho5⟩
  step as ⟨n5, en5, _⟩
  obtain ⟨o5, o5'⟩ := ho5 n5 en5
  step with deref_spec as ⟨s5, back5, es5, hback5⟩
  step as ⟨p5, ep5⟩
  have vp5 : p5.val = 302 := by omega
  step as ⟨u5, eu5⟩
  rw [← eu5] at o5'
  step with three_at hw u5 _ sP (by decide) (by omega) (by omega) (by omega) as ⟨y5, hy5⟩
  rw [o5', ← o5] at hy5
  step as ⟨z5, ez5⟩
  subst ez5
  step with put_roots s5 (by rw [es5, hback4]; exact g4) p5 y5 n5 c5 _ hy5 (Squares.short.2 _ (by omega) (by omega) (by omega)) (by omega) (by omega) (by omega)
    (fun c t => by
      rw [vp5, o5]; push_cast; rw [m5 (by omega) (by show _ < (2 : ℤ) ^ 22; omega)]
      exact (congrFun Squares.Secrets.later_root5 t).symm.trans ((gl (.root5 t)).trans (coded_root5 t)).symm) as ⟨s5', c5', g5, hc5'⟩
  replace g5 := g5.mono (D' := (· < 305)) fun j hj => by omega
  clear hy5 o5 o5' ho5 en5 eu5 l5 l5' m5 ej5 es5
  step as ⟨i59, e59⟩
  step as ⟨i60, e60⟩
  have v60 : i60.val = 2 * x.pad r P - x.room r P + x.pad r P ^ 2 := by omega
  step with within_spec i60 22#u32 c5' (by simp) as ⟨j6, c6, ej6, hc6⟩
  obtain ⟨l6, m6⟩ := kept ej6 v60
  rw [v60] at hc6
  have l6' : j6.val < 2 ^ 22 := l6
  step with odd_spec j6 (by omega) as ⟨t6, ho6⟩
  step as ⟨n6, en6, _⟩
  obtain ⟨o6, o6'⟩ := ho6 n6 en6
  step with deref_spec as ⟨s6, back6, es6, hback6⟩
  step as ⟨p6, ep6⟩
  have vp6 : p6.val = 305 := by omega
  step as ⟨u6, eu6⟩
  rw [← eu6] at o6'
  step with three_at hw u6 _ sP (by decide) (by omega) (by omega) (by omega) as ⟨y6, hy6⟩
  rw [o6', ← o6] at hy6
  step as ⟨z6, ez6⟩
  subst ez6
  step with put_roots s6 (by rw [es6, hback5]; exact g5) p6 y6 n6 c6 _ hy6 (Squares.short.2 _ (by omega) (by omega) (by omega)) (by omega) (by omega) (by omega)
    (fun c t => by
      rw [vp6, o6]; push_cast; rw [m6 (by omega) (by show _ < (2 : ℤ) ^ 22; omega)]
      exact (congrFun Squares.Secrets.later_root6 t).symm.trans ((gl (.root6 t)).trans (coded_root6 t)).symm) as ⟨s6', c6', g6, hc6'⟩
  replace g6 := g6.mono (D' := (· < 308)) fun j hj => by omega
  clear hy6 o6 o6' ho6 en6 eu6 l6 l6' m6 ej6 es6
  step as ⟨i65, e65⟩
  step with within_spec i65 66#u32 c6' (by simp) as ⟨below, c7, ebelow, hc7⟩
  obtain ⟨l7, m7⟩ := kept ebelow rfl
  step as ⟨i66, e66⟩
  step with within_spec i66 66#u32 c7 (by simp) as ⟨above, c8, eabove, hc8⟩
  obtain ⟨l8, m8⟩ := kept eabove rfl
  have l7' : below.val < 2 ^ 66 := l7
  have l8' : above.val < 2 ^ 66 := l8
  have pass : c8.val = 0 ↔ x.Passes r P := by
    rw [hc8, hc7, hc6', hc6, hc5', hc5, hc4', hc4, hc3', hc3, hc1', hc1, Squares.Secrets.Passes, abs_le, ← vgap]
    show (((((((_ ∧ _ ∧ _ < (2 : ℤ) ^ 18) ∧ _ ∧ _ < (2 : ℤ) ^ 62) ∧ _ ∧ _ < (2 : ℤ) ^ 32) ∧ _ ∧ _ < (2 : ℤ) ^ 22) ∧ _ ∧ _ < (2 : ℤ) ^ 22) ∧
      _ ∧ _ < (2 : ℤ) ^ 66) ∧ _ ∧ _ < (2 : ℤ) ^ 66) ↔ _
    omega
  step as ⟨p7, ep7⟩
  have vp7 : p7.val = 308 := by omega
  have l15 : (back6 s6').val.length = 311 := by rw [hback6]; exact g6.1
  step as ⟨s15, back7, es15, ls15, hback7⟩
  step with rest_spec below above (by omega) (by omega) as ⟨y7, hy7⟩
  step as ⟨z7, ez7⟩
  have ly7 : y7.val.length = 3 := by simp
  have lz : s15.length = z7.length := by rw [ls15, ez7]; simp only [alloc.vec.Vec.length, l15, vp7]; simp
  step as ⟨s17, es17⟩
  have wipe {N : Usize} (a : Std.Array I64 N) :
      Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket I64.Insts.ZeroizeDefaultIsZeroes) a ⦃ _ => True ⦄ := by
    obtain ⟨b, hb⟩ := Mldsa.array_zeroize_returns (zeroize.Zeroize.Blanket I64.Insts.ZeroizeDefaultIsZeroes) (fun _ => ⟨_, rfl⟩) a
    rw [hb]; exact (spec_ok _).2 trivial
  step with wipe
  step with wipe
  step as ⟨b, eb⟩
  clear * - hC hback7 es15 ls15 es17 ez7 hy7 g6 hback6 vp7 pass eb gl eG ebelow eabove e65 e66 hT bT vgap ly7 l15
  have l6 := g6.1
  have e : (back7 s17).val = s6'.val.take 308 ++ y7.val ++ s6'.val.drop (308 + y7.val.length) := by
    rw [hback7, hback6, es17, ez7, vp7, List.setSlice!]
    simp [l6]
  have fin := (g6.splice 308 y7.val (by omega) fun c k hk => by
    have q : (below.val : ℤ) * above.val = cut 66 (r.theta - x.gap r P) * cut 66 (r.theta + x.gap r P) := by
      rw [ebelow, eabove, e65, e66, hT, vgap]; rfl
    rw [q] at hy7
    have y := congrArg (·[k]?) hy7
    rw [getElem!_pos y7.val k hk]
    simp only [ints, List.getElem?_map, List.getElem?_eq_getElem hk, Option.map_some] at y
    rw [ly7] at hk
    interval_cases k
    · exact (Option.some.inj y).trans (gl .y1).symm
    · exact (Option.some.inj y).trans (gl .y2).symm
    · exact (Option.some.inj y).trans (gl .z).symm).mono (D' := (· < 311)) fun j hj => by omega
  rw [← e, eG] at fin
  exact ⟨by rw [eb, decide_eq_true_iff, ← pass, UScalar.eq_equiv]; rfl, fin.whole hC⟩

theorem En.coded_pass {d r P} {x : Squares.Secrets} (hr : OnRow d r) (h : x.Passes r P) : coded x r P = (x.filled r P).entry := by
  have bT : (r.theta : ℤ) < 2 ^ 64 := by exact_mod_cast hr.bounds.half.2
  have g := abs_le.1 h.2.2
  have q : cut 66 (r.theta - x.gap r P) * cut 66 (r.theta + x.gap r P) = r.theta ^ 2 - x.gap r P ^ 2 := by
    rw [cut, cut, if_pos ⟨by omega, by omega⟩, if_pos ⟨by omega, by omega⟩]; ring
  have s : cut 18 x.slack = x.slack := if_pos ⟨h.1, h.2.1⟩
  funext e
  rcases e with e | e
  · rfl
  · cases e <;> first | rfl | (simp only [coded, q, s]; rfl)

theorem entries_spec (hw : Words64) {d r st nm P w x} (hr : OnRow d r) (hp : IsPublic st nm P) (hs : IsSecret w x P)
    (hx : x.Honest r P) : relation.entries d st w ⦃ v ok => v.length = 311 ∧ (ok = true ↔ x.Passes r P) ∧
      (x.Passes r P → ints v.val = order (x.filled r P).entry) ⦄ :=
  spec_mono (entries_coded hw hr hp hs hx) fun ⟨v, _⟩ ⟨h1, h2⟩ =>
    ⟨by simpa [order] using congrArg List.length h2, h1, fun c => coded_pass hr c ▸ h2⟩

theorem fills : Fills := by
  intro hw d r st nm P w x hr hp hs hx
  refine spec_mono (entries_spec hw hr hp hs hx) ?_
  rintro ⟨v, ok⟩ ⟨-, h1, h2⟩
  unfold Squares.Secrets.entries
  by_cases c : x.Passes r P
  · simp [h1.2 c, c, h2 c]
  · simp [c, mt h1.1 c]

end Refine.Pingo
