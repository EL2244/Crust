import Refine.GlazeProof.Proof.SystemBase
/-! # Each global constraint of relation.rs -/
noncomputable section
namespace Refine.Glaze.Argument
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze_proof Finset Classical

variable {l : relation.Layout} {g : lppc.Global} {n : ℕ} {φ : Reading → F} {τ : F}

theorem shells : relation.SHELLS.val = 32 := by simp [relation.SHELLS]
theorem vNA : relation.NA.val = 257 := by simp [relation.NA]
theorem vNK : relation.NK.val = 128 := by simp [relation.NK]
theorem vAD : relation.A_DIGITS.val = 4 := by simp [relation.A_DIGITS]
theorem neg_one_i : (((-1)#i64 : I64).val : F) = -1 := by
  rw [show ((-1)#i64 : I64).val = -1 from rfl]; push_cast; rfl
theorem one_i : ((1#i64 : I64).val : F) = 1 := by rw [show (1#i64 : I64).val = 1 from rfl]; push_cast; rfl
theorem half_small (m : ℕ) (hm : m ≤ 10) : 0 ≤ half m ∧ half m < 2 ^ 31 := by
  interval_cases m <;> simp [half]

theorem kappa_digits_is (hl : LayoutIs l) (t : Usize) (ht : t.val < 128) :
    relation.kappa_digits l t ⦃ g => GlobalIs g ⟨fun r => r.one (key t.val) -
      if t.val = 0 then r.digits keyDigit 0 5 else r.digits keyDigit (5 + 3 * (t.val - 1)) 3, 0⟩ ⦄ := by
  unfold relation.kappa_digits
  have k5 : relation.K0_DIGITS.val = 5 := by simp [relation.K0_DIGITS]
  have k3 := hl.kappa_digits
  step with default_has as ⟨g, hg⟩
  step with put_has hl hg (by omega) blkKV t _ rfl (by omega) _ one_canon as ⟨g1, h1⟩
  split
  · rename_i h0
    have h0 : t.val = 0 := by rw [h0]; rfl
    refine spec_mono (digits_has hl h1 blkKD _ _ 0 5 rfl k5 (by omega) (by omega) (by omega) _ (.inr rfl)) fun g2 h2 => ?_
    refine h2.is _ (by omega) (fun r => ?_) rfl
    simp only [one_fp, neg_one_i, h0, if_true, key, keyDigit]; ring
  · rename_i h0
    have h0 : t.val ≠ 0 := fun e => h0 (UScalar.eq_of_val_eq e)
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    refine spec_mono (digits_has hl h1 blkKD _ _ (5 + 3 * (t.val - 1)) 3 (by rw [hi2, hi1, hi, k5, k3]; show _ + (_ - 1) * _ = _; omega)
      k3 (by omega) (by omega) (by omega) _ (.inr rfl)) fun g2 h2 => ?_
    refine h2.is _ (by omega) (fun r => ?_) rfl
    simp only [one_fp, neg_one_i, h0, if_false, key, keyDigit]; ring

theorem one_hot_is (hl : LayoutIs l) {block : Usize} {a : ℕ} (hb : Blk block a) (ha : a ≤ 110) :
    relation.one_hot l block ⦃ g => GlobalIs g ⟨fun r => ∑ t ∈ range 32, r.one (entry a t), 1⟩ ⦄ := by
  unfold relation.one_hot relation.one_hot_loop
  step with default_has as ⟨g, hg⟩
  refine spec_bind (add_loop _ (fun t R => R.one (entry a t)) (fun _ => 1) _ 32 shells hg (by simp) ?_ ?_) fun g1 h1 => ?_
  · intro i it it' g m χ hi e h hm
    simp only [relation.one_hot_loop.body, e, bind_tc_ok]
    step with put_has hl h (by omega) hb i _ rfl (by omega) _ one_canon as ⟨g1, h1⟩
    exact ⟨g1, rfl, h1.mono le_rfl fun R => by rw [one_fp, one_mul]⟩
  · intro it it' g e
    simp [relation.one_hot_loop.body, e]
  · exact (spec_ok _).2 ((h1.aim _ one_canon).is _ (by simp) (fun r => by simp) one_fp)

theorem shifted_is (hl : LayoutIs l) {block : Usize} {a : ℕ} (hb : Blk block a) (ha : a ≤ 110) (shift : U8)
    (hs : shift.val < 32) (index : Usize) (j : ℕ) (hj : index.val = j) (h7 : j < 7) :
    relation.shifted_index l block shift index ⦃ g => GlobalIs g
      ⟨fun r => ∑ t ∈ range 32, ((t + 32 - shift.val) % 32 : ℕ) * r.one (entry a t) - r.one (tail j), 0⟩ ⦄ := by
  unfold relation.shifted_index relation.shifted_index_loop
  have s32 := shells
  step with default_has as ⟨g, hg⟩
  refine spec_bind (add_loop _ (fun t R => ((t + 32 - shift.val) % 32 : ℕ) * R.one (entry a t)) (fun _ => 1) _ 32 shells hg
    (by simp) ?_ ?_) fun g1 h1 => ?_
  · intro i it it' g m χ hi e h hm
    simp only [relation.shifted_index_loop.body, e, bind_tc_ok]
    step as ⟨x, hx⟩
    step as ⟨y, hy⟩
    have hy : y.val = shift.val := by rw [hy]; simp
    step as ⟨z, hz⟩
    have hz : z.val = shift.val := by rw [hz, hy, s32]; omega
    step as ⟨w, hw⟩
    step as ⟨back, hback⟩
    step as ⟨u, hu⟩
    have hu : u.val = (i.val + 32 - shift.val) % 32 := by
      rw [hu, UScalar.cast_val_eq, hback, hw, hx, hz, s32]
      exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; omega)
    step as ⟨f, cf, ef⟩
    step with put_has hl h (by omega) hb i _ rfl (by omega) _ cf as ⟨g1, h1⟩
    exact ⟨g1, rfl, h1.mono le_rfl fun R => by rw [ef, hu]⟩
  · intro it it' g e
    simp [relation.shifted_index_loop.body, e]
  · step with neg_spec _ one_canon as ⟨f, cf, ef⟩
    refine spec_mono (put_has hl h1 (by simp) blkTAIL index j hj (by omega) _ cf) fun g2 h2 => ?_
    refine h2.is _ (by simp) (fun r => ?_) rfl
    simp only [ef, one_fp, tail]; ring

theorem top_part_is (hl : LayoutIs l) :
    relation.top_part l ⦃ g => GlobalIs g ⟨fun r => ∑ u ∈ range 32, r.one (hotH u) - r.one (hotJ 31), 0⟩ ⦄ := by
  unfold relation.top_part relation.top_part_loop
  have s32 := shells
  step with default_has as ⟨g, hg⟩
  refine spec_bind (add_loop _ (fun t R => R.one (hotH t)) (fun _ => 1) _ 32 shells hg (by simp) ?_ ?_) fun g1 h1 => ?_
  · intro i it it' g m χ hi e h hm
    simp only [relation.top_part_loop.body, e, bind_tc_ok]
    step with put_has hl h (by omega) blkHB i _ rfl (by omega) _ one_canon as ⟨g1, h1⟩
    exact ⟨g1, rfl, h1.mono le_rfl fun R => by rw [one_fp, one_mul, hotH]⟩
  · intro it it' g e
    simp [relation.top_part_loop.body, e]
  · step as ⟨i, hi⟩
    step with neg_spec _ one_canon as ⟨f, cf, ef⟩
    refine spec_mono (put_has hl h1 (by simp) blkJB i 31 (by rw [hi, s32]) (by omega) _ cf) fun g2 h2 => ?_
    refine h2.is _ (by simp) (fun r => ?_) rfl
    simp only [ef, one_fp, hotJ]; ring

theorem ends_get (ends : Array U32 63#usize) (i : ℕ) (hi : i < ends.val.length) :
    (nats ends.val).getD i 0 = ends.val[i].val := by
  simp [nats, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

theorem within_is (hl : LayoutIs l) (ends : Array U32 63#usize) (sign : field.Fp) (cs : Canon sign) (digits : Usize) (d : ℕ)
    (hd : digits.val = d) (h12 : d ≤ 12) :
    relation.within l ends sign digits ⦃ g => GlobalIs g
      ⟨fun r => fp sign * (r.shellEnd (nats ends.val) - r.one (vecK 257)) - r.digits digit d 4, half 4⟩ ⦄ := by
  unfold relation.within relation.within_loop0 relation.within_loop1
  have s32 := shells
  have len : ends.val.length = 63 := by simp
  step with default_has as ⟨g, hg⟩
  step with neg_spec _ cs as ⟨f, cf, ef⟩
  step with put_has hl hg (by omega) blkKB 257#usize 257 rfl (by omega) _ cf as ⟨g1, h1⟩
  step as ⟨i, hi⟩
  refine spec_bind (add_loop _ (fun t R => fp sign * (((nats ends.val).getD t 0 : ℕ) * R.one (hotJ t))) (fun _ => 1) _ 31
    (by rw [hi, s32]) h1 (by simp) ?_ ?_) fun g2 h2 => ?_
  · intro i it it' g m χ hi e h hm
    simp only [relation.within_loop0.body, e, bind_tc_ok]
    step as ⟨x, hx⟩
    step as ⟨y, hy⟩
    step as ⟨u, cu, eu⟩
    step with mul_spec _ _ cs cu as ⟨v, cv, ev⟩
    step with put_has hl h (by omega) blkJB i _ rfl (by omega) _ cv as ⟨g1, h1⟩
    refine ⟨g1, rfl, h1.mono le_rfl fun R => ?_⟩
    rw [ev, eu, ends_get ends _ (by omega), hy, hx, hotJ, mul_assoc]; simp
  · intro it it' g e
    simp [relation.within_loop0.body, e]
  refine spec_bind (add_loop _ (fun t R => fp sign * (((nats ends.val).getD (31 + t) 0 : ℕ) * R.one (hotH t))) (fun _ => 1) _ 32
    s32 h2 (by simp) ?_ ?_) fun g3 h3 => ?_
  · intro i it it' g m χ hi e h hm
    simp only [relation.within_loop1.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    have hb : b.val = 31 + i.val := by rw [hb, ha, s32]
    step as ⟨x, hx⟩
    step as ⟨y, hy⟩
    step as ⟨u, cu, eu⟩
    step with mul_spec _ _ cs cu as ⟨v, cv, ev⟩
    step with put_has hl h (by omega) blkHB i _ rfl (by omega) _ cv as ⟨g1, h1⟩
    refine ⟨g1, rfl, h1.mono le_rfl fun R => ?_⟩
    rw [ev, eu, ← hb, ends_get ends _ (by omega), hy, hx, hotH, mul_assoc]; simp
  · intro it it' g e
    simp [relation.within_loop1.body, e]
  step with digits_has hl h3 blkDIGITS digits 4#usize d 4 hd rfl (by omega) (by simp) (by omega) (-1)#i64 (.inr rfl) as ⟨g4, h4⟩
  step with half_has 4#usize (by simp) as ⟨y, hy⟩
  have := half_small 4 (by omega)
  step with from_i64_spec y (by rw [hy, abs_lt]; omega) as ⟨t, ct, et⟩
  refine (h4.aim t ct).is _ (by simp) (fun r => ?_) (by rw [et, hy])
  simp only [ef, Reading.shellEnd, vecK, digit, mul_sub, mul_add, mul_sum]; push_cast; ring

theorem varsigma_is (hl : LayoutIs l) :
    relation.varsigma l ⦃ g => GlobalIs g ⟨fun r => r.one (vecK 256) - r.digits digit 16 6, half 6⟩ ⦄ := by
  unfold relation.varsigma
  step with default_has as ⟨g, hg⟩
  step with put_has hl hg (by omega) blkKB 256#usize 256 rfl (by omega) _ one_canon as ⟨g1, h1⟩
  step with plan_has l as ⟨dp, p0, p1, p2, p3, p4, p5, p6, p7, p8⟩
  step with digits_has hl h1 blkDIGITS _ 6#usize 16 6 p3 rfl (by omega) (by simp) (by omega) (-1)#i64 (.inr rfl) as ⟨g4, h4⟩
  step with half_has 6#usize (by simp) as ⟨y, hy⟩
  have := half_small 6 (by omega)
  step with from_i64_spec y (by rw [hy, abs_lt]; omega) as ⟨t, ct, et⟩
  refine (h4.aim t ct).is _ (by simp) (fun r => ?_) (by rw [et, hy])
  simp only [one_fp, vecK, digit]; push_cast; ring

theorem with_k_has (hl : LayoutIs l) {block : Usize} {a : ℕ} (hb : Blk block a) (ha : a ≤ 129) (x : field.Fp) (cx : Canon x) :
    relation.with_k l block x ⦃ g => Has g 257 (fun r => fp x * ∑ t ∈ range 257, r.two (vecK t) (entry a t)) 0 ⦄ := by
  unfold relation.with_k relation.with_k_loop
  step with default_has as ⟨g, hg⟩
  refine spec_mono (add_loop _ (fun t R => fp x * R.two (vecK t) (entry a t)) (fun _ => 1) _ 257 rfl hg (by simp) ?_ ?_)
    fun g1 h1 => h1.mono (by simp) fun r => by rw [zero_add, mul_sum]
  · intro i it it' g m χ hi e h hm
    simp only [relation.with_k_loop.body, e, bind_tc_ok]
    have := h.quad
    step with at_blk hl blkKB i as ⟨r, c, e1⟩
    step with at_blk hl hb i as ⟨r2, c2, e2⟩
    step as ⟨v, hv⟩
    have e3 : (r2.val, c.val) = entry a i.val := by
      simp only [entry, Prod.mk.injEq] at e1 e2 ⊢; omega
    exact ⟨_, rfl, h.addQuad hv e1 e3 (by show 112 + _ < _; omega) (entry_col _ _) (by show a + _ < _; omega) cx⟩
  · intro it it' g e
    simp [relation.with_k_loop.body, e]

theorem pad_low_is (hl : LayoutIs l) (b2 : I64) (b : ℕ) (hb : b2.val = b ^ 2) (h16 : b < 2 ^ 16) :
    relation.pad_low l b2 ⦃ g => GlobalIs g ⟨fun r => -r.kk - r.digits digit 22 6, (half 6 - b ^ 2 : ℤ)⟩ ⦄ := by
  unfold relation.pad_low
  have bb : (b : ℤ) ^ 2 < 2 ^ 32 := by
    have : b ^ 2 < 2 ^ 32 := by nlinarith
    exact_mod_cast this
  have b0 : 0 ≤ (b : ℤ) ^ 2 := by positivity
  step with neg_spec _ one_canon as ⟨f, cf, ef⟩
  step with with_k_has hl blkKB (by omega) f cf as ⟨g, hg⟩
  step with plan_has l as ⟨dp, p0, p1, p2, p3, p4, p5, p6, p7, p8⟩
  step with digits_has hl hg blkDIGITS _ 6#usize 22 6 p4 rfl (by omega) (by simp) (by omega) (-1)#i64 (.inr rfl) as ⟨g4, h4⟩
  step with half_has 6#usize (by simp) as ⟨y, hy⟩
  have hy : y.val = half 6 := hy
  have := half_small 6 (by omega)
  step as ⟨z, hz⟩
  step with from_i64_spec z (by rw [hz, hy, hb, abs_lt]; omega) as ⟨t, ct, et⟩
  refine (h4.aim t ct).is _ (by simp) (fun r => ?_) (by rw [et, hz, hy, hb])
  simp only [ef, one_fp, vecK, digit, Reading.kk]; push_cast; ring

theorem pad_high_is (hl : LayoutIs l) (b2 : I64) (b : ℕ) (hb : b2.val = b ^ 2) (h16 : b < 2 ^ 16) :
    relation.pad_high l b2 ⦃ g => GlobalIs g
      ⟨fun r => r.kk + 2 * r.one (vecK 256) - r.digits digit 28 6, (half 6 + b ^ 2 : ℤ)⟩ ⦄ := by
  unfold relation.pad_high
  have bb : (b : ℤ) ^ 2 < 2 ^ 32 := by
    have : b ^ 2 < 2 ^ 32 := by nlinarith
    exact_mod_cast this
  have b0 : 0 ≤ (b : ℤ) ^ 2 := by positivity
  step with with_k_has hl blkKB (by omega) _ one_canon as ⟨g, hg⟩
  step as ⟨f, cf, ef⟩
  step with put_has hl hg (by omega) blkKB 256#usize 256 rfl (by omega) _ cf as ⟨g1, h1⟩
  step with plan_has l as ⟨dp, p0, p1, p2, p3, p4, p5, p6, p7, p8⟩
  step with digits_has hl h1 blkDIGITS _ 6#usize 28 6 p5 rfl (by omega) (by simp) (by omega) (-1)#i64 (.inr rfl) as ⟨g4, h4⟩
  step with half_has 6#usize (by simp) as ⟨y, hy⟩
  have hy : y.val = half 6 := hy
  have := half_small 6 (by omega)
  step as ⟨z, hz⟩
  step with from_i64_spec z (by rw [hz, hy, hb, abs_lt]; omega) as ⟨t, ct, et⟩
  refine (h4.aim t ct).is _ (by simp) (fun r => ?_) (by rw [et, hz, hy, hb])
  have e2 : fp f = 2 := by rw [ef]; rfl
  simp only [e2, one_fp, vecK, digit, Reading.kk]; push_cast; ring

theorem cut_is (hl : LayoutIs l) : relation.cut l ⦃ g => GlobalIs g
    ⟨fun r => ∑ t ∈ range 257, r.two (vecK t) (vecF t) - 9 ^ 6 * r.one (vecF 257) - r.digits digit 42 6, 0⟩ ⦄ := by
  unfold relation.cut
  step with with_k_has hl blkFB (by omega) _ one_canon as ⟨g, hg⟩
  step with from_i64_spec 531441#i64 (by decide) as ⟨f, cf, ef⟩
  step with neg_spec _ cf as ⟨f1, cf1, ef1⟩
  step with put_has hl hg (by omega) blkFB 257#usize 257 rfl (by omega) _ cf1 as ⟨g1, h1⟩
  step with plan_has l as ⟨dp, p0, p1, p2, p3, p4, p5, p6, p7, p8⟩
  refine spec_mono (digits_has hl h1 blkDIGITS _ _ 42 6 p7 rfl (by omega) (by simp) (by omega) _ (.inr rfl)) fun g4 h4 => ?_
  refine h4.is _ (by simp) (fun r => ?_) rfl
  have e2 : fp f = 9 ^ 6 := by rw [ef]; norm_num
  simp only [ef1, e2, one_fp, neg_one_i, vecF, digit]; ring

theorem top_of_cut_is (hl : LayoutIs l) :
    relation.top_of_cut l ⦃ g => GlobalIs g ⟨fun r => r.one (vecF 257) - r.digits digit 34 8, 0⟩ ⦄ := by
  unfold relation.top_of_cut
  step with default_has as ⟨g, hg⟩
  step with put_has hl hg (by omega) blkFB 257#usize 257 rfl (by omega) _ one_canon as ⟨g1, h1⟩
  step with plan_has l as ⟨dp, p0, p1, p2, p3, p4, p5, p6, p7, p8⟩
  refine spec_mono (digits_has hl h1 blkDIGITS _ _ 34 8 p6 rfl (by omega) (by simp) (by omega) _ (.inr rfl)) fun g4 h4 => ?_
  refine h4.is _ (by simp) (fun r => ?_) rfl
  simp only [one_fp, neg_one_i, vecF, digit]; ring

theorem slack_top : relation.SLACK_TOP ⦃ y => y.val = 99514690 ⦄ := by
  unfold relation.SLACK_TOP
  have s : relation.SLACK.val = 2141450960 := by simp [relation.SLACK]
  have d : relation.SLACK_DIGITS.val = 10 := by simp [relation.SLACK_DIGITS]
  step with half_has _ d.le as ⟨y, hy⟩
  have hy : y.val = 1743392200 := by rw [hy, d]; decide
  step as ⟨z, hz⟩
  step as ⟨w, hw⟩
  rw [hw, hz, hy, s]; decide

theorem score_is (hl : LayoutIs l) (m : U64) (sent hb : field.Fp) (c1 : Canon sent) (c2 : Canon hb) :
    relation.score l m sent hb ⦃ g => GlobalIs g ⟨fun r => (m.val : F) * r.two (vecK 257) (vecF 257) - r.one (tail 2) -
      r.digits digit 48 10 - 99514690 * r.one (digit 58), -fp sent - fp hb⟩ ⦄ := by
  unfold relation.score
  have d : relation.SLACK_DIGITS.val = 10 := by simp [relation.SLACK_DIGITS]
  step with default_has as ⟨g, hg⟩
  have := hg.quad
  step with at_blk hl blkKB 257#usize as ⟨r, c, e1⟩
  step with at_blk hl blkFB 257#usize as ⟨r2, c', e2⟩
  step with plan_has l as ⟨dp, p0, p1, p2, p3, p4, p5, p6, p7, p8⟩
  step as ⟨f, cf, ef⟩
  step as ⟨v, hv⟩
  have e3 : (r2.val, c.val) = entry 129 257 := by
    simp only [entry, Prod.mk.injEq] at e1 e2 ⊢; omega
  have h0 := hg.addQuad hv (p := entry 112 257) e1 e3 (by decide) (by decide) (by decide) cf
  step with neg_spec _ one_canon as ⟨f1, cf1, ef1⟩
  step with put_has hl h0 (by omega) blkTAIL relation.EXP 2 (by simp [relation.EXP]) (by omega) _ cf1 as ⟨g1, h1⟩
  step with digits_has hl h1 blkDIGITS _ _ 48 10 p8 d (by omega) (by simp) (by omega) (-1)#i64 (.inr rfl) as ⟨g2, h2⟩
  step as ⟨i, hi⟩
  step with slack_top as ⟨y, hy⟩
  step with from_i64_spec y (by rw [hy]; decide) as ⟨f2, cf2, ef2⟩
  step with neg_spec _ cf2 as ⟨f3, cf3, ef3⟩
  step with put_has hl h2 (by omega) blkDIGITS i 58 (by rw [hi, p8, d]) (by omega) _ cf3 as ⟨g3, h3⟩
  step with neg_spec _ c1 as ⟨f4, cf4, ef4⟩
  step with sub_spec _ _ cf4 c2 as ⟨f5, cf5, ef5⟩
  refine (h3.aim f5 cf5).is _ (by simp) (fun r => ?_) (by rw [ef5, ef4])
  simp only [ef, ef1, ef2, ef3, hy, one_fp, vecK, vecF, digit, tail]; push_cast; ring

theorem link_is (hl : LayoutIs l) (j : Usize) (hj : j.val < 4) (a b : field.Fp) (ca : Canon a) (cb : Canon b) :
    relation.link l j a b ⦃ g => GlobalIs g ⟨fun r => r.one (tail (3 + j.val)) + fp a * r.one (tail 2), fp b⟩ ⦄ := by
  unfold relation.link
  have k : relation.LINK.val = 3 := by simp [relation.LINK]
  step with default_has as ⟨g, hg⟩
  step as ⟨i, hi⟩
  step with put_has hl hg (by omega) blkTAIL i (3 + j.val) (by rw [hi, k]) (by omega) _ one_canon as ⟨g1, h1⟩
  step with put_has hl h1 (by omega) blkTAIL relation.EXP 2 (by simp [relation.EXP]) (by omega) _ ca as ⟨g2, h2⟩
  refine (h2.aim b cb).is _ (by simp) (fun r => ?_) rfl
  simp only [one_fp, tail]; ring

end Refine.Glaze.Argument
