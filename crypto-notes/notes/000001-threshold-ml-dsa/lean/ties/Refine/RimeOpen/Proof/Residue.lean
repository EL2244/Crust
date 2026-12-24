import Refine.RimeOpen.Proof.Spread
import Refine.Rime.Proof.GroupNew
import Refine.Rime.Proof.ShareKeys
/-! # audit.rs: blur, the share's image, the residue and the encoding of a response -/
noncomputable section
namespace Rime.Tie.OpenTie
variable [Form]
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime Rime.Encoding Rime.Open
open Common hiding fixed
open Rime.Tie.Key (or_neg)
open Rime.Tie.Kern (index_get slice_get cast_32_64 wrapping_add_i64)

theorem blur_spec (x : arith.Pair) {y : Pair} (hx : IsPair (2 ^ 21) x y) (j : Usize) (hj : j.val < 160) :
    audit.blur x j ⦃ r => r.val = dither y j.val ∧ |r.val| ≤ 2 ^ 34 ⦄ := by
  obtain ⟨⟨s1, s2⟩, hp, h1, h2⟩ := hx
  unfold audit.blur
  have hq : j.val / 256 = 0 := by omega
  have hm : j.val % 256 = j.val := by omega
  step as ⟨a, ha⟩
  refine spec_bind (vec_index x.one a (by rw [s1, ha]; omega)) fun p hp' => ?_
  step as ⟨b, hb⟩
  refine spec_bind (index_get p b (by rw [hb]; simp; omega)) fun u hu => ?_
  try simp only [Std.lift, bind_tc_ok]
  have hu' : (IScalar.cast .I64 u).val = (pair x).1 ⟨j.val, by omega⟩ := by
    rw [cast_32_64, hu, hp', ha, hb]; simp only [pair, vz, coef, hq, hm]; rfl
  have bu : |(pair x).1 ⟨j.val, by omega⟩| ≤ 2 ^ 21 := by
    have := in_abs h1 (i := j.val) (by rw [s1]; omega); simpa [pair, vz] using this
  refine spec_bind (I64.mul_spec (by rw [hu']; rw [abs_le] at bu; scalar_tac) (by rw [hu']; rw [abs_le] at bu; scalar_tac)) fun v hv => ?_
  step as ⟨a2, ha2⟩
  refine spec_bind (vec_index x.two a2 (by rw [s2, ha2]; omega)) fun p2 hp2 => ?_
  step as ⟨b2, hb2⟩
  refine spec_bind (index_get p2 b2 (by rw [hb2]; simp; omega)) fun u2 hu2 => ?_
  try simp only [Std.lift, bind_tc_ok]
  have hu2' : (IScalar.cast .I64 u2).val = (pair x).2 ⟨j.val, by omega⟩ := by
    rw [cast_32_64, hu2, hp2, ha2, hb2]; simp only [pair, vz, coef, hq, hm]; rfl
  have bu2 : |(pair x).2 ⟨j.val, by omega⟩| ≤ 2 ^ 21 := by
    have := in_abs h2 (i := j.val) (by rw [s2]; omega); simpa [pair, vz] using this
  rw [abs_le] at bu bu2
  have n4 : (4096#i64 : I64).val = 4096 := rfl
  rw [n4] at hv
  refine spec_mono (I64.add_spec (by rw [hv, hu', hu2']; scalar_tac) (by rw [hv, hu', hu2']; scalar_tac)) fun r hr => ⟨?_, ?_⟩
  · rw [hr, hv, hu', hu2', dither, ← hp]
    simp only [show j.val % 1280 = j.val by omega]; push_cast; ring
  · rw [hr, hv, hu', hu2', abs_le]; constructor <;> push_cast <;> omega

theorem wrapping_sub_i32 (x y : I32) (h : (x.val - y.val).natAbs < 2 ^ 31) : (core.num.I32.wrapping_sub x y).val = x.val - y.val := by
  rw [core.num.I32.wrapping_sub_val_eq]; exact Int.bmod_eq_of_le (by omega) (by omega)

theorem fold_poly_spec (x out : Poly) (hx : In1 (-(2 ^ 25)) (2 ^ 25 + 1) x) :
    audit.fold_poly x out ⦃ r => ∀ k < 256, co1 r k = 2 ^ 19 - co1 x k ⦄ := by
  unfold audit.fold_poly audit.fold_poly_loop
  refine range_loop _ 256 (fun i (r : Poly) => ∀ k < i, co1 r k = 2 ^ 19 - co1 x k) _ _ _ rfl (by simp) (by simp) ?_ ?_
  · rintro i it it' r hi e hr
    unfold audit.fold_poly_loop.body
    simp only [e, bind_tc_ok]
    have hs : (1#i32 <<< 19#i32 : Result I32) ⦃ s => s.val = 2 ^ 19 ⦄ := by
      refine spec_mono (IScalar.ShiftLeft_IScalar_spec (1#i32) (19#i32) (by decide) (by decide)) fun s hs => ?_
      rw [hs.1]; decide
    refine spec_bind hs fun s hs => spec_bind (index_get x i (by simpa using hi)) fun u hu => ?_
    try simp only [Std.lift, bind_tc_ok]
    have bu := hx i.val hi
    have hw : (core.num.I32.wrapping_sub s u).val = 2 ^ 19 - co1 x i.val := by
      rw [wrapping_sub_i32 _ _ (by rw [hs, hu]; simp only [co1] at bu; omega), hs, hu]; rfl
    refine spec_bind (Array.update_spec r i _ (by simpa using hi)) fun r' hr' => (spec_ok _).2 ⟨_, rfl, fun k hk => ?_⟩
    rw [co1, hr', Kern.get_set r i _ (by simpa using hi)]
    split_ifs with q
    · subst q; exact hw
    · exact hr k (by omega)
  · intro it r e hr
    unfold audit.fold_poly_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hr⟩
theorem fold_loop_spec (z : Slice Poly) (hz : In (-(2 ^ 25)) (2 ^ 25 + 1) z.val) (out : alloc.vec.Vec Poly)
    (ho : out.val.length = z.val.length) : audit.fold_loop ⟨0#usize, z.len⟩ z out ⦃ x => x.val.length = z.val.length ∧
      ∀ l < z.val.length, ∀ k < 256, co1 x.val[l]! k = 2 ^ 19 - co1 z.val[l]! k ⦄ := by
  unfold audit.fold_loop
  refine range_loop _ z.val.length (fun i (x : alloc.vec.Vec Poly) => x.val.length = z.val.length ∧
    ∀ l < i, ∀ k < 256, co1 x.val[l]! k = 2 ^ 19 - co1 z.val[l]! k) _ _ _ (by simp [Slice.len]) (by simp)
    ⟨ho, by simp⟩ ?_ ?_
  · rintro l it it' x hl e ⟨h1, h2⟩
    unfold audit.fold_loop.body
    simp only [e, bind_tc_ok]
    refine spec_bind (slice_get z l hl) fun a ha => ?_
    refine spec_bind (Steer.vec_put x l (by omega)) fun ⟨a1, back⟩ ⟨h3, h4⟩ => ?_
    refine spec_bind (fold_poly_spec a a1 (by rw [ha]; exact hz _ (get_mem hl))) fun a2 h5 => (spec_ok _).2 ⟨_, rfl, ?_, fun m hm k hk => ?_⟩
    · rw [h4]; simp [h1]
    · rw [h4, Rime.Tie.get_set _ _ _ _ (by omega)]
      split_ifs with q
      · subst q; rw [h5 k hk, ha]
      · exact h2 m (by omega) k hk
  · intro it x e h
    unfold audit.fold_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
theorem fold_spec (z : Slice Poly) (hz : In (-(2 ^ 25)) (2 ^ 25 + 1) z.val) :
    audit.fold z ⦃ r => r.val.length = z.val.length ∧ ∀ i < 256 * z.val.length, coef r.val i = 2 ^ 19 - coef z.val i ⦄ := by
  unfold audit.fold
  refine spec_bind (zeros_eq _) fun v hv => spec_bind (wiped_spec _ v) fun out ho => ?_
  refine spec_mono (fold_loop_spec z hz out (by rw [ho, hv]; simp [Slice.len])) fun r hr => ⟨hr.1, fun i hi => ?_⟩
  have := hr.2 (i / 256) (by omega) (i % 256) (by omega)
  simpa [coef] using this

theorem put_response_spec (out : alloc.vec.Vec U8) (z : Slice Poly) (hz : z.val.length = 5 ∧ In (-(2 ^ 25)) (2 ^ 25 + 1) z.val)
    (hl : out.val.length + 3200 ≤ Usize.max) : audit.put_response out z ⦃ r =>
      bytes r.val = bytes out.val ++ bitPack 20 fun j : Fin (5 * 256) => ((2 ^ 19 - vz 5 z.val j) % 2 ^ 20).toNat ⦄ := by
  unfold audit.put_response
  refine spec_bind (fold_spec z hz.2) fun w ⟨h1, h2⟩ => ?_
  refine spec_mono (pack_put_spec out (alloc.vec.Vec.deref w) 20#u32 (by decide) (by rw [Slice.length, deref_val, h1, hz.1]; simpa using hl))
    fun r hr => ?_
  rw [hr]
  refine congrArg (bytes out.val ++ ·) (bitPack_congr (by rw [Slice.length, deref_val, h1, hz.1]) fun j => ?_)
  simp only [Fin.coe_cast, deref_val, vz]
  rw [h2 j.val (by rw [hz.1]; exact j.isLt)]
  rfl
theorem and_mask32 (x m : I32) (hm : m.val = -1 ∨ m.val = 0) : (m &&& x).val = if m.val = -1 then x.val else 0 := by
  show (m.bv &&& x.bv).toInt = _
  rcases hm with h | h
  · have hb : m.bv = BitVec.allOnes 32 := BitVec.toInt_inj.1 (by rw [show m.bv.toInt = m.val from rfl, h]; rfl)
    rw [hb, BitVec.allOnes_and, if_pos h]; rfl
  · have hb : m.bv = 0#32 := BitVec.toInt_inj.1 (by rw [show m.bv.toInt = m.val from rfl, h]; rfl)
    rw [hb, BitVec.zero_and, if_neg (by omega)]; rfl
theorem centre_spec (a : I32) : audit.centre a ⦃ r => r.val = ((a.val : Fq)).valMinAbs ⦄ := by
  unfold audit.centre
  refine spec_bind (freeze_spec a) fun r hr => ?_
  have hr' : 0 ≤ r.val ∧ r.val < 8380417 := by rw [hr, q_int]; omega
  refine spec_bind (I32.sub_spec (by rw [fips_q]; scalar_tac) (by rw [fips_q]; scalar_tac)) fun i hi => ?_
  rw [fips_q] at hi
  refine spec_bind (I32.div_spec (by decide) (by scalar_tac)) fun i1 hi1 => ?_
  have hi1' : i1.val = 4190208 := by rw [hi1, hi]; rfl
  try simp only [Std.lift, bind_tc_ok]
  have hw : (core.num.I32.wrapping_sub i1 r).val = 4190208 - r.val := by rw [wrapping_sub_i32 _ _ (by omega), hi1']
  generalize core.num.I32.wrapping_sub i1 r = w at hw ⊢
  refine spec_bind (Key.shr_val w 31#i32 31 rfl (by decide)) fun s hs => ?_
  have hs' : s.val = if r.val > 4190208 then -1 else 0 := by
    rw [hs, hw]; split_ifs <;> omega
  try simp only [Std.lift, bind_tc_ok]
  have hq : (fips.Q).val = 8380417 := fips_q
  have hm := and_mask32 fips.Q s (by rw [hs']; split_ifs <;> simp)
  generalize s &&& fips.Q = m at hm ⊢
  refine (spec_ok _).2 ?_
  have ev : ((a.val : Fq)).val = r.val.toNat := by
    have := ZMod.val_intCast (n := q) a.val
    have e2 : (((a.val : Fq)).val : ℤ) = r.val := by rw [this, hr]
    omega
  have hq2 : ((q : ℕ) / 2 : ℕ) = 4190208 := by norm_num [q]
  have hqn : ((q : ℕ) : ℤ) = 8380417 := q_int
  rw [wrapping_sub_i32 _ _ (by rw [hm, hs', hq]; split_ifs <;> omega), hm, hs', hq, ZMod.valMinAbs_def_pos, ev, hq2, hqn]
  by_cases c : r.val > 4190208
  · rw [if_pos c, if_pos rfl, if_neg (by omega)]; omega
  · rw [if_neg c, if_neg (by norm_num), if_pos (by omega)]; omega
theorem residue_poly_spec (ct1 high out : Poly) (hct : ∀ k < 256, |co1 ct1 k| ≤ 49 * 8380417)
    (hhi : ∀ k < 256, 0 ≤ co1 high k ∧ co1 high k < 1024) (hout : In1 0 8380417 out) : audit.residue_poly ct1 high out ⦃ r =>
      ∀ k < 256, co1 r k = (((co1 out k - co1 ct1 k - (co1 high k * 8192 + 4096) : ℤ)) : Fq).valMinAbs ⦄ := by
  unfold audit.residue_poly audit.residue_poly_loop
  refine range_loop _ 256 (fun i (r : Poly) => ∀ k < 256, co1 r k = if k < i then
      (((co1 out k - co1 ct1 k - (co1 high k * 8192 + 4096) : ℤ)) : Fq).valMinAbs else co1 out k) _ _ _ rfl (by simp)
    (fun k _ => by simp) ?_ ?_
  · rintro i it it' r hi e hr
    unfold audit.residue_poly_loop.body
    simp only [e, bind_tc_ok]
    refine spec_bind (index_get r i (by simpa using hi)) fun a ha => spec_bind (index_get ct1 i (by simpa using hi)) fun b hb => ?_
    have ha' : a.val = co1 out i.val := by rw [ha, show (r.val[i.val]!).val = co1 r i.val from rfl, hr i.val hi, if_neg (by omega)]
    have hb' : b.val = co1 ct1 i.val := by rw [hb]; rfl
    have b1 := hout i.val hi
    have b2 := hct i.val hi
    rw [abs_le] at b2
    try simp only [Std.lift, bind_tc_ok]
    have h3 : (core.num.I32.wrapping_sub a b).val = co1 out i.val - co1 ct1 i.val := by
      rw [wrapping_sub_i32 _ _ (by rw [ha', hb']; omega), ha', hb']
    generalize core.num.I32.wrapping_sub a b = d at h3 ⊢
    refine spec_bind (index_get high i (by simpa using hi)) fun u hu => ?_
    have hu' : u.val = co1 high i.val := by rw [hu]; rfl
    have b3 := hhi i.val hi
    refine spec_bind (I32.mul_spec (by rw [hu']; scalar_tac) (by rw [hu']; scalar_tac)) fun m hm => ?_
    refine spec_bind (I32.add_spec (by rw [hm, hu']; scalar_tac) (by rw [hm, hu']; scalar_tac)) fun m2 hm2 => ?_
    try simp only [Std.lift, bind_tc_ok]
    have h7 : (core.num.I32.wrapping_sub d m2).val = co1 out i.val - co1 ct1 i.val - (co1 high i.val * 8192 + 4096) := by
      rw [wrapping_sub_i32 _ _ (by rw [h3, hm2, hm, hu']; simp; omega), h3, hm2, hm, hu']; simp
    refine spec_bind (centre_spec _) fun c hc => ?_
    refine spec_bind (Array.update_spec r i c (by simpa using hi)) fun r' hr' => (spec_ok _).2 ⟨_, rfl, fun k hk => ?_⟩
    rw [co1, hr', Kern.get_set r i _ (by simpa using hi)]
    split_ifs with q1 q2 q2
    · subst q1; rw [hc, h7]
    · subst q1; omega
    · rw [← co1, hr k hk, if_pos (by omega)]
    · rw [← co1, hr k hk, if_neg (by omega)]
  · intro it r e hr
    unfold audit.residue_poly_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, fun k hk => by rw [hr k hk, if_pos hk]⟩
theorem weight_open {row : params.Row} {ℓ : Line} (hr : IsRowOpen row ℓ) {i s c : U16} {j : Fin ℓ.n} {S C : Finset (Fin ℓ.n)}
    (hi : IsParty i j) (hs : IsSet s S) (hc : IsSet c C) (hn : ℓ.n ≤ 16) :
    params.Row.weight row i s c ⦃ r => r.val = if (S \ C).min = some j then 1 else 0 ⦄ := by
  unfold params.Row.weight
  have hh : IsSet (s &&& ~~~c) (S \ C) := by
    refine Nat.eq_of_testBit_eq fun k => ?_
    rw [UScalar.val_and, Nat.testBit_and, hs, Bool.eq_iff_iff, Bool.and_eq_true, testBit_setNo, testBit_setNo]
    have e : (~~~c).val = 2 ^ 16 - (setNo C + 1) := by
      rw [← hc]; show (~~~ c.bv).toNat = _; rw [BitVec.toNat_not]; show 2 ^ 16 - 1 - c.val = _; omega
    rw [e, Nat.testBit_two_pow_sub_succ (by rw [← hc]; exact u16_lt c), Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      ← Bool.not_eq_true, testBit_setNo]
    exact ⟨fun ⟨⟨h, m⟩, _, n⟩ => ⟨h, Finset.mem_sdiff.2 ⟨m, fun x => n ⟨h, x⟩⟩⟩,
      fun ⟨h, m⟩ => ⟨⟨h, (Finset.mem_sdiff.1 m).1⟩, by omega, fun ⟨_, x⟩ => (Finset.mem_sdiff.1 m).2 x⟩⟩
  simp only [Std.lift, bind_tc_ok]
  step with has_model hh hi as ⟨b, hb⟩
  by_cases hm : j ∈ S \ C
  · simp only [hb, hm, decide_true, if_true, hr.form, form_eq, bind_tc_ok, decide_true]
    refine spec_bind (place_model hh hi) fun p hp => (spec_ok _).2 ?_
    have key : (S \ C).min = some j ↔ rank (S \ C) j = 0 := by
      constructor
      · intro e
        rw [rank, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro x hx hlt
        have := Finset.min_le hx
        rw [e] at this
        exact absurd (WithTop.coe_le_coe.1 this) (not_le.2 hlt)
      · intro e
        rw [rank, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at e
        exact le_antisymm (Finset.min_le hm) (Finset.le_min fun x hx => WithTop.coe_le_coe.2 (not_lt.1 (e hx)))
    have hp0 : p = 0#usize ↔ rank (S \ C) j = 0 := by
      rw [← hp]; constructor
      · intro e; rw [e]; rfl
      · intro e; exact UScalar.eq_of_val_eq e
    by_cases q : rank (S \ C) j = 0
    · rw [if_pos (key.2 q)]; simp [core.convert.num.FromI32Bool.from, hp0.2 q]
    · rw [if_neg (fun e => q (key.1 e))]
      have : ¬ p = 0#usize := fun e => q (hp0.1 e)
      simp [core.convert.num.FromI32Bool.from, this]
  · have : ¬ (S \ C).min = some j := fun e => hm (Finset.mem_of_min e)
    simp [hb, hm, this]
theorem scale_modq (c : Fin 256 → ℤ) {n : ℕ} (w : Vec n ℤ) (i : Fin (n * 256)) :
    Common.scale c (modq w) i = ((Common.scale c w i : ℤ) : Fq) := by
  simp only [Common.scale, ringMul, modq]; push_cast
  refine Finset.sum_congr rfl fun e _ => ?_
  split_ifs <;> simp

theorem residue_loop_spec (c : Poly) (hc : Chal 49 c) (t high : Slice Poly) (tl : t.val.length = 6) (ht : In 0 8380417 t.val)
    (hh : high.val.length = 6 ∧ ∀ j < 6 * 256, 0 ≤ coef high.val j ∧ coef high.val j < 1024) (v : alloc.vec.Vec Poly)
    (hv : v.val.length = 6 ∧ In 0 8380417 v.val) : audit.residue_loop ⟨0#usize, t.len⟩ c t high v ⦃ r => r.val.length = 6 ∧
      ∀ m < 6, ∀ k (hk : k < 256), co1 r.val[m]! k = (((co1 v.val[m]! k - times (pz c) (pz t.val[m]!) ⟨k, hk⟩ -
        (co1 high.val[m]! k * 8192 + 4096) : ℤ)) : Fq).valMinAbs ⦄ := by
  unfold audit.residue_loop
  refine range_loop _ 6 (fun i (x : alloc.vec.Vec Poly) => x.val.length = 6 ∧ ∀ m < 6, ∀ k (hk : k < 256), co1 x.val[m]! k =
      if m < i then (((co1 v.val[m]! k - times (pz c) (pz t.val[m]!) ⟨k, hk⟩ - (co1 high.val[m]! k * 8192 + 4096) : ℤ)) : Fq).valMinAbs
      else co1 v.val[m]! k) _ _ _ (by simp [tl]) (by simp) ⟨hv.1, fun m _ k hk => by simp⟩ ?_ ?_
  · rintro l it it' x hl e ⟨h1, h2⟩
    unfold audit.residue_loop.body
    simp only [e, bind_tc_ok]
    refine spec_bind (slice_get t l (by omega)) fun a ha => ?_
    have ta : In1 0 8380417 a := by rw [ha]; exact ht _ (get_mem (by omega))
    refine spec_bind (mul_sparse_spec c a hc (B := 8380417) (fun k hk => by have := ta k hk; omega) (by norm_num) (by norm_num))
      fun a1 h3 => ?_
    refine spec_bind (slice_get high l (by omega)) fun a2 h4 => ?_
    refine spec_bind (Steer.vec_put x l (by omega)) fun ⟨a3, back⟩ ⟨h5, h6⟩ => ?_
    have x3 : ∀ k < 256, co1 a3 k = co1 v.val[l.val]! k := fun k hk => by
      have := h2 l.val hl k hk
      rw [if_neg (by omega)] at this
      rw [h5, ← this, getElem!_pos x.val l.val (by omega)]
    have hct : ∀ k < 256, |co1 a1 k| ≤ 49 * 8380417 := fun k hk => by
      rw [show co1 a1 k = pz a1 ⟨k, hk⟩ from rfl, h3]
      have := times_le (B := 8380417) (c := pz c) (p := pz a) hc.sum_le (fun j => by have := ta j j.isLt; simp only [abs_le, pz]; push_cast; omega) ⟨k, hk⟩
      push_cast at this; exact this
    have hhi : ∀ k < 256, 0 ≤ co1 a2 k ∧ co1 a2 k < 1024 := fun k hk => by
      have := hh.2 (256 * l.val + k) (by omega)
      rwa [coef_at _ _ hk, ← h4] at this
    have hout : In1 0 8380417 a3 := fun k hk => by rw [x3 k hk]; exact hv.2 _ (get_mem (by omega)) k hk
    refine spec_bind (residue_poly_spec a1 a2 a3 hct hhi hout) fun a4 h7 => (spec_ok _).2 ⟨_, rfl, by rw [h6]; simp [h1], fun m hm k hk => ?_⟩
    rw [h6, Rime.Tie.get_set _ _ _ _ (by omega)]
    split_ifs with q1 q2 q2
    · subst q1
      rw [h7 k hk, x3 k hk, show co1 a1 k = pz a1 ⟨k, hk⟩ from rfl, h3, ha, h4]
    · omega
    · rw [h2 m hm k hk, if_pos (by omega)]
    · rw [h2 m hm k hk, if_neg (by omega)]
  · intro it x e h
    unfold audit.residue_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h.1, fun m hm k hk => by rw [h.2 m hm k hk, if_pos hm]⟩

variable {φ : Fns} {ℓ : Line} {κ : Caps (rowOf ℓ).n} {O : Oracles φ κ} {y : group.Group} {g : Group (G φ κ)}
theorem residue_spec (h : Keyed O y g) (z : Slice Poly) (hz : z.val.length = 5) (c : Poly) (hc : Chal 49 c) (t high : Slice Poly)
    {x : Vec 6 Fq} (ht : IsVq 6 t.val x) {hi : High} (hh : high.val.length = 6 ∧ ∀ j : Fin (6 * 256), coef high.val j = (hi j).val) :
    audit.residue y z c t high ⦃ r => r.val.length = 6 ∧ In (-(2 ^ 22)) (2 ^ 22 + 1) r.val ∧
      vz 6 r.val = centred (g.A.app (modq (vz 5 z.val)) - Common.scale (pz c) x - decodeHigh hi) ⦄ := by
  unfold audit.residue
  have tl : t.val.length = 6 := ht.1
  refine spec_bind (zeros_eq _) fun v hv => spec_bind (wiped_spec _ v) fun out ho => ?_
  simp only [Std.lift, bind_tc_ok, alloc.vec.Vec.deref_mut]
  refine spec_bind (mat_vec_spec y.a h.matrix z _ hz (by rw [ho]; show v.val.length = 6; rw [hv, List.length_replicate]; simp [tl])) fun mv hmv => ?_
  have hsl : ({ slice := mv } : alloc.vec.Vec Poly).val = mv.val := rfl
  have hhigh : high.val.length = 6 ∧ ∀ j < 6 * 256, 0 ≤ coef high.val j ∧ coef high.val j < 1024 :=
    ⟨hh.1, fun j hj => by rw [hh.2 ⟨j, hj⟩]; exact ⟨by omega, by have := (hi ⟨j, hj⟩).isLt; omega⟩⟩
  have hred : In 0 8380417 mv.val := by have := hmv.2.1; simp only [Red, q_int] at this; exact this
  have hred' : In 0 8380417 t.val := by have := ht.2.1; simp only [Red, q_int] at this; exact this
  refine spec_bind (residue_loop_spec c hc t high tl hred' hhigh { slice := mv } ⟨hmv.1, hred⟩) fun r ⟨h1, h2⟩ => (spec_ok _).2 ⟨h1, ?_, ?_⟩
  all_goals simp only [hsl] at h2
  · refine Sess.in_of fun i hi => ?_
    have := h2 (i / 256) (by omega) (i % 256) (by omega)
    have b := ZMod.natAbs_valMinAbs_le (n := q) ((co1 mv.val[i / 256]! (i % 256) - times (pz c) (pz t.val[i / 256]!) ⟨i % 256, by omega⟩ -
      (co1 high.val[i / 256]! (i % 256) * 8192 + 4096) : ℤ) : Fq)
    have hq2 : (q : ℕ) / 2 = 4190208 := by norm_num [q]
    rw [hq2] at b
    unfold coef; rw [this]; omega
  · funext i
    have e := h2 (i.val / 256) (by omega) (i.val % 256) (by omega)
    show co1 r.val[i.val / 256]! (i.val % 256) = ((g.A.app (modq (vz 5 z.val)) - Common.scale (pz c) x - decodeHigh hi) i).valMinAbs
    rw [e]
    refine congrArg ZMod.valMinAbs ?_
    have m1 : ((co1 mv.val[i.val / 256]! (i.val % 256) : ℤ) : Fq) = g.A.app (modq (vz 5 z.val)) i := by
      show _ = g.A.app (vq 5 z.val) i
      rw [← hmv.2.2]; rfl
    have m2 : ((times (pz c) (pz t.val[i.val / 256]!) ⟨i.val % 256, by omega⟩ : ℤ) : Fq) = Common.scale (pz c) x i := by
      rw [← ht.2.2, show vq 6 t.val = modq (vz 6 t.val) from rfl, scale_modq, scale_vz]; rfl
    have m3 : co1 high.val[i.val / 256]! (i.val % 256) = (hi i).val := hh.2 i
    push_cast
    rw [m1, m2, m3]
    simp only [Pi.sub_apply, decodeHigh]
    push_cast; ring
theorem share_image_spec (h : Keyed O y g) {b s : U16} {i : Fin ℓ.n} {S : SignerSet (G φ κ)} (hb : IsParty b i) (hs' : IsSet s S.1)
    (_hi : i ∈ S.1) : audit.share_image y b s ⦃ r => IsVq 6 r.val (rowImage g i S) ⦄ := by
  obtain ⟨t2, tn, n5, -⟩ := line_sizes ℓ h.row.mem
  have l := h.images.length_eq
  have hk := h.row.level.k
  unfold audit.share_image audit.share_image_loop rowImage
  rw [sum_pieceSets]
  generalize hf : (fun C : PieceSet (G φ κ) => (G φ κ).weight i S.1 C.1 • g.img C) = f
  refine spec_bind (pieces_model (G := G φ κ) h.row.t h.row.n (by show 1 ≤ ℓ.t; omega) (by show ℓ.n ≤ 16; omega)) fun all hall => ?_
  have la := hall.length
  refine spec_bind (zeros_eq _) fun z hz => index_loop _
    (fun m (x : alloc.vec.Vec Poly) => IsVq 6 x.val (((pieceSets (G φ κ)).take m).map f).sum) _ _ _ _ (by simp)
    (isVq_of (g := fun _ => 0) (by simp [hz, hk]) (fun i _ => by rw [hz, coef_zeros]; rfl) fun i => by simp) ?_ ?_
  · intro m it it' x hm e hx
    have hm : m.val < (pieceSets (G φ κ)).length := by simpa [la] using hm
    have hy := forall₂_get h.images hm
    unfold audit.share_image_loop.body
    simp only [e, bind_tc_ok, Std.lift, alloc.vec.Vec.deref_mut]
    refine spec_bind (vec_index all m (by omega)) fun c ec => ?_
    refine spec_bind (weight_open (row := y.row) h.row hb hs' (ec ▸ hall.get hm) (by omega)) fun w hw => ?_
    refine spec_bind (vec_index y.images m (by omega)) fun v ev => ?_
    rw [← ev] at hy
    have w01 : w.val = 0 ∨ w.val = 1 := by rw [hw]; split_ifs <;> simp
    refine spec_bind (add_mod_spec w _ x.slice (n := 6) hx (by simpa using hy.1) fun j hj => ?_) fun r hr => (spec_ok _).2 ⟨_, rfl, ?_⟩
    · have b1 := in_iff.1 hx.2.1 j (by rw [hx.1]; omega)
      have b2 := in_iff.1 hy.2.1 j (by rw [hy.1]; omega)
      rw [q_int] at b1 b2
      rw [deref_val, show x.slice.val = x.val from rfl, abs_lt, abs_lt]
      rcases w01 with e | e <;> rw [e] <;> omega
    · rw [List.take_succ_eq_append_getElem hm, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
      have e : f (pieceSets (G φ κ))[m.val] = (w.val : Fq) • vq 6 v.val := by
        rw [← hf, hy.2.2, hw]
        show (if (S.1 \ ((pieceSets (G φ κ))[m.val]).1).min = some i then 1 else 0 : ℕ) • _ = _
        split_ifs <;> simp
      rw [e]
      simpa using hr
  · intro it it' x e hx
    unfold audit.share_image_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa [la] using hx⟩
end Rime.Tie.OpenTie
