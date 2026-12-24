import NistP.Field.Reduce384
import NistP.Field.Canon

/-!
# Reduction modulo the P-384 prime on six 64-bit words
-/
set_option exponentiation.threshold 1200

namespace NistP.Limbs

local notation "p384" => params384.p

theorem shrd32_toNat (lo hi : Word) :
    (shrd32 lo hi).toNat = lo.toNat / 2 ^ 32 + hi.toNat % 2 ^ 32 * 2 ^ 32 := by
  have h : lo.toNat / 2 ^ 32 < 2 ^ 32 := by have := lo.isLt; omega
  rw [shrd32, BitVec.toNat_or, BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft,
    Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq,
    show hi.toNat * 2 ^ 32 % 2 ^ 64 = (hi.toNat % 2 ^ 32) <<< 32 by rw [Nat.shiftLeft_eq]; omega,
    Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt h, Nat.shiftLeft_eq, add_comm]

private theorem no_carry {r c a d : ℕ} (h : r + 2 ^ 64 * c = a + d) (ha : a < 2 ^ 64 - 1)
    (hd : d ≤ 1) : c = 0 := by omega

private theorem no_borrow {U E t c : ℕ} (h : U + E = t + 2 ^ 64 * E + 2 ^ 320 * c)
    (hU : U < 2 ^ 320) : c = 0 := by omega

private theorem top_lt {u c e x y : ℕ} (h : u + c = e + 2 ^ 64 * 0)
    (he : e = x / 2 ^ 32 + y % 2 ^ 32 * 2 ^ 32) (hx : x < 2 ^ 64) (hy : y < 2 ^ 32 - 1) :
    u < 2 ^ 64 - 1 := by omega

/-- STATUS: P-384: four carry chains compute l + delta x + 2^192 (extra - x3) exactly, in six words
and a carry, for six words l, four words x with x3 below 2^32 - 1, and a word extra (for extra = x3
that is l + delta x). -/
theorem timesDelta_spec (l0 l1 l2 l3 l4 l5 x0 x1 x2 x3 extra : Word) (hx : x3.toNat < 2 ^ 32 - 1) :
    wval (timesDelta l0 l1 l2 l3 l4 l5 x0 x1 x2 x3 extra).1
        + 2 ^ 384 * (timesDelta l0 l1 l2 l3 l4 l5 x0 x1 x2 x3 extra).2.toNat + 2 ^ 192 * x3.toNat
      = wval [l0, l1, l2, l3, l4, l5] + delta384 * wval [x0, x1, x2, x3] + 2 ^ 192 * extra.toNat := by
  have he0 : (x0 <<< 32).toNat = x0.toNat % 2 ^ 32 * 2 ^ 32 := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  have he1 := shrd32_toNat x0 x1
  have he2 := shrd32_toNat x1 x2
  have he3 := shrd32_toNat x2 x3
  simp only [timesDelta]
  generalize x0 <<< 32 = e0 at *
  generalize shrd32 x0 x1 = e1 at *
  generalize shrd32 x1 x2 = e2 at *
  generalize shrd32 x2 x3 = e3 at *
  have ht0 := adc_spec l0 x0 false
  generalize adc l0 x0 false = t0 at ht0 ⊢
  have ht1 := adc_spec l1 x1 t0.2
  generalize adc l1 x1 t0.2 = t1 at ht1 ⊢
  have ht2 := adc_spec l2 x2 t1.2
  generalize adc l2 x2 t1.2 = t2 at ht2 ⊢
  have ht3 := adc_spec l3 x1 t2.2
  generalize adc l3 x1 t2.2 = t3 at ht3 ⊢
  have ht4 := adc_spec l4 x2 t3.2
  generalize adc l4 x2 t3.2 = t4 at ht4 ⊢
  have hg := adc_spec x3 0 t4.2
  generalize adc x3 0 t4.2 = g at hg ⊢
  have hu0 := sbb_spec t0.1 e0 false
  generalize sbb t0.1 e0 false = u0 at hu0 ⊢
  have hu1 := sbb_spec e0 e1 u0.2
  generalize sbb e0 e1 u0.2 = u1 at hu1 ⊢
  have hu2 := sbb_spec e1 e2 u1.2
  generalize sbb e1 e2 u1.2 = u2 at hu2 ⊢
  have hu3 := sbb_spec e2 e3 u2.2
  generalize sbb e2 e3 u2.2 = u3 at hu3 ⊢
  have hu4 := sbb_spec e3 0 u3.2
  generalize sbb e3 0 u3.2 = u4 at hu4 ⊢
  have hv2 := adc_spec u2.1 x0 false
  generalize adc u2.1 x0 false = v2 at hv2 ⊢
  have hv3 := adc_spec u3.1 extra v2.2
  generalize adc u3.1 extra v2.2 = v3 at hv3 ⊢
  have hv4 := adc_spec u4.1 0 v3.2
  generalize adc u4.1 0 v3.2 = v4 at hv4 ⊢
  have hs1 := adc_spec t1.1 u1.1 false
  generalize adc t1.1 u1.1 false = s1 at hs1 ⊢
  have hs2 := adc_spec t2.1 v2.1 s1.2
  generalize adc t2.1 v2.1 s1.2 = s2 at hs2 ⊢
  have hs3 := adc_spec t3.1 v3.1 s2.2
  generalize adc t3.1 v3.1 s2.2 = s3 at hs3 ⊢
  have hs4 := adc_spec t4.1 v4.1 s3.2
  generalize adc t4.1 v4.1 s3.2 = s4 at hs4 ⊢
  have hs5 := adc_spec l5 g.1 s4.2
  generalize adc l5 g.1 s4.2 = s5 at hs5 ⊢
  have z : (0 : Word).toNat = 0 := rfl
  simp only [z, Bool.toNat_false, add_zero] at *
  have he : e0.toNat + 2 ^ 64 * (e1.toNat + 2 ^ 64 * (e2.toNat + 2 ^ 64 * e3.toNat))
      = 2 ^ 32 * (x0.toNat + 2 ^ 64 * (x1.toNat + 2 ^ 64 * (x2.toNat + 2 ^ 64 * x3.toNat))) := by
    have d0 := Nat.mod_add_div x0.toNat (2 ^ 32)
    have d1 := Nat.mod_add_div x1.toNat (2 ^ 32)
    have d2 := Nat.mod_add_div x2.toNat (2 ^ 32)
    rw [Nat.mod_eq_of_lt (hx.trans (by norm_num))] at he3
    rw [he0, he1, he2, he3]
    linear_combination 2 ^ 32 * d0 + 2 ^ 96 * d1 + 2 ^ 160 * d2
  have cg : g.2.toNat = 0 := no_carry hg (hx.trans (by norm_num)) t4.2.toNat_le
  have cu : u4.2.toNat = 0 := by
    have h1 : wval [u0.1, u1.1, u2.1, u3.1, u4.1] + wval [e0, e1, e2, e3]
        = t0.1.toNat + 2 ^ 64 * wval [e0, e1, e2, e3] + 2 ^ 320 * u4.2.toNat := by
      simp only [wval]
      linear_combination hu0 + 2 ^ 64 * hu1 + 2 ^ 128 * hu2 + 2 ^ 192 * hu3 + 2 ^ 256 * hu4
    exact no_borrow h1 (wval_lt [u0.1, u1.1, u2.1, u3.1, u4.1])
  rw [cu] at hu4
  have cv : v4.2.toNat = 0 := no_carry hv4 (top_lt hu4 he3 x2.isLt hx) v3.2.toNat_le
  rw [cg] at hg; rw [cv] at hv4
  have hd : delta384 = 1 + 2 ^ 128 + (2 ^ 64 - 1) * 2 ^ 32 := by decide +kernel
  simp only [wval, hd]
  linear_combination ht0 + 2 ^ 64 * ht1 + 2 ^ 128 * ht2 + 2 ^ 192 * ht3 + 2 ^ 256 * ht4
    + 2 ^ 320 * hg + hu0 + 2 ^ 64 * hu1 + 2 ^ 128 * hu2 + 2 ^ 192 * hu3 + 2 ^ 256 * hu4
    + 2 ^ 128 * hv2 + 2 ^ 192 * hv3 + 2 ^ 256 * hv4 + 2 ^ 64 * hs1 + 2 ^ 128 * hs2 + 2 ^ 192 * hs3
    + 2 ^ 256 * hs4 + 2 ^ 320 * hs5 + 18446744073709551615 * he

theorem length_timesDelta (l0 l1 l2 l3 l4 l5 x0 x1 x2 x3 extra : Word) :
    (timesDelta l0 l1 l2 l3 l4 l5 x0 x1 x2 x3 extra).1.length = 6 := rfl

theorem fold_add_mul {k c lo hi : ℕ} (h : lo < 2 ^ k) : fold k c (lo + 2 ^ k * hi) = lo + c * hi := by
  rw [fold, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h, Nat.add_mul_div_left _ _ (by positivity),
    Nat.div_eq_of_lt h, zero_add]

/-- STATUS: P-384: the two folds on words compute the two folds on values, for twelve words, a
thirteenth h below 2^32 - 1, and b = h + k, where k 2^384 is added between the folds. -/
theorem fold384W_spec {w : List Word} (hw : w.length = 12) {h b : Word} {k : ℕ}
    (hh : h.toNat < 2 ^ 32 - 1) (hb : b.toNat = h.toNat + k) :
    (fold384W w h b).1.length = 6 ∧ wval (fold384W w h b).1 + 2 ^ 384 * (fold384W w h b).2.toNat
      = fold384 (wval w + 2 ^ 768 * h.toNat) k := by
  refine ⟨rfl, ?_⟩
  match w, hw with
  | [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11], _ =>
    simp only [fold384W, List.getD_cons_succ, List.getD_cons_zero]
    have h1 := timesDelta_spec w3 w4 w5 w6 w7 w8 w9 w10 w11 h b hh
    have hl := length_timesDelta w3 w4 w5 w6 w7 w8 w9 w10 w11 h b
    generalize timesDelta w3 w4 w5 w6 w7 w8 w9 w10 w11 h b = t at *
    obtain ⟨t, c⟩ := t
    match t, hl with
    | [t0, t1, t2, t3, t4, t5], _ =>
      simp only [List.getD_cons_succ, List.getD_cons_zero] at *
      have hc : (BitVec.ofNat 64 c.toNat).toNat = c.toNat := by cases c <;> rfl
      have h2 := timesDelta_spec w0 w1 w2 t0 t1 t2 t3 t4 t5 (BitVec.ofNat 64 c.toNat)
        (BitVec.ofNat 64 c.toNat) (by rw [hc]; have := c.toNat_le; omega)
      rw [Nat.add_right_cancel h2]
      have e1 : wval [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11] + 2 ^ 768 * h.toNat
          = wval [w0, w1, w2, w3, w4, w5, w6, w7, w8] + 2 ^ 576 * wval [w9, w10, w11, h] := by
        simp only [wval]; ring
      have e2 : wval [w0, w1, w2, w3, w4, w5, w6, w7, w8]
            + 2 ^ 192 * delta384 * wval [w9, w10, w11, h] + 2 ^ 384 * k
          = wval [w0, w1, w2, t0, t1, t2]
            + 2 ^ 384 * wval [t3, t4, t5, BitVec.ofNat 64 c.toNat] := by
        rw [hb] at h1
        simp only [wval, hc] at h1 ⊢
        linear_combination 2 ^ 192 * h1.symm
      rw [fold384, fold384hi, e1, fold_add_mul (k := 576) (wval_lt [w0, w1, w2, w3, w4, w5, w6, w7, w8]),
        e2, fold384lo, fold_add_mul (k := 384) (wval_lt [w0, w1, w2, t0, t1, t2])]

theorem wval_pWhere384 (c : Bool) : wval (pWhere384 (maskOf c)) = c.toNat * p384 := by
  cases c <;> decide +kernel

/-- The masked words of `p` are those of the general modular subtraction and halving. -/
theorem pWhere384_eq (c : Bool) : pWhere384 (maskOf c) = andW (maskOf c) (toWords 6 p384) := by
  cases c <;> decide +kernel

/-- STATUS: P-384: a - b with p added back under the borrow, for b ≤ p and a any six words, is
congruent to the difference, and at most p if a is. The half of any six words is six words, and
at most p if a is. -/
theorem sub_half384_range {a b : List Word} (ha : a.length = 6) (hb : b.length = 6) (hp : wval b ≤ p384) :
    wval (subMod a b (toWords 6 p384)) + wval b ≡ wval a [MOD p384] ∧
    (wval a ≤ p384 → wval (subMod a b (toWords 6 p384)) ≤ p384) ∧
    2 * wval (halfW a (toWords 6 p384)) ≡ wval a [MOD p384] ∧
    wval (halfW a (toWords 6 p384)) < 2 ^ 384 ∧
    (wval a ≤ p384 → wval (halfW a (toWords 6 p384)) ≤ p384) := by
  have e : wval (toWords 6 p384) = p384 := by decide +kernel
  have h1 := subMod_val (m := toWords 6 p384) (ha.trans hb.symm) ha (by omega)
  have h2 := wval_lt a
  have := p384_add_delta
  rw [ha] at h2
  rw [e] at h1
  rw [halfW_spec (m := toWords 6 p384) ha, e]
  refine ⟨?_, fun h => by split at h1 <;> omega, (halfMod_spec (by decide +kernel) _).1, ?_, ?_⟩
  · rw [h1]; split <;> simp [Nat.ModEq]
  all_goals
    unfold halfMod
    rcases Nat.mod_two_eq_zero_or_one (wval a) with h | h <;> rw [h] <;> omega

theorem not_maskOf (c : Bool) : ~~~ maskOf c = maskOf (!c) := by cases c <;> decide

/-- STATUS: P-384, on words: for twelve words w, h < 2^32 - 1, b ≥ h and V = w + 2^768 h + 2^384 (b - h) at
least delta, the folds and the masked addition of p give the canonical residue of V - 2^384. -/
theorem reduce384W_spec {w : List Word} (hw : w.length = 12) {h b : Word} {k : ℕ}
    (hh : h.toNat < 2 ^ 32 - 1) (hb : b.toNat = h.toNat + k)
    (hd : delta384 ≤ wval w + 2 ^ 768 * h.toNat + 2 ^ 384 * k) :
    wval (reduce384W w h b) = (wval w + 2 ^ 768 * h.toNat + 2 ^ 384 * k - delta384) % p384 := by
  obtain ⟨hl, h1⟩ := fold384W_spec hw hh hb
  have hx : wval w + 2 ^ 768 * h.toNat < 2 ^ 800 := by
    have := wval_lt w; rw [hw] at this; omega
  rw [← finish_fold384 hx (by have := b.isLt; omega) hd, ← h1]
  simp only [reduce384W, not_maskOf]
  generalize fold384W w h b = r at *
  have h2 := addW_spec (a := r.1) (b := pWhere384 (maskOf (!r.2))) false hl
  have h3 := wval_lt (addW r.1 (pWhere384 (maskOf (!r.2))) false).1
  have h4 := wval_lt r.1
  rw [length_addW _ hl, hl] at h3
  rw [wval_pWhere384, hl] at h2
  rw [hl] at h4
  unfold finish384
  rw [← params384_p_delta]
  have := (addW r.1 (pWhere384 (maskOf (!r.2))) false).2.toNat_le
  generalize addW r.1 (pWhere384 (maskOf (!r.2))) false = s at *
  cases hr : r.2 <;> simp only [hr, Bool.not_true, Bool.not_false, Bool.toNat_true,
    Bool.toNat_false] at h2 ⊢ <;> split <;> omega

/-- STATUS: P-384, on words: two folds and one masked addition of p take any twelve words to their
canonical residue. -/
theorem reduce384W_plain {w : List Word} (hw : w.length = 12) :
    wval (reduce384W w 0 1) = wval w % p384 := by
  have := p384_add_delta
  rw [reduce384W_spec hw (h := 0) (b := 1) (k := 1) (by decide) (by decide)
    (by show _ ≤ wval w + 2 ^ 768 * 0 + 2 ^ 384 * 1; omega)]
  rw [show wval w + 2 ^ 768 * (0 : Word).toNat + 2 ^ 384 * 1 - delta384 = wval w + p384 by
    show wval w + 2 ^ 768 * 0 + 2 ^ 384 * 1 - _ = _; omega, Nat.add_mod_right]

/-- STATUS: P-384, on words: for twelve words w, h < 2^32 - 1, b ≥ h and V = w + 2^768 h + 2^384 (b - h) at
least delta, the folds subtracted from the masked p give p minus the residue of V - 2^384, a number in [1, p]. -/
theorem reduceNeg384W_spec {w : List Word} (hw : w.length = 12) {h b : Word} {k : ℕ}
    (hh : h.toNat < 2 ^ 32 - 1) (hb : b.toNat = h.toNat + k)
    (hd : delta384 ≤ wval w + 2 ^ 768 * h.toNat + 2 ^ 384 * k) :
    wval (reduceNeg384W w h b)
      = p384 - (wval w + 2 ^ 768 * h.toNat + 2 ^ 384 * k - delta384) % p384 := by
  obtain ⟨hl, h1⟩ := fold384W_spec hw hh hb
  have hx : wval w + 2 ^ 768 * h.toNat < 2 ^ 800 := by
    have := wval_lt w; rw [hw] at this; omega
  have hk : k < 2 ^ 64 := by have := b.isLt; omega
  obtain ⟨-, h6, h5⟩ := fold384_spec hx hk
  have h5 := h5 hd
  rw [← finish_fold384 hx hk hd]
  rw [← h1] at h5 h6 ⊢
  simp only [reduceNeg384W]
  generalize fold384W w h b = r at *
  have h2 := subW_spec (a := pWhere384 (maskOf r.2)) (b := r.1) false hl.symm
  have h3 := wval_lt (subW (pWhere384 (maskOf r.2)) r.1 false).1
  have h4 := wval_lt r.1
  have hp : (pWhere384 (maskOf r.2)).length = 6 := rfl
  rw [length_subW _ (hp.trans hl.symm), hp] at h3
  rw [wval_pWhere384, hp] at h2
  rw [hl] at h4
  unfold finish384
  rw [← params384_p_delta]
  have := (subW (pWhere384 (maskOf r.2)) r.1 false).2.toNat_le
  have := p384_add_delta
  have := delta384_lt
  have : 0 < delta384 := by decide
  generalize subW (pWhere384 (maskOf r.2)) r.1 false = s at *
  cases hr : r.2 <;> simp only [hr, Bool.toNat_true, Bool.toNat_false] at h2 h5 h6 ⊢ <;>
    split <;> omega

/-- STATUS: P-384: any six words plus a number up to p is again six words, congruent to the sum,
after one masked subtraction. -/
theorem addLazy384_spec {a b : List Word} (ha : a.length = 6) (hb : b.length = 6)
    (hp : wval b ≤ p384) :
    wval (addLazy384 a b) + (if wval a + wval b < 2 ^ 384 then 0 else p384) = wval a + wval b := by
  have h1 := addW_spec false (ha.trans hb.symm)
  have hl := (length_addW false (ha.trans hb.symm)).trans ha
  simp only [addLazy384]
  have h0 := wval_lt a
  generalize addW a b false = r at *
  have h2 := subW_spec (a := r.1) (b := pWhere384 (maskOf r.2)) false hl
  have h3 := wval_lt (subW r.1 (pWhere384 (maskOf r.2)) false).1
  have h4 := wval_lt r.1
  rw [length_subW _ hl, hl] at h3
  rw [wval_pWhere384, hl] at h2
  rw [hl] at h4
  rw [ha] at h0 h1
  have := (subW r.1 (pWhere384 (maskOf r.2)) false).2.toNat_le
  have := p384_add_delta
  generalize subW r.1 (pWhere384 (maskOf r.2)) false = s at *
  cases hr : r.2 <;> simp only [hr, Bool.toNat_true, Bool.toNat_false] at h1 h2 <;>
    split <;> omega

theorem wval_xor_mask (c : Bool) (a : List Word) :
    wval (a.map (· ^^^ maskOf c)) = if c then 2 ^ (64 * a.length) - 1 - wval a else wval a := by
  cases c
  · simp
  · simp only [maskOf_true, BitVec.xor_allOnes, ite_true]
    induction a with
    | nil => rfl
    | cons x xs ih =>
      have := wval_lt xs; have := x.isLt
      simp only [List.map_cons, wval, ih, BitVec.toNat_not, List.length_cons, Nat.mul_succ, pow_add]
      generalize 2 ^ (64 * xs.length) = M at *
      omega

/-- STATUS: P-384: conditional negation of a ≤ p by complement and one subtraction gives p - a
under the all-ones mask and a under zero. -/
theorem cneg384_spec {a : List Word} (ha : a.length = 6) (hp : wval a ≤ p384) (c : Bool) :
    wval (cneg384 a (maskOf c)) = if c then p384 - wval a else wval a := by
  have hl : (a.map (· ^^^ maskOf c)).length = 6 := by simpa using ha
  have h2 := subW_spec (a := a.map (· ^^^ maskOf c))
    (b := [maskOf c <<< 32, maskOf c >>> 32, maskOf c &&& 1, 0, 0, 0]) false hl
  have h3 := wval_lt (cneg384 a (maskOf c))
  have h4 : wval [maskOf c <<< 32, maskOf c >>> 32, maskOf c &&& 1, 0, 0, 0]
      = c.toNat * (delta384 - 1) := by cases c <;> decide +kernel
  unfold cneg384 at *
  rw [length_subW _ hl, hl] at h3
  rw [h4, hl, wval_xor_mask, ha] at h2
  have := p384_add_delta
  have : 0 < delta384 := by decide
  generalize subW _ _ false = s at *
  have := s.2.toNat_le
  cases c <;> simp only [Bool.toNat_true, Bool.toNat_false, ite_true, Bool.false_eq_true,
    ite_false] at h2 ⊢ <;> omega

example : wval (reduce384W (toWords 12 (2 ^ 768 - 1)) 5 6) = (2 ^ 768 - 1 + 2 ^ 768 * 5) % p384 := by
  decide +kernel

end NistP.Limbs
