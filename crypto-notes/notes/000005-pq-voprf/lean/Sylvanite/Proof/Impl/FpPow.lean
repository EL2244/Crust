import Mathlib.Tactic
import Sylvanite.Proof.Impl.FpBytes
open Aeneas Aeneas.Std sylvanite_core

namespace Sylvanite.Impl
variable {L : Usize} {p : ℕ} {c : fp.FpCtx L} {a b : fp.Fp L} {x y : ZMod p}

theorem fp_mul_lazy_spec (hc : FpCtx.WF c p) (ha : Fp.Rep2 p a x) (hb : Fp.Rep2 p b y) :
    c.mul_lazy a b ⦃ r => Fp.Rep2 p r (x * y) ⦄ := by
  unfold fp.FpCtx.mul_lazy
  have : lv a.v * lv b.v ≤ 2 ^ (29 * L.val) * p :=
    (Nat.mul_le_mul ha.lt.le hb.lt.le).trans (by nlinarith [Nat.mul_le_mul_right p hc.mont.ok.lt4])
  step with mont_lazy_spec hc.mont a.v b.v ha.norm hb.norm this as ⟨r, r1, r2, r3⟩
  refine ⟨r1, r2, hc.mont.ok.cancel (29 * L.val) ?_⟩
  rw [r3, ha.eq, hb.eq]; ring

theorem fp_sqr_lazy_spec (hc : FpCtx.WF c p) (ha : Fp.Rep2 p a x) :
    c.sqr_lazy a ⦃ r => Fp.Rep2 p r (x ^ 2) ⦄ := by
  unfold fp.FpCtx.sqr_lazy
  rw [sq]; exact fp_mul_lazy_spec hc ha ha

theorem fp_table_spec (hc : FpCtx.WF c p) (ha : Fp.Rep p a x) :
    c.table a ⦃ t => Fp.RepL p t.val fun i => x ^ i ⦄ := by
  unfold fp.FpCtx.table fp.FpCtx.table_loop
  apply loop.spec_decr_nat (fun (s : Array (fp.Fp L) 16#usize × Usize) => 16 - s.2.val)
    (fun s => 1 ≤ s.2.val ∧ ∀ i < s.2.val, (h : i < s.1.val.length) → Fp.Rep p s.1.val[i] (x ^ i))
  · rintro ⟨t, i⟩ ⟨h1, h2⟩
    dsimp only at h1 h2 ⊢
    have hl : t.val.length = 16 := by simp
    unfold fp.FpCtx.table_loop.body
    split
    · have hi : i.val < 16 := by scalar_tac
      step as ⟨j, hj⟩
      step as ⟨f, hf⟩
      have := h2 j.val (by omega) (by omega)
      rw [← hf] at this
      step with fp_mul_spec hc this ha as ⟨g, hg⟩
      step as ⟨t1, ht1⟩
      step as ⟨i1, hi1⟩
      subst ht1
      refine ⟨by omega, fun u hu hu' => ?_, by omega⟩
      simp only [Array.set_val_eq, List.getElem_set]
      split_ifs with e
      · rw [← e, show i.val = j.val + 1 by omega, pow_succ]; exact hg
      · exact h2 u (by omega) _
    · have hi : 16 ≤ i.val := by scalar_tac
      simp only [WP.spec_ok]
      exact fun u hu => h2 u (by omega) hu
  · refine ⟨by simp, fun i hi h => ?_⟩
    obtain rfl : i = 0 := by simpa using hi
    simpa using hc.one

theorem pow_word_spec (hc : FpCtx.WF c p) (t : Array (fp.Fp L) 16#usize)
    (ht : Fp.RepL p t.val fun i => x ^ i) (ha : Fp.Rep2 p a y) (fresh : Bool) (hf : fresh = true → y = 1)
    (w : U64) :
    c.pow_word t a fresh w ⦃ r f => Fp.Rep2 p r (y ^ 2 ^ 64 * x ^ w.val) ∧
      (f = true → y ^ 2 ^ 64 * x ^ w.val = 1) ⦄ := by
  unfold fp.FpCtx.pow_word fp.FpCtx.pow_word_loop
  have hl : t.val.length = 16 := by simp
  apply loop.spec_decr_nat (fun (s : fp.Fp L × Bool × U32) => s.2.2.val)
    (fun s => ∃ k ≤ 16, s.2.2.val = 4 * k ∧ ∃ z, z = y ^ 16 ^ (16 - k) * x ^ (w.val / 16 ^ k) ∧
      Fp.Rep2 p s.1 z ∧ (s.2.1 = true → z = 1))
  · rintro ⟨r, f, s⟩ ⟨k, h1, h2, z, hz, h3, h4⟩
    dsimp only at h2 h3 h4 ⊢
    unfold fp.FpCtx.pow_word_loop.body
    split
    · have hs : 0 < s.val := by scalar_tac
      obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      step as ⟨s1, hs1⟩
      have sq4 : (if f = true then Result.ok r else do
          let f ← fp.FpCtx.sqr_lazy c r
          let f1 ← fp.FpCtx.sqr_lazy c f
          let f2 ← fp.FpCtx.sqr_lazy c f1
          fp.FpCtx.sqr_lazy c f2) ⦃ r1 => Fp.Rep2 p r1 (z ^ 16) ⦄ := by
        split
        · rename_i e
          simp only [WP.spec_ok]
          rw [h4 e] at h3 ⊢; simpa using h3
        · step with fp_sqr_lazy_spec hc h3 as ⟨q1, g1⟩
          step with fp_sqr_lazy_spec hc g1 as ⟨q2, g2⟩
          step with fp_sqr_lazy_spec hc g2 as ⟨q3, g3⟩
          have := fp_sqr_lazy_spec hc g3
          simpa only [← pow_mul] using this
      step with sq4 as ⟨r1, hr1⟩
      step as ⟨i, hi⟩
      step as ⟨i1, hi1⟩
      step as ⟨n, hn⟩
      have e1 : s1.val = 4 * k := by omega
      have ei : i.val = w.val / 16 ^ k := by
        rw [hi, Nat.shiftRight_eq_div_pow, e1, pow_mul]; rfl
      have ei1 : i1.val = i.val % 2 ^ 4 := by
        rw [hi1]; exact Nat.and_two_pow_sub_one_eq_mod i.val 4
      have en : n.val = i1.val := by
        rw [hn, UScalar.cast_val_eq]; apply Nat.mod_eq_of_lt
        have : 2 ^ 4 ≤ 2 ^ UScalarTy.Usize.numBits :=
          Nat.pow_le_pow_right (by omega) (by simp; cases System.Platform.numBits_eq <;> omega)
        omega
      have key : z ^ 16 * x ^ n.val = y ^ 16 ^ (16 - k) * x ^ (w.val / 16 ^ k) := by
        have : w.val / 16 ^ k = w.val / 16 ^ (k + 1) * 16 + n.val := by
          rw [pow_succ, ← Nat.div_div_eq_div_mul]; omega
        rw [hz, this, show 16 - k = 16 - (k + 1) + 1 by omega]
        generalize w.val / 16 ^ (k + 1) = u
        generalize 16 - (k + 1) = v
        rw [pow_succ 16 v, pow_add x, pow_mul, pow_mul, mul_pow, mul_assoc]
      split
      · step as ⟨g, hg⟩
        have := ht n.val (by omega)
        rw [← hg] at this
        step with fp_mul_lazy_spec hc hr1 this.rep2 as ⟨r2, hr2⟩
        exact ⟨⟨k, by omega, e1, key ▸ hr2, by simp⟩, by omega⟩
      · have : n.val = 0 := by scalar_tac
        rw [this, pow_zero, mul_one] at key
        simp only [WP.spec_ok]
        exact ⟨⟨k, by omega, e1, key ▸ hr1, fun e => by rw [← key, h4 e, one_pow]⟩, by omega⟩
    · have hs : s.val = 0 := by scalar_tac
      obtain rfl : k = 0 := by omega
      simp only [WP.spec_ok]
      have : z = y ^ 2 ^ 64 * x ^ w.val := by rw [hz]; norm_num
      exact ⟨this ▸ h3, this ▸ h4⟩
  · have : w.val / 16 ^ 16 = 0 := Nat.div_eq_of_lt (u64_lt w)
    exact ⟨16, le_rfl, rfl, y, by rw [this]; simp, ha, hf⟩

@[step] theorem pow_pub_spec (hc : FpCtx.WF c p) (ha : Fp.Rep p a x) (e : Slice U64) :
    c.pow_pub a e ⦃ r => Fp.Rep p r (x ^ wordsVal e.val) ⦄ := by
  unfold fp.FpCtx.pow_pub
  step with fp_table_spec hc ha as ⟨t, ht⟩
  suffices key : fp.FpCtx.pow_pub_loop c.p c.ninv c.one c.c64 c.r c.pm2 c.nwords c.nbytes e t c.one true e.len ⦃ r => Fp.Rep2 p r (x ^ wordsVal e.val) ⦄ by
    step with key as ⟨r, hr⟩
    step with csub_mod hc.mont.norm hc.mont.eq r.v hr.norm hr.lt as ⟨s, s1, s2, s3⟩
    exact ⟨s1, s2, s3.trans hr.eq⟩
  unfold fp.FpCtx.pow_pub_loop
  apply loop.spec_decr_nat (fun (s : fp.Fp L × Bool × Usize) => s.2.2.val)
    (fun s => s.2.2.val ≤ e.val.length ∧ Fp.Rep2 p s.1 (x ^ wordsVal (e.val.drop s.2.2.val)) ∧
      (s.2.1 = true → x ^ wordsVal (e.val.drop s.2.2.val) = 1))
  · rintro ⟨r, f, i⟩ ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3 ⊢
    unfold fp.FpCtx.pow_pub_loop.body
    split
    · step as ⟨j, hj⟩
      have hi : i.val = j.val + 1 := by scalar_tac
      step as ⟨u, hu⟩
      step with pow_word_spec hc t ht h2 f h3 u as ⟨r1, f1, a1, a2⟩
      have : (x ^ wordsVal (e.val.drop i.val)) ^ 2 ^ 64 * x ^ u.val = x ^ wordsVal (e.val.drop j.val) := by
        rw [wordsVal_drop e.val (i := j.val) (by omega), ← hu, ← hi, ← pow_mul, ← pow_add, add_comm, mul_comm]
      rw [this] at a1 a2
      exact ⟨by omega, a1, a2, by omega⟩
    · have : i.val = 0 := by scalar_tac
      simp only [WP.spec_ok]
      simpa [this] using h2
  · exact ⟨by simp, by simpa [wordsVal] using hc.one.rep2, by simp [wordsVal]⟩

@[step] theorem fp_inv_spec [Fact p.Prime] (hc : FpCtx.WF c p) (ha : Fp.Rep p a x) :
    c.inv a ⦃ r => Fp.Rep p r x⁻¹ ⦄ := by
  unfold fp.FpCtx.inv
  have := hc.nwords
  step as ⟨s, hs⟩
  apply WP.spec_mono (pow_pub_spec hc ha s)
  intro r hr
  have e : wordsVal s.val = p - 2 := by
    rw [← hc.pm2, hs]; simp [List.slice]
  have hp := hc.mont.ok.gt
  have : x ^ (p - 2) = x⁻¹ := by
    by_cases h0 : x = 0
    · rw [h0, zero_pow (by omega), inv_zero]
    · apply eq_inv_of_mul_eq_one_left
      rw [← pow_succ, show p - 2 + 1 = p - 1 by omega, ZMod.pow_card_sub_one_eq_one h0]
  rwa [e, this] at hr

@[step] theorem fold_spec (hc : FpCtx.WF c p) (z : Slice (fp.Fp L)) (f : ℕ → ZMod p) (hz : Fp.RepL p z.val f) :
    c.fold z ⦃ r => Fp.Rep p r (∏ i ∈ Finset.range z.val.length, f i ^ 2 ^ i) ⦄ := by
  unfold fp.FpCtx.fold fp.FpCtx.fold_loop
  apply loop.spec_decr_nat (fun (s : fp.Fp L × Usize) => s.2.val)
    (fun s => ∃ n, s.2.val + n = z.val.length ∧
      Fp.Rep p s.1 (∏ i ∈ Finset.range n, f (s.2.val + i) ^ 2 ^ i))
  · rintro ⟨r, i⟩ ⟨n, h1, h2⟩
    dsimp only at h1 h2 ⊢
    unfold fp.FpCtx.fold_loop.body
    split
    · step as ⟨j, hj⟩
      have hi : i.val = j.val + 1 := by scalar_tac
      step with fp_sqr_spec hc h2 as ⟨r2, g2⟩
      step as ⟨u, hu⟩
      have := hz j.val (by omega)
      rw [← hu] at this
      step with fp_mul_spec hc g2 this as ⟨m, gm⟩
      refine ⟨⟨n + 1, by omega, ?_⟩, by omega⟩
      rw [Finset.prod_range_succ']
      convert gm using 2
      · rw [← Finset.prod_pow]
        refine Finset.prod_congr rfl fun k _ => ?_
        rw [← pow_mul, ← pow_succ, hi]; congr 2; omega
      · simp
    · have : i.val = 0 := by scalar_tac
      simp only [WP.spec_ok]
      rw [← h1]; simpa [this] using h2
  · exact ⟨0, by simp, by simpa using hc.one⟩

end Sylvanite.Impl
