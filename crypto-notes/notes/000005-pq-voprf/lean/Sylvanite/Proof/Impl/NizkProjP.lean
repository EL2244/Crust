import Sylvanite.Proof.Impl.NizkProjByte
import Sylvanite.Proof.Impl.Ext
import Sylvanite.Gen.NizkProj
open Aeneas Aeneas.Std sylvanite_core Finset
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite.Impl
open Nizk
variable {q : ℕ} {z : zq.Zq}

abbrev Bk := Array U64 256#usize

/-- The weighted sum of the first `n` buckets. -/
def bsum (bk : Bk) (n : ℕ) (φ : ℕ → ℕ) : ℕ := ∑ v ∈ range n, φ v * bk.val[v]!.val

/-- The entries of `x` at places of parity `p`. -/
def parity (x : List U64) (p j : ℕ) : ℕ := if j % 2 = p then x[j]!.val else 0

/-- The buckets hold the first `m` values of `g`, each under its byte. -/
def Filled (r : List U64) (g : ℕ → ℕ) (bk : Bk) (m : ℕ) : Prop :=
  ∀ φ : ℕ → ℕ, bsum bk 256 φ = ∑ j ∈ range m, φ (byteAt r j) * g j

theorem Filled.skip {r x p bk m} (h : Filled r (parity x p) bk m) (hm : m % 2 ≠ p) : Filled r (parity x p) bk (m + 1) :=
  fun φ => by rw [sum_range_succ, h φ, parity, if_neg hm]; rfl

theorem parity_sum {x : List U64} {n p : ℕ} (hx : ∀ j < 2 * n, x[j]!.val < q) : ∑ j ∈ range (2 * n), parity x p j ≤ n * q := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h0 := ih fun j hj => hx j (by omega)
    have h1 := hx (2 * n) (by omega)
    have h2 := hx (2 * n + 1) (by omega)
    have h3 : parity x p (2 * n) + parity x p (2 * n + 1) ≤ q := by
      unfold parity
      generalize x[2 * n]!.val = a at h1 ⊢
      generalize x[2 * n + 1]!.val = b at h2 ⊢
      split_ifs <;> omega
    rw [Nat.mul_succ, sum_range_succ, sum_range_succ, add_one_mul, add_assoc]
    exact Nat.add_le_add h0 h3

theorem pj_cast (a : U64) (h : a.val < 256) : (UScalar.cast .Usize a).val = a.val := by
  rw [UScalar.cast_val_eq]; apply Nat.mod_eq_of_lt
  have : 2 ^ 8 ≤ 2 ^ UScalarTy.Usize.numBits := Nat.pow_le_pow_right (by decide) (by
    simp only [UScalarTy.numBits]; cases System.Platform.numBits_eq <;> omega)
  omega

theorem pj_bump {r x : List U64} {bk : Bk} {p m : ℕ} (h : Filled r (parity x p) bk m) (i : Usize) (a : U64) (hi : i.val < 256)
    (hb : i.val = byteAt r m) (hp : m % 2 = p) (ha : a = x[m]!) (hs : ∑ j ∈ range (m + 1), parity x p j < 2 ^ 64)
    {β} {k : Bk → Result β} {Q : β → Prop} (hk : ∀ bk', Filled r (parity x p) bk' (m + 1) → k bk' ⦃ o => Q o ⦄) :
    (do let u ← Array.index_usize bk i; let v ← u + a; let b ← Array.update bk i v; k b) ⦃ o => Q o ⦄ := by
  replace ha : a.val = parity x p m := by rw [parity, if_pos hp, ha]
  have h1 := h fun _ => 1
  simp only [bsum, one_mul] at h1
  have h2 : bk.val[i.val]!.val ≤ ∑ v ∈ range 256, bk.val[v]!.val :=
    single_le_sum (f := fun v => bk.val[v]!.val) (fun _ _ => Nat.zero_le _) (mem_range.2 hi)
  rw [sum_range_succ, ← ha, ← h1] at hs
  step with aidx_spec as ⟨u, hu⟩
  step as ⟨v, hv⟩
  step with aupd_spec as ⟨b, hb'⟩
  apply hk
  intro φ
  rw [sum_range_succ, ← h φ, ← hb, ← ha]
  simp only [bsum, hb', get_set _ _ (show i.val < bk.val.length by simpa using hi)]
  rw [← sum_erase_add _ _ (mem_range.2 hi), ← sum_erase_add (range 256) _ (mem_range.2 hi), if_pos rfl, hv, hu,
    sum_congr rfl fun j hj => by rw [if_neg (ne_of_mem_erase hj)]]
  ring

theorem fill_buckets_spec (r x : Slice U64) (hl : x.val.length = 8 * r.val.length)
    (hx : ∀ p, ∑ j ∈ range x.val.length, parity x.val p j < 2 ^ 64) :
    nizk_proj.fill_buckets r x ⦃ a b => Filled r.val (parity x.val 0) a x.val.length ∧
      Filled r.val (parity x.val 1) b x.val.length ⦄ := by
  have hs : ∀ p, ∀ m ≤ x.val.length, ∑ j ∈ range m, parity x.val p j < 2 ^ 64 := fun p m hm =>
    (sum_le_sum_of_subset (range_subset_range.2 hm)).trans_lt (hx p)
  have hmax : x.val.length ≤ Usize.max := by scalar_tac
  unfold nizk_proj.fill_buckets nizk_proj.fill_buckets_loop
  apply loop.spec_decr_nat (fun (p : Bk × Bk × Usize) => r.val.length - p.2.2.val)
    (fun p => p.2.2.val ≤ r.val.length ∧ Filled r.val (parity x.val 0) p.1 (8 * p.2.2.val) ∧
      Filled r.val (parity x.val 1) p.2.1 (8 * p.2.2.val))
  · rintro ⟨bk, bk', j⟩ ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3 ⊢
    unfold nizk_proj.fill_buckets_loop.body
    dsimp only
    split
    · have hj : j.val < r.val.length := by scalar_tac
      step with idx_spec as ⟨w, hw⟩
      step as ⟨i1, hi1⟩
      step as ⟨i2, hi2⟩
      step with prange_spec as ⟨v, lv, hv⟩
      have lv' : v.length = 8 := by simp only [Slice.length]; omega
      have hb : ∀ t < 8, byteAt r.val (8 * j.val + t) = byteOf w.val t := fun t ht => by
        rw [byteAt, hw, show (8 * j.val + t) / 8 = j.val by omega, show (8 * j.val + t) % 8 = t by omega]
      replace h2 : Filled r.val (parity x.val 0) bk (8 * j.val + 0) := h2
      replace h3 : Filled r.val (parity x.val 1) bk' (8 * j.val + 0) := h3
      step with idx_spec as ⟨a0, ha0⟩
      step as ⟨b0, hb0, _⟩
      step as ⟨c0, hc0⟩
      have e0 : c0.val = byteOf w.val 0 := by rw [hc0, pj_cast _ (by rw [hb0, and255]; omega), hb0, and255]; simp [byteOf]
      have l0' := byteOf_lt w.val 0
      refine pj_bump h2 c0 a0 (by omega) (by rw [hb 0 (by omega)]; omega) (by omega) (by rw [ha0, hv 0 (by omega), hi1])
        (hs _ _ (by omega)) fun k0 p0 => ?_
      step with idx_spec as ⟨a1, ha1⟩
      step as ⟨s1, hs1, _⟩
      step as ⟨b1, hb1, _⟩
      step as ⟨c1, hc1⟩
      have e1 : c1.val = byteOf w.val 1 := by
        rw [hc1, pj_cast _ (by rw [hb1, and255]; omega), hb1, and255, hs1, Nat.shiftRight_eq_div_pow]; rfl
      have l1' := byteOf_lt w.val 1
      refine pj_bump (h3.skip (by omega)) c1 a1 (by omega) (by rw [hb 1 (by omega)]; omega) (by omega) (by rw [ha1, hv 1 (by omega), hi1])
        (hs _ _ (by omega)) fun k1 p1 => ?_
      step with idx_spec as ⟨a2, ha2⟩
      step as ⟨s2, hs2, _⟩
      step as ⟨b2, hb2, _⟩
      step as ⟨c2, hc2⟩
      have e2 : c2.val = byteOf w.val 2 := by
        rw [hc2, pj_cast _ (by rw [hb2, and255]; omega), hb2, and255, hs2, Nat.shiftRight_eq_div_pow]; rfl
      have l2' := byteOf_lt w.val 2
      refine pj_bump (p0.skip (by omega)) c2 a2 (by omega) (by rw [hb 2 (by omega)]; omega) (by omega) (by rw [ha2, hv 2 (by omega), hi1])
        (hs _ _ (by omega)) fun k2 p2 => ?_
      step with idx_spec as ⟨a3, ha3⟩
      step as ⟨s3, hs3, _⟩
      step as ⟨b3, hb3, _⟩
      step as ⟨c3, hc3⟩
      have e3 : c3.val = byteOf w.val 3 := by
        rw [hc3, pj_cast _ (by rw [hb3, and255]; omega), hb3, and255, hs3, Nat.shiftRight_eq_div_pow]; rfl
      have l3' := byteOf_lt w.val 3
      refine pj_bump (p1.skip (by omega)) c3 a3 (by omega) (by rw [hb 3 (by omega)]; omega) (by omega) (by rw [ha3, hv 3 (by omega), hi1])
        (hs _ _ (by omega)) fun k3 p3 => ?_
      step with idx_spec as ⟨a4, ha4⟩
      step as ⟨s4, hs4, _⟩
      step as ⟨b4, hb4, _⟩
      step as ⟨c4, hc4⟩
      have e4 : c4.val = byteOf w.val 4 := by
        rw [hc4, pj_cast _ (by rw [hb4, and255]; omega), hb4, and255, hs4, Nat.shiftRight_eq_div_pow]; rfl
      have l4' := byteOf_lt w.val 4
      refine pj_bump (p2.skip (by omega)) c4 a4 (by omega) (by rw [hb 4 (by omega)]; omega) (by omega) (by rw [ha4, hv 4 (by omega), hi1])
        (hs _ _ (by omega)) fun k4 p4 => ?_
      step with idx_spec as ⟨a5, ha5⟩
      step as ⟨s5, hs5, _⟩
      step as ⟨b5, hb5, _⟩
      step as ⟨c5, hc5⟩
      have e5 : c5.val = byteOf w.val 5 := by
        rw [hc5, pj_cast _ (by rw [hb5, and255]; omega), hb5, and255, hs5, Nat.shiftRight_eq_div_pow]; rfl
      have l5' := byteOf_lt w.val 5
      refine pj_bump (p3.skip (by omega)) c5 a5 (by omega) (by rw [hb 5 (by omega)]; omega) (by omega) (by rw [ha5, hv 5 (by omega), hi1])
        (hs _ _ (by omega)) fun k5 p5 => ?_
      step with idx_spec as ⟨a6, ha6⟩
      step as ⟨s6, hs6, _⟩
      step as ⟨b6, hb6, _⟩
      step as ⟨c6, hc6⟩
      have e6 : c6.val = byteOf w.val 6 := by
        rw [hc6, pj_cast _ (by rw [hb6, and255]; omega), hb6, and255, hs6, Nat.shiftRight_eq_div_pow]; rfl
      have l6' := byteOf_lt w.val 6
      refine pj_bump (p4.skip (by omega)) c6 a6 (by omega) (by rw [hb 6 (by omega)]; omega) (by omega) (by rw [ha6, hv 6 (by omega), hi1])
        (hs _ _ (by omega)) fun k6 p6 => ?_
      step with idx_spec as ⟨a7, ha7⟩
      step as ⟨s7, hs7, _⟩
      step as ⟨c7, hc7⟩
      have l7 : s7.val < 256 := by rw [hs7, Nat.shiftRight_eq_div_pow]; have := u64_lt w; omega
      have e7 : c7.val = byteOf w.val 7 := by
        rw [hc7, pj_cast _ l7, byteOf, ← Nat.shiftRight_eq_div_pow, ← hs7, Nat.mod_eq_of_lt l7]
      have l7' := byteOf_lt w.val 7
      refine pj_bump (p5.skip (by omega)) c7 a7 (by omega) (by rw [hb 7 (by omega)]; omega) (by omega) (by rw [ha7, hv 7 (by omega), hi1])
        (hs _ _ (by omega)) fun k7 p7 => ?_
      step as ⟨j1, hj1⟩
      exact ⟨by omega, by rw [hj1]; exact p6.skip (by omega), by rw [hj1]; exact p7, by omega⟩
    · have : j.val = r.val.length := by scalar_tac
      simp only [WP.spec_ok]
      rw [hl, ← this]; exact ⟨h2, h3⟩
  · refine ⟨by simp, fun φ => ?_, fun φ => ?_⟩ <;>
    · simp only [bsum]
      rw [sum_eq_zero fun v hv => by rw [rep_get _ _ (by simpa using hv)]; simp]
      simp

theorem halve_spec (bk : Bk) (h : Usize) (hh : h.val ≤ 128) (hs : bsum bk (2 * h.val) (fun _ => 1) < 2 ^ 64) :
    nizk_proj.halve bk h ⦃ s o => s.val = bsum bk (2 * h.val) (· / h.val) ∧
      ∀ φ, bsum o h.val φ = bsum bk (2 * h.val) fun v => φ (v % h.val) ⦄ := by
  have sp : ∀ φ, bsum bk (2 * h.val) φ =
      ∑ i ∈ range h.val, (φ i * bk.val[i]!.val + φ (h.val + i) * bk.val[h.val + i]!.val) := fun φ => by
    rw [bsum, two_mul, sum_range_add, sum_add_distrib]
  rw [sp] at hs
  simp only [one_mul] at hs
  unfold nizk_proj.halve nizk_proj.halve_loop
  apply loop.spec_decr_nat (fun (p : Bk × U64 × Usize) => h.val - p.2.2.val)
    (fun p => p.2.2.val ≤ h.val ∧ p.2.1.val = ∑ i ∈ range p.2.2.val, bk.val[h.val + i]!.val ∧
      ∀ k, p.1.val[k]!.val = if k < p.2.2.val then bk.val[k]!.val + bk.val[h.val + k]!.val else bk.val[k]!.val)
  · rintro ⟨b, s, i⟩ ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3 ⊢
    unfold nizk_proj.halve_loop.body
    split
    · have hi : i.val < h.val := by scalar_tac
      have b1 : ∑ k ∈ range (i.val + 1), bk.val[h.val + k]!.val ≤
          ∑ i ∈ range h.val, (bk.val[i]!.val + bk.val[h.val + i]!.val) :=
        (sum_le_sum_of_subset (range_subset_range.2 hi)).trans (sum_le_sum fun _ _ => Nat.le_add_left _ _)
      have b2 := single_le_sum (f := fun i => bk.val[i]!.val + bk.val[h.val + i]!.val)
        (fun _ _ => Nat.zero_le _) (mem_range.2 hi)
      rw [sum_range_succ, ← h2] at b1
      step as ⟨i1, hi1⟩
      step with aidx_spec as ⟨v, hv⟩
      have ev : v.val = bk.val[h.val + i.val]!.val := by rw [hv, h3, hi1, if_neg (by omega)]
      step as ⟨s1, hs1⟩
      step with aidx_spec as ⟨u, hu⟩
      have eu : u.val = bk.val[i.val]!.val := by rw [hu, h3, if_neg (by omega)]
      step as ⟨t, ht⟩
      step with aupd_spec as ⟨a, ha⟩
      step as ⟨i4, hi4⟩
      refine ⟨by omega, by rw [hi4, sum_range_succ, ← h2, hs1, ev], fun k => ?_, by omega⟩
      rw [ha, get_set _ _ (by simp; omega), hi4]
      split_ifs with c1 c2 c2
      · rw [ht, eu, ev, c1]
      · omega
      · rw [h3, if_pos (by omega)]
      · rw [h3, if_neg (by omega)]
    · have e : i.val = h.val := by scalar_tac
      simp only [WP.spec_ok]
      refine ⟨?_, fun φ => ?_⟩
      · rw [sp, h2, e]
        refine sum_congr rfl fun k hk => ?_
        have := mem_range.1 hk
        rw [Nat.div_eq_of_lt this, Nat.add_div_left _ (by omega), Nat.div_eq_of_lt this]; simp
      · rw [sp, bsum]
        refine sum_congr rfl fun k hk => ?_
        have := mem_range.1 hk
        rw [h3, if_pos (by omega), Nat.add_mod_left, Nat.mod_eq_of_lt this]; ring
  · simp

/-- The first `n` buckets sort `m` values of `g` by their bytes modulo `n`. -/
def Sorted (r : List U64) (g : ℕ → ℕ) (m : ℕ) (bk : Bk) (n : ℕ) : Prop :=
  ∀ φ : ℕ → ℕ, bsum bk n φ = ∑ j ∈ range m, φ (byteAt r j % n) * g j

theorem halve_bit {r g m} (hx : ∑ j ∈ range m, g j < 2 ^ 64) {bk : Bk} (h : Usize) (b : ℕ)
    (hb : b < 8) (hh : h.val = 2 ^ b) (hs : Sorted r g m bk (2 * h.val)) :
    nizk_proj.halve bk h ⦃ s o => s.val = ∑ j ∈ range m, bitNat (byteAt r j) b * g j ∧ Sorted r g m o h.val ⦄ := by
  have : h.val ≤ 128 := hh ▸ (Nat.pow_le_pow_right (by decide) (by omega) : 2 ^ b ≤ 2 ^ 7)
  apply WP.spec_mono (halve_spec bk h this (by rw [hs]; simpa using hx))
  rintro ⟨s, o⟩ ⟨h1, h2⟩
  refine ⟨?_, fun φ => ?_⟩
  · rw [h1, hs, hh]
    refine sum_congr rfl fun j _ => ?_
    rw [bitNat, mul_comm 2, Nat.mod_mul_right_div_self]
  · rw [h2, hs]
    refine sum_congr rfl fun j _ => ?_
    rw [Nat.mod_mod_of_dvd _ (Dvd.intro_left 2 rfl)]

/-- Row `t` of the four that one byte row of R holds, on the values `g`. -/
def row4 (q : ℕ) (r : List U64) (g : ℕ → ℕ) (m t : ℕ) : ZMod q :=
  ∑ j ∈ range m, ((bitNat (byteAt r j) (2 * t) : ZMod q) - bitNat (byteAt r j) (2 * t + 1)) * g j

theorem rows4_spec (h : Zq.WF z q) {r g m} {bk : Bk} (hx : ∑ j ∈ range m, g j < 2 ^ 64) (hbk : Filled r g bk m) :
    nizk_proj.rows4 z bk ⦃ o => (o.1.1.val < q ∧ o.1.2.1.val < q ∧ o.1.2.2.1.val < q ∧ o.1.2.2.2.val < q) ∧
      (o.1.1.val : ZMod q) = row4 q r g m 0 ∧ (o.1.2.1.val : ZMod q) = row4 q r g m 1 ∧
      (o.1.2.2.1.val : ZMod q) = row4 q r g m 2 ∧ (o.1.2.2.2.val : ZMod q) = row4 q r g m 3 ⦄ := by
  have key : ∀ t, ((∑ j ∈ range m, bitNat (byteAt r j) (2 * t) * g j : ℕ) : ZMod q) -
      (∑ j ∈ range m, bitNat (byteAt r j) (2 * t + 1) * g j : ℕ) = row4 q r g m t := fun t => by
    rw [row4]; push_cast; rw [← sum_sub_distrib]
    exact sum_congr rfl fun j _ => by rw [sub_mul]
  have q8 : Sorted r g m bk 256 := fun φ =>
    (hbk φ).trans (sum_congr rfl fun j _ => by rw [Nat.mod_eq_of_lt (byteAt_lt _ _)])
  unfold nizk_proj.rows4
  step with halve_bit hx 128#usize 7 (by decide) rfl q8 as ⟨s7, k7, e7, q7⟩
  step with halve_bit hx 64#usize 6 (by decide) rfl q7 as ⟨s6, k6, e6, q6⟩
  step with halve_bit hx 32#usize 5 (by decide) rfl q6 as ⟨s5, k5, e5, q5⟩
  step with halve_bit hx 16#usize 4 (by decide) rfl q5 as ⟨s4, k4, e4, q4⟩
  step with halve_bit hx 8#usize 3 (by decide) rfl q4 as ⟨s3, k3, e3, q3⟩
  step with halve_bit hx 4#usize 2 (by decide) rfl q3 as ⟨s2, k2, e2, q2⟩
  step with halve_bit hx 2#usize 1 (by decide) rfl q2 as ⟨s1, k1, e1, q1⟩
  step with halve_bit hx 1#usize 0 (by decide) rfl q1 as ⟨s0, k0, e0, q0⟩
  step with reduce_spec h as ⟨a0, la0, ea0⟩
  step with reduce_spec h as ⟨b0, lb0, eb0⟩
  step with sub_spec h as ⟨c0, lc0, ec0⟩
  step with reduce_spec h as ⟨a1, la1, ea1⟩
  step with reduce_spec h as ⟨b1, lb1, eb1⟩
  step with sub_spec h as ⟨c1, lc1, ec1⟩
  step with reduce_spec h as ⟨a2, la2, ea2⟩
  step with reduce_spec h as ⟨b2, lb2, eb2⟩
  step with sub_spec h as ⟨c2, lc2, ec2⟩
  step with reduce_spec h as ⟨a3, la3, ea3⟩
  step with reduce_spec h as ⟨b3, lb3, eb3⟩
  step with sub_spec h as ⟨c3, lc3, ec3⟩
  exact ⟨lc0, lc1, lc2, lc3, by rw [ec0, ea0, eb0, e0, e1]; exact key 0, by rw [ec1, ea1, eb1, e2, e3]; exact key 1,
    by rw [ec2, ea2, eb2, e4, e5]; exact key 2, by rw [ec3, ea3, eb3, e6, e7]; exact key 3⟩

theorem project4_spec (h : Zq.WF z q) (r x : Slice U64) (out : VecU) {n} {F : ℕ → ZMod q}
    (hl : x.val.length = 8 * r.val.length) (hx : ∀ p, ∑ j ∈ range x.val.length, parity x.val p j < 2 ^ 64)
    (ho : IsVec q n out.val F) (hn : n ≤ 2 ^ 10)
    (hF : ∀ t < 4, F (n + t) = ∑ j ∈ range x.val.length,
      ((bitNat (byteAt r.val j) (2 * t) : ZMod q) - bitNat (byteAt r.val j) (2 * t + 1)) * vw q x.val j) :
    nizk_proj.project4 z r x out ⦃ o => IsVec q (n + 4) o.val F ⦄ := by
  have key : ∀ t < 4, row4 q r.val (parity x.val 0) x.val.length t + row4 q r.val (parity x.val 1) x.val.length t
      = F (n + t) := fun t ht => by
    rw [hF t ht, row4, row4, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [← mul_add, parity, parity, vw]
    rcases Nat.mod_two_eq_zero_or_one j with e | e <;> simp [e]
  have hm := usize_max_ge
  have l0 := ho.len
  unfold nizk_proj.project4
  step with fill_buckets_spec r x hl hx as ⟨ba, bb, ha, hb⟩
  refine WP.spec_bind (rows4_spec h (hx 0) ha) ?_
  rintro ⟨⟨a0, a1, a2, a3⟩, _⟩ ⟨⟨la0, la1, la2, la3⟩, ea0, ea1, ea2, ea3⟩
  refine WP.spec_bind (rows4_spec h (hx 1) hb) ?_
  rintro ⟨⟨b0, b1, b2, b3⟩, _⟩ ⟨⟨lb0, lb1, lb2, lb3⟩, eb0, eb1, eb2, eb3⟩
  dsimp only at *
  step with add_spec h as ⟨c0, lc0, ec0⟩
  have v0 := ho.psnoc lc0 (by rw [ec0, ea0, eb0]; exact key 0 (by decide))
  step as ⟨o1, ho1⟩
  have l1 : o1.val.length = n + 1 := by rw [ho1]; exact v0.len
  step with add_spec h as ⟨c1, lc1, ec1⟩
  have v1 := (ho1 ▸ v0 :).psnoc lc1 (by rw [ec1, ea1, eb1]; exact key 1 (by decide))
  step as ⟨o2, ho2⟩
  have l2 : o2.val.length = n + 2 := by rw [ho2]; exact v1.len
  step with add_spec h as ⟨c2, lc2, ec2⟩
  have v2 := (ho2 ▸ v1 :).psnoc lc2 (by rw [ec2, ea2, eb2]; exact key 2 (by decide))
  step as ⟨o3, ho3⟩
  have l3 : o3.val.length = n + 3 := by rw [ho3]; exact v2.len
  step with add_spec h as ⟨c3, lc3, ec3⟩
  have v3 := (ho3 ▸ v2 :).psnoc lc3 (by rw [ec3, ea3, eb3]; exact key 3 (by decide))
  step as ⟨o4, ho4⟩
  exact ho4 ▸ v3

@[step] theorem project_spec (h : Zq.WF z q) (p : nizk_proj.Proj) (r x : Slice U64) {B f} {X : Raw B} {sid}
    (hp : Proj.WF q p B) (hr : RWords p r.val X sid) (hx : IsVec q p.cols.val x.val f) :
    nizk_proj.project z p r x ⦃ o => IsVec q p.rows.val o.val
      fun i => ∑ j ∈ range p.cols.val, X.bin q p.cols.val sid i j * f j ⦄ := by
  have hrl := hr.length
  obtain ⟨⟨R, hR⟩, hR'⟩ := hp.rows
  obtain ⟨hc8, hc, hcq⟩ := hp.cols
  have hxl := hx.len
  have hsum : ∀ p, ∑ j ∈ range x.val.length, parity x.val p j < 2 ^ 64 := fun _ => by
    obtain ⟨c, e⟩ := hc8
    have e2 : x.val.length = 2 * (4 * c) := by omega
    rw [e2]
    refine (parity_sum fun j hj => hx.bd j (by omega)).trans_lt ?_
    rw [e, mul_assoc] at hcq; rw [mul_assoc]; omega
  unfold nizk_proj.project
  step as ⟨nw, hnw⟩
  unfold nizk_proj.project_loop
  apply loop.spec_decr_nat (fun (s : VecU × Usize × Usize) => p.rows.val / 4 - s.2.2.val)
    (fun s => s.2.2.val ≤ p.rows.val / 4 ∧ s.2.1.val = s.2.2.val * nw.val ∧ IsVec q (4 * s.2.2.val) s.1.val
      fun i => ∑ j ∈ range p.cols.val, X.bin q p.cols.val sid i j * f j)
  · rintro ⟨out, o, g⟩ ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3 ⊢
    unfold nizk_proj.project_loop.body
    step as ⟨i1, hi1⟩
    split
    · have hg : g.val < p.rows.val / 4 := by scalar_tac
      have hb : g.val * nw.val + nw.val ≤ r.val.length := by
        rw [hrl, ← hnw, ← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hg
      have : r.val.length ≤ Usize.max := by scalar_tac
      step as ⟨i2, hi2⟩
      step with prange_spec as ⟨s, ls, hs⟩
      step with project4_spec h s x out (by omega) hsum h3 (by omega) (fun t ht => by
        rw [hxl]
        refine sum_congr rfl fun j hj => ?_
        have := mem_range.1 hj
        rw [hr.bin hc8 hg ht this, hx.val j this, byteAt, hs _ (by omega), h2, hnw]) as ⟨o1, ho1⟩
      step as ⟨g1, hg1⟩
      exact ⟨by omega, by rw [hi2, h2, hg1]; ring, by rw [hg1]; exact ho1, by omega⟩
    · have e : 4 * g.val = p.rows.val := by scalar_tac
      simp only [WP.spec_ok]
      exact e ▸ h3
  · exact ⟨by simp, by simp, IsVec.pnil _⟩

end Sylvanite.Impl
