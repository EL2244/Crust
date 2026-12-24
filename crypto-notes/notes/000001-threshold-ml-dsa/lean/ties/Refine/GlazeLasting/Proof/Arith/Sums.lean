import Refine.GlazeLasting.Proof.Arith.Field
/-! # Sums of products, products, powers and casts from integers -/
noncomputable section
namespace Refine.GlazeLasting.Arith.Own
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting Classical Finset
open MoulinUnaided.Ring (big three lt64)

/-- The number in words 2 i and 2 i + 1. -/
def pair (s : zq.Sum) (i : ℕ) : ℕ := s.val[2 * i]!.val + 2 ^ 64 * s.val[2 * i + 1]!.val
theorem sum_add (s : zq.Sum) (i : Usize) (x : U128) (hi : i.val < 3) (h : pair s i.val + x.val < 2 ^ 128) :
    zq.Sum.add s i x ⦃ r => ∀ j < 3, pair r j = pair s j + if j = i.val then x.val else 0 ⦄ := by
  have n : s.val.length = 6 := by simp
  unfold zq.Sum.add
  step*
  intro j hj
  have b2 := lt64 i2; have b7 := lt64 i7; have bl := lt64 low; have := lt128 x
  have e2 : s.val[2 * i.val]! = i2 := by rw [i2_post, getElem!_pos _ _ (by omega)]; simp only [i1_post]
  have e7 : s.val[2 * i.val + 1]! = i7 := by
    rw [i7_post, getElem!_pos _ _ (by omega)]; simp only [a_post, i6_post, i5_post, i4_post, Array.set_val_eq]; rw [List.getElem_set_ne (by omega)]
  unfold pair at *
  rw [e2, e7] at h
  simp only [a1_post, a_post, Array.set_val_eq, i14_post, i13_post, i4_post]
  rw [get_set _ _ _ _ (by simp; omega), get_set _ _ _ _ (by omega), get_set _ _ _ _ (by simp; omega), get_set _ _ _ _ (by omega)]
  by_cases c : j = i.val
  · subst c
    rw [if_neg (by omega), if_pos rfl, if_pos rfl, if_pos rfl, e2, e7]
    have m : UScalar.max .U64 = 2 ^ 64 - 1 := by simp [U64.max, U64.numBits]
    have z : U64.size = 2 ^ 64 := by simp [U64.size, U64.numBits]
    rw [m, z, i3_post, to64] at low_post
    simp only [i12_post, i10_post, i9_post, wadd, to64, i8_post, i11_post, Nat.shiftRight_eq_div_pow]
    split at low_post <;> obtain ⟨p, rfl⟩ := low_post <;> simp only [Bool.toNat_true, Bool.toNat_false] <;> clear * - p h b2 b7 bl this <;> omega
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg c]; rfl
theorem isSum_iff {n s v} : IsSum n s v ↔ (∀ i < 3, pair s i ≤ n * 2 ^ 103) ∧ ((pair s 0 + 2 ^ 44 * pair s 1 + 2 ^ 88 * pair s 2 : ℕ) : ZQ) = v := Iff.rfl
theorem sum_zero : IsSum 0 zq.Sum.ZERO 0 := by
  have : ∀ i, pair zq.Sum.ZERO i = 0 := fun i => by
    have : ∀ j : ℕ, (zq.Sum.ZERO.val[j]!).val = 0 := fun j => by
      unfold zq.Sum.ZERO; simp only [Array.repeat_val, List.getElem!_eq_getElem?_getD, List.getElem?_replicate]; split <;> rfl
    rw [pair, this, this]; rfl
  simp [isSum_iff, this]
@[step] theorem wide_spec (a b : U64) : zq.wide a b ⦃ r => r.val = a.val * b.val ⦄ := by
  unfold zq.wide
  step*
  have : a.val * b.val < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' (lt64 a) (lt64 b)
  simp only [wmul', to128, *]; omega
theorem three_adds {n s t} (h : IsSum n s t) (hn : n < 2 ^ 22) (x y z : U128) (hx : x.val ≤ 2 ^ 103) (hy : y.val ≤ 2 ^ 103) (hz : z.val ≤ 2 ^ 103) :
    (do let s1 ← zq.Sum.add s 0#usize x; let s2 ← zq.Sum.add s1 1#usize y; zq.Sum.add s2 2#usize z) ⦃ r =>
      IsSum (n + 1) r (t + (x.val + 2 ^ 44 * y.val + 2 ^ 88 * z.val : ℕ)) ⦄ := by
  obtain ⟨b, e⟩ := isSum_iff.1 h
  have b0 := b 0 (by omega); have b1 := b 1 (by omega); have b2 := b 2 (by omega)
  refine spec_bind (sum_add _ _ _ (by simp) (by show pair s 0 + _ < _; omega)) fun s1 h1 => ?_
  have p0 := h1 0 (by omega); have p1 := h1 1 (by omega); have p2 := h1 2 (by omega)
  simp at p0 p1 p2
  refine spec_bind (sum_add _ _ _ (by simp) (by show pair s1 1 + _ < _; omega)) fun s2 h2 => ?_
  have q0 := h2 0 (by omega); have q1 := h2 1 (by omega); have q2 := h2 2 (by omega)
  simp at q0 q1 q2
  refine spec_mono (sum_add _ _ _ (by simp) (by show pair s2 2 + _ < _; omega)) fun r h3 => ?_
  have r0 := h3 0 (by omega); have r1 := h3 1 (by omega); have r2 := h3 2 (by omega)
  simp at r0 r1 r2
  refine isSum_iff.2 ⟨fun i hi => ?_, ?_⟩
  · obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    all_goals omega
  · rw [← e, ← Nat.cast_add]; congr 1; omega
theorem IsSum.to {n s u v} (h : IsSum n s u) (e : u = v) : IsSum n s v := e ▸ h
theorem prod_le {a b A B : ℕ} (ha : a < A) (hb : b < B) : a * b ≤ A * B := Nat.mul_le_mul ha.le hb.le
@[step] theorem add_product_spec {n s t x y u v} (h : IsSum n s t) (hx : IsZ x u) (hy : IsZ y v) (hn : n < 2 ^ 22) :
    zq.Sum.add_product s x y ⦃ r => IsSum (n + 1) r (t + u * v) ⦄ := by
  obtain ⟨a, b, c, rfl, ha, hb, hc, e, lt⟩ := IsZ.parts hx
  obtain ⟨a', b', c', rfl, ha', hb', hc', e', lt'⟩ := IsZ.parts hy
  have f := fold_val
  have w (p q : U64) : zq.wide p q = ok (core.num.U128.wrapping_mul (UScalar.cast .U128 p) (UScalar.cast .U128 q)) := by simp [zq.wide, lift]
  have wv (p q : U64) : (core.num.U128.wrapping_mul (UScalar.cast .U128 p) (UScalar.cast .U128 q)).val = p.val * q.val := by
    have : p.val * q.val < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' (lt64 p) (lt64 q)
    simp only [wmul', to128]; omega
  have i0 (p q r : U64) : (Array.make 3#usize [p, q, r]).index_usize 0#usize = ok p := rfl
  have i1 (p q r : U64) : (Array.make 3#usize [p, q, r]).index_usize 1#usize = ok q := rfl
  have i2 (p q r : U64) : (Array.make 3#usize [p, q, r]).index_usize 2#usize = ok r := rfl
  unfold zq.Sum.add_product
  simp only [i0, i1, i2, w, lift, bind_tc_ok]
  have o1 : (core.num.U64.wrapping_mul b' zq.FOLD).val = b'.val * 10239 := by rw [wmul, f]; omega
  have o2 : (core.num.U64.wrapping_mul c' zq.FOLD).val = c'.val * 10239 := by rw [wmul, f]; omega
  have m00 := prod_le ha ha'; have m01 := prod_le ha hb'; have m02 := prod_le ha hc'
  have m10 := prod_le hb ha'; have m11 := prod_le hb hb'; have m12 := prod_le hb hc'
  have m20 := prod_le hc ha'; have m21 := prod_le hc hb'; have m22 := prod_le hc hc'
  have key : u * v = ((a.val * a'.val + b.val * c'.val * 10239 + c.val * b'.val * 10239) + 2 ^ 44 * (a.val * b'.val + b.val * a'.val + c.val * c'.val * 10239) +
      2 ^ 88 * (a.val * c'.val + b.val * b'.val + c.val * a'.val) : ℕ) := by
    rw [← cast_val u, ← cast_val v, ← e, ← e', ← Nat.cast_mul]
    exact cast_eq (k := 0) (l := b.val * c'.val + c.val * b'.val + 2 ^ 44 * (c.val * c'.val)) (by ring)
  refine spec_mono (three_adds h hn _ _ _ ?_ ?_ ?_) fun r hr => IsSum.to hr ?_
  all_goals clear e e' lt lt' hx hy; simp (disch := omega) only [wadd', wv, o1, o2, ← Nat.mul_assoc, mod128]
  · omega
  · omega
  · omega
  · rw [key]
@[step] theorem add_small_spec {n s t x u} (k : U64) (h : IsSum n s t) (hx : IsZ x u) (hk : k.val < 2 ^ 50) (hn : n < 2 ^ 22) :
    zq.Sum.add_small s x k ⦃ r => IsSum (n + 1) r (t + (k.val : ℕ) * u) ⦄ := by
  obtain ⟨a, b, c, rfl, ha, hb, hc, e, lt⟩ := IsZ.parts hx
  obtain ⟨bd, ev⟩ := isSum_iff.1 h
  have each (i : ℕ) (hi : i < 3) : ([a, b, c][i]!).val * k.val ≤ 2 ^ 44 * 2 ^ 50 := by
    obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    all_goals exact prod_le (by assumption) hk
  unfold zq.Sum.add_small zq.Sum.add_small_loop
  refine index_loop _ (fun m (σ : zq.Sum × zq.Zq) => σ.2 = Array.make 3#usize [a, b, c] ∧ ∀ j < 3, pair σ.1 j = pair s j + if j < m then ([a, b, c][j]!).val * k.val else 0)
    _ _ _ _ (by simp) ⟨rfl, by simp⟩ ?_ ?_
  · rintro i it it' ⟨s1, _⟩ hi e ⟨rfl, h1⟩
    simp only [zq.Sum.add_small_loop.body, e, bind_tc_ok]
    have hi : i.val < 3 := hi
    step as ⟨w, hw⟩
    step as ⟨p, hp⟩
    have ew : w = [a, b, c][i.val]! := by rw [hw, getElem!_pos _ _ (by simpa using hi)]; rfl
    have g1 := each _ hi; have g2 := h1 _ hi; have g3 := bd _ hi
    rw [if_neg (by omega)] at g2; rw [← ew, ← hp] at g1
    refine spec_bind (sum_add s1 i p hi (by dsimp only at g2; omega)) fun s2 h2 => (spec_ok _).2 ?_
    refine ⟨_, rfl, rfl, fun j hj => ?_⟩
    rw [h2 j hj, h1 j hj, hp, ew]
    by_cases c : j = i.val
    · subst c; simp
    · simp only [c, if_false, show j < i.val + 1 ↔ j < i.val by omega, Nat.add_zero]
  · rintro it it' ⟨s1, _⟩ e' ⟨rfl, h1⟩
    simp only [zq.Sum.add_small_loop.body, e', bind_tc_ok, spec_ok]
    refine ⟨_, rfl, isSum_iff.2 ⟨fun i hi => ?_, ?_⟩⟩
    · have := each _ hi; have g := h1 _ hi; have := bd _ hi
      rw [if_pos (by simpa using hi)] at g; dsimp only at *; omega
    · rw [h1 0 (by omega), h1 1 (by omega), h1 2 (by omega), ← ev, ← cast_val u, ← e]; simp; ring
@[step] theorem reduce_spec {n s t} (h : IsSum n s t) (hn : n ≤ 2 ^ 22) : zq.Sum.reduce s ⦃ r => IsZ r t ⦄ := by
  obtain ⟨bd, ev⟩ := isSum_iff.1 h
  have n6 : s.val.length = 6 := by simp
  have j (p q : U64) : p.val ||| q.val * 2 ^ 64 % 2 ^ 128 = p.val + 2 ^ 64 * q.val := by
    have := lt64 q; rw [Nat.mod_eq_of_lt (by omega), or_up (lt64 p), Nat.mul_comm]
  unfold zq.Sum.reduce
  iterate 18 step
  have : i5.val = pair s 0 ∧ i11.val = pair s 1 ∧ i17.val = pair s 2 := by
    simp only [UScalar.val_or, to128, Nat.shiftLeft_eq, U128.size, U128.numBits, UScalarTy.numBits, j, pair, *]
    simp [getElem!_pos, n6]
  have b0 := bd 0 (by omega); have b1 := bd 1 (by omega); have b2 := bd 2 (by omega)
  refine spec_mono (fold_spec _ _ _ (by omega) (by omega) (by omega)) fun r hr => IsZ.to hr ?_
  rw [this.1, this.2.1, this.2.2, ev]
@[step] theorem mul_spec {x y u v} (hx : IsZ x u) (hy : IsZ y v) : zq.Zq.Insts.CoreOpsArithMulZqZq.mul x y ⦃ r => IsZ r (u * v) ⦄ :=
  spec_bind (add_product_spec sum_zero hx hy (by omega)) fun _ h => spec_mono (reduce_spec h (by omega)) fun _ h => IsZ.to h (zero_add _)
end Refine.GlazeLasting.Arith.Own
