import Mathlib.Tactic
import Sylvanite.Gen.Zq
import Sylvanite.Proof.Impl.ZqDefs
open Aeneas Aeneas.Std sylvanite_core

namespace Sylvanite.Impl
variable {z : zq.Zq} {q : ℕ}

@[simp, scalar_tac_simps] theorem M32_val : zq.M32.val = 2 ^ 32 - 1 := by unfold zq.M32; rfl
@[simp, scalar_tac_simps] theorem M26_val : zq.M26.val = 2 ^ 26 - 1 := by unfold zq.M26; rfl
@[simp, scalar_tac_simps] theorem M24_val : zq.M24.val = 2 ^ 24 - 1 := by unfold zq.M24; rfl

theorem and_M32 (x : U64) : (x &&& zq.M32).val = x.val % 2 ^ 32 := by
  rw [UScalar.val_and, M32_val, Nat.and_two_pow_sub_one_eq_mod]
theorem and_M26 (x : U64) : (x &&& zq.M26).val = x.val % 2 ^ 26 := by
  rw [UScalar.val_and, M26_val, Nat.and_two_pow_sub_one_eq_mod]
theorem and_M24 (x : U64) : (x &&& zq.M24).val = x.val % 2 ^ 24 := by
  rw [UScalar.val_and, M24_val, Nat.and_two_pow_sub_one_eq_mod]

theorem wsub (x y : U64) :
    (core.num.U64.wrapping_sub x y).val = (x.val + (2 ^ 64 - y.val)) % 2 ^ 64 := by
  simp [U64.size, U64.numBits]
theorem wadd (x y : U64) : (core.num.U64.wrapping_add x y).val = (x.val + y.val) % 2 ^ 64 := by
  simp [U64.size, U64.numBits]
theorem wmul (x y : U64) : (core.num.U64.wrapping_mul x y).val = (x.val * y.val) % 2 ^ 64 := by
  simp [U64.size, U64.numBits]
theorem u64_lt (x : U64) : x.val < 2 ^ 64 := x.hBounds
theorem u64_max : U64.max = 2 ^ 64 - 1 := by simp [U64.max, U64.numBits]

/-- Steps whose results are stated as equations between natural numbers. -/
theorem m32_spec (x : U64) : lift (x &&& zq.M32) ⦃ r => r.val = x.val % 2 ^ 32 ⦄ := by
  simp only [lift, WP.spec_ok, and_M32]
theorem m26_spec (x : U64) : lift (x &&& zq.M26) ⦃ r => r.val = x.val % 2 ^ 26 ⦄ := by
  simp only [lift, WP.spec_ok, and_M26]
theorem m24_spec (x : U64) : lift (x &&& zq.M24) ⦃ r => r.val = x.val % 2 ^ 24 ⦄ := by
  simp only [lift, WP.spec_ok, and_M24]
theorem shr_spec (n : ℕ) (x : U64) (k : I32) (h0 : k.val = n) (h1 : n < 64) :
    x >>> k ⦃ r => r.val = x.val / 2 ^ n ⦄ := by
  step as ⟨r, hr⟩
  rw [hr, Nat.shiftRight_eq_div_pow]; congr 2; scalar_tac
theorem mul_spec' (x y : U64) (A B : ℕ) (hx : x.val ≤ A) (hy : y.val ≤ B) (h : A * B < 2 ^ 64) :
    x * y ⦃ r => r.val = x.val * y.val ∧ r.val ≤ A * B ⦄ := by
  have := Nat.mul_le_mul hx hy
  have := u64_max
  step as ⟨r, hr⟩
  omega

theorem QOk.lt (h : QOk q) : q < 2 ^ 48 := by unfold QOk at h; omega
theorem QOk.gt (h : QOk q) : 2 ^ 27 < q := by unfold QOk at h; omega
theorem QOk.odd (h : QOk q) : q % 2 = 1 := by unfold QOk at h; omega
theorem Zq.WF.lt (h : Zq.WF z q) : q < 2 ^ 48 := h.ok.lt
theorem Zq.WF.gt (h : Zq.WF z q) : 2 ^ 27 < q := h.ok.gt

/-- Powers of two cancel modulo an odd q. -/
theorem QOk.cancel (h : QOk q) (k : ℕ) {a b : ZMod q} (e : a * 2 ^ k = b * 2 ^ k) : a = b := by
  have : IsUnit ((2 : ℕ) : ZMod q) := by
    rw [ZMod.isUnit_iff_coprime, Nat.coprime_two_left, Nat.odd_iff]; exact h.odd
  exact ((this.pow k).mul_left_inj).1 (by simpa using e)

theorem cast_of_eq {a b k l : ℕ} (h : a + k * q = b + l * q) : (a : ZMod q) = b := by
  simpa using congrArg (Nat.cast : ℕ → ZMod q) h

theorem csub_nat (m x : U64) (hm : m.val < 2 ^ 63) (h : x.val < 2 * m.val) :
    zq.csub m x ⦃ r => r.val = x.val % m.val ⦄ := by
  unfold zq.csub
  step as ⟨t, t_post⟩
  step as ⟨i, i_post⟩
  have ht : t.val = (x.val + (2 ^ 64 - m.val)) % 2 ^ 64 := by rw [t_post, wsub]
  rw [wadd]
  by_cases hx : x.val < m.val
  · rw [if_pos (by omega)] at i_post
    rw [Nat.mod_eq_of_lt hx]; omega
  · rw [if_neg (by omega)] at i_post
    rw [Nat.mod_eq_sub_mod (by omega : x.val ≥ m.val), Nat.mod_eq_of_lt (by omega : x.val - m.val < m.val)]
    omega

@[step]
theorem csub_spec (h : Zq.WF z q) (x : U64) (hx : x.val < 2 * q) :
    zq.csub z.q x ⦃ r => r.val < q ∧ (r.val : ZMod q) = x.val ⦄ := by
  have := h.lt; have := h.gt
  apply WP.spec_mono (csub_nat z.q x (by rw [h.q_eq]; omega) (by rw [h.q_eq]; omega))
  intro r hr
  rw [hr, h.q_eq]
  exact ⟨Nat.mod_lt _ (by omega), by simp⟩

@[step]
theorem add_spec (h : Zq.WF z q) (a b : U64) (ha : a.val < q) (hb : b.val < q) :
    z.add a b ⦃ r => r.val < q ∧ (r.val : ZMod q) = a.val + b.val ⦄ := by
  unfold zq.Zq.add
  have := h.lt
  step as ⟨i, hi⟩
  step with csub_spec h as ⟨r, h1, h2⟩
  exact ⟨h1, by rw [h2, hi, Nat.cast_add]⟩

@[step]
theorem sub_spec (h : Zq.WF z q) (a b : U64) (ha : a.val < q) (hb : b.val < q) :
    z.sub a b ⦃ r => r.val < q ∧ (r.val : ZMod q) = a.val - b.val ⦄ := by
  unfold zq.Zq.sub
  have := h.lt; have := h.q_eq
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  step with csub_spec h as ⟨r, h1, h2⟩
  refine ⟨h1, ?_⟩
  have : ((i1.val + b.val : ℕ) : ZMod q) = (a.val : ℕ) := cast_of_eq (k := 0) (l := 1) (by omega)
  rw [h2, ← this]; push_cast; ring

@[step]
theorem neg_spec (h : Zq.WF z q) (a : U64) (ha : a.val < q) :
    z.neg a ⦃ r => r.val < q ∧ (r.val : ZMod q) = -a.val ⦄ := by
  unfold zq.Zq.neg
  have := h.lt; have := h.q_eq; have := h.gt
  step as ⟨i, hi⟩
  step with csub_spec h as ⟨r, h1, h2⟩
  refine ⟨h1, ?_⟩
  have : ((i.val + a.val : ℕ) : ZMod q) = (0 : ℕ) := cast_of_eq (k := 0) (l := 1) (by omega)
  rw [h2]; push_cast at this; linear_combination this

theorem redc_low {t qi q : ℕ} (h : qi * q % 2 ^ 32 = 1) :
    (t % 2 ^ 32 * qi % 2 ^ 32 * q) % 2 ^ 32 = t % 2 ^ 32 := by
  rw [Nat.mod_mul_mod, mul_assoc, Nat.mul_mod, h]; simp

@[step]
theorem redc_spec (h : Zq.WF z q) (t : U64) :
    z.redc t ⦃ r => r.val ≤ q + t.val / 2 ^ 32 ∧ (r.val : ZMod q) * 2 ^ 32 = t.val ⦄ := by
  unfold zq.Zq.redc
  have := h.lt; have hq := h.q_eq; have := u64_lt t; have := u64_max
  split
  · rename_i hs
    have hs := h.small.1 hs
    have := h.qi_lt
    step with m32_spec as ⟨i, hi⟩
    step with m32_spec as ⟨i1, hi1⟩
    step with mul_spec' i i1 (2 ^ 32 - 1) (2 ^ 32 - 1) as ⟨i2, hi2, _⟩
    step with m32_spec as ⟨m, hm⟩
    step with shr_spec 32 as ⟨i3, hi3⟩
    step as ⟨i4, hi4⟩
    step with m32_spec as ⟨i5, hi5⟩
    rw [hq, Nat.mod_eq_of_lt hs] at hi5
    rw [Nat.mod_eq_of_lt h.qi_lt] at hi1
    step with mul_spec' m i5 (2 ^ 32 - 1) (2 ^ 32 - 1) as ⟨i6, hi6, _⟩
    step with shr_spec 32 as ⟨i7, hi7⟩
    have b : i6.val ≤ (2 ^ 32 - 1) * q := by rw [hi6, hi5]; exact Nat.mul_le_mul_right _ (by omega)
    have lo : i6.val % 2 ^ 32 = t.val % 2 ^ 32 := by
      rw [hi6, hm, hi2, hi, hi1, hi5]; exact redc_low h.qi_eq
    step as ⟨r, hr, _⟩
    refine ⟨by omega, ?_⟩
    have : ((r.val * 2 ^ 32 : ℕ) : ZMod q) = (t.val : ℕ) :=
      cast_of_eq (k := m.val) (l := 2 ^ 32) (by rw [← hi5, ← hi6, hi5]; omega)
    exact_mod_cast this
  · rename_i hs
    have hs : ¬ q < 2 ^ 32 := fun e => hs (h.small.2 e)
    have hc := h.c_eq
    have e : q = z.c.val * 2 ^ 32 + 1 := by have := h.ok; unfold QOk at this; omega
    step with shr_spec 32 as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    step with m32_spec as ⟨i2, hi2⟩
    step with m32_spec as ⟨i3, hi3⟩
    have hi3 : i3.val = z.c.val := by omega
    step with mul_spec' i2 i3 (2 ^ 32 - 1) (2 ^ 32 - 1) as ⟨i4, hi4, _⟩
    have b : i4.val ≤ (2 ^ 32 - 1) * z.c.val := by rw [hi4, hi3]; exact Nat.mul_le_mul_right _ (by omega)
    step as ⟨r, hr, _⟩
    refine ⟨by omega, ?_⟩
    have e2 : i2.val * q = i4.val * 2 ^ 32 + i2.val := by rw [hi4, hi3, e]; ring
    have : ((r.val * 2 ^ 32 : ℕ) : ZMod q) = (t.val : ℕ) :=
      cast_of_eq (k := i2.val) (l := 2 ^ 32) (by omega)
    exact_mod_cast this

@[step]
theorem mul_lazy_spec (h : Zq.WF z q) {t : zq.Tw} {w : ZMod q} (ht : Tw.Rep q t w) (x : U64)
    (hx : x.val < 2 ^ 53) :
    z.mul_lazy t x ⦃ r => r.val < 2 * q ∧ (r.val : ZMod q) = w * x.val ⦄ := by
  unfold zq.Zq.mul_lazy sylvanite_ct.wasm_barrier64
  simp only [bind_tc_ok]
  have := h.lt; have := h.gt; have := u64_max; have := ht.a_lt; have := ht.b_lt
  step with m26_spec as ⟨x0, h0⟩
  step with shr_spec 26 as ⟨i, hi⟩
  step with m32_spec as ⟨x1, h1⟩
  step with m32_spec as ⟨al, hal⟩
  step with mul_spec' x0 al (2 ^ 26 - 1) (2 ^ 32 - 1) as ⟨p0, hp0, _⟩
  step with m32_spec as ⟨bl, hbl⟩
  step with mul_spec' x1 bl (2 ^ 27 - 1) (2 ^ 32 - 1) as ⟨p1, hp1, _⟩
  step as ⟨lo, hlo⟩
  have ex : (x.val : ZMod q) = x0.val + x1.val * 2 ^ 26 := by
    rw [show x.val = x0.val + x1.val * 2 ^ 26 by omega]; push_cast; ring
  have ea := ht.a_eq
  have eb := ht.b_eq
  split
  · rename_i hs
    have hs := h.small.1 hs
    step with redc_spec h as ⟨r, hr, hr'⟩
    have b0 : p0.val ≤ 2 ^ 26 * q := hp0 ▸ Nat.mul_le_mul (by omega) (by omega)
    have b1 : p1.val ≤ 2 ^ 27 * q := hp1 ▸ Nat.mul_le_mul (by omega) (by omega)
    refine ⟨by omega, h.ok.cancel 32 ?_⟩
    rw [hr', hlo, hp0, hp1, show al.val = t.a.val by omega, show bl.val = t.b.val by omega]
    push_cast; rw [ea, eb, ex]; ring
  · rename_i hs
    have hs : ¬ q < 2 ^ 32 := fun e => hs (h.small.2 e)
    have e : q % 2 ^ 32 = 1 := by have := h.ok; unfold QOk at this; omega
    step with redc_spec h as ⟨r, hr, hr'⟩
    step with shr_spec 32 as ⟨ah, hah⟩
    step with mul_spec' x0 ah (2 ^ 26 - 1) (2 ^ 16) as ⟨p2, hp2, _⟩
    step as ⟨s, hs⟩
    step with shr_spec 32 as ⟨bh, hbh⟩
    step with mul_spec' x1 bh (2 ^ 27 - 1) (2 ^ 16) as ⟨p3, hp3, _⟩
    step as ⟨u, hu⟩
    have b2 : p2.val ≤ 2 ^ 26 * (q / 2 ^ 32) := hp2 ▸ Nat.mul_le_mul (by omega) (by omega)
    have b3 : p3.val ≤ 2 ^ 27 * (q / 2 ^ 32) := hp3 ▸ Nat.mul_le_mul (by omega) (by omega)
    refine ⟨by omega, h.ok.cancel 32 ?_⟩
    rw [show t.a.val = al.val + ah.val * 2 ^ 32 by omega] at ea
    rw [show t.b.val = bl.val + bh.val * 2 ^ 32 by omega] at eb
    rw [hlo, hp0, hp1] at hr'
    rw [hu, hs, hp2, hp3, ex]
    push_cast at *
    linear_combination hr' + x0.val * ea + x1.val * eb

@[step]
theorem mul_tw_spec (h : Zq.WF z q) {t : zq.Tw} {w : ZMod q} (ht : Tw.Rep q t w) (x : U64)
    (hx : x.val < 2 ^ 53) :
    z.mul_tw t x ⦃ r => r.val < q ∧ (r.val : ZMod q) = w * x.val ⦄ := by
  unfold zq.Zq.mul_tw
  step with mul_lazy_spec h ht as ⟨i, h1, h2⟩
  step with csub_spec h as ⟨r, h3, h4⟩
  exact ⟨h3, h4.trans h2⟩

@[step]
theorem tw_spec (h : Zq.WF z q) (w : U64) (hw : w.val < 2 ^ 53) :
    z.tw w ⦃ t => Tw.Rep q t w.val ⦄ := by
  unfold zq.Zq.tw
  step with mul_tw_spec h h.t32 as ⟨a, h1, h2⟩
  step with mul_tw_spec h h.t58 as ⟨b, h3, h4⟩
  exact ⟨h1, h3, by rw [h2, mul_comm], by rw [h4, mul_comm]⟩

@[step]
theorem reduce_spec (h : Zq.WF z q) (x : U64) :
    z.reduce x ⦃ r => r.val < q ∧ (r.val : ZMod q) = x.val ⦄ := by
  unfold zq.Zq.reduce
  have := h.lt; have := u64_lt x
  step with redc_spec h as ⟨a, h1, h2⟩
  step with mul_tw_spec h h.t32 as ⟨b, h3, h4⟩
  exact ⟨h3, by rw [h4, ← h2, mul_comm]⟩

theorem trim_nat {q x s : ℕ} (h1 : 2 ^ 7 * s ≤ q) (h2 : q < 2 ^ 8 * s) (hx : x < 32 * q) :
    let k := x / s * (2 ^ 18 * s / q) / 2 ^ 18
    k * q ≤ x ∧ x < k * q + 2 * q ∧ x / s < 2 ^ 13 ∧ 2 ^ 18 * s / q ≤ 2 ^ 11 := by
  intro k
  have hs : 0 < s := by omega
  have hq : 0 < q := by omega
  have a1 := Nat.div_mul_le_self x s
  have a2 := Nat.lt_div_mul_add (a := x) hs
  have b1 := Nat.div_mul_le_self (2 ^ 18 * s) q
  have b2 := Nat.lt_div_mul_add (a := 2 ^ 18 * s) hq
  have a3 : x / s < 2 ^ 13 := Nat.div_lt_of_lt_mul (by omega)
  have b3 : 2 ^ 18 * s / q ≤ 2 ^ 11 := Nat.div_le_of_le_mul (by omega)
  have hk : k = x / s * (2 ^ 18 * s / q) / 2 ^ 18 := rfl
  clear_value k
  generalize x / s = a at *
  generalize 2 ^ 18 * s / q = m at *
  have k1 : k * 2 ^ 18 ≤ a * m := by omega
  have k2 : a * m < k * 2 ^ 18 + 2 ^ 18 := by omega
  refine ⟨?_, ?_, a3, b3⟩
  · have c1 := Nat.mul_le_mul_right q k1
    have c2 := Nat.mul_le_mul_left a b1
    nlinarith
  · have c1 := Nat.mul_le_mul_right q k2.le
    have c2 := Nat.mul_le_mul_left a b2.le
    have c3 := Nat.mul_le_mul_right q a3.le
    nlinarith

@[step]
theorem trim_spec (h : Zq.WF z q) (x : U64) (hx : x.val < 32 * q) :
    z.trim x ⦃ r => r.val < 2 * q ∧ (r.val : ZMod q) = x.val ⦄ := by
  unfold zq.Zq.trim
  have := h.lt; have := h.gt; have := u64_max; have hq := h.q_eq
  have hb1 : 27 < z.bits.val := (Nat.pow_lt_pow_iff_right (a := 2) (by omega)).1 (h.gt.trans h.bits_hi)
  have hb2 : z.bits.val - 1 < 48 := (Nat.pow_lt_pow_iff_right (a := 2) (by omega)).1 (h.bits_lo.trans_lt h.lt)
  obtain ⟨n, hn⟩ : ∃ n, z.bits.val = n + 8 := ⟨z.bits.val - 8, by omega⟩
  have l1 := h.bits_lo; have l2 := h.bits_hi; have l3 := h.mu_eq
  rw [hn] at l1 l2 l3
  rw [show n + 8 - 1 = 7 + n by omega, pow_add] at l1
  rw [add_comm, pow_add] at l2
  rw [show n + 8 + 10 = 18 + n by omega, pow_add] at l3
  obtain ⟨k1, k2, k3, k4⟩ := trim_nat l1 l2 hx
  step as ⟨i, hi, _⟩
  step as ⟨i1, hi1⟩
  rw [Nat.shiftRight_eq_div_pow, show i.val = n by omega] at hi1
  rw [← hi1, ← l3] at k1 k2
  rw [← hi1] at k3
  rw [← l3] at k4
  step with m32_spec as ⟨i2, hi2⟩
  step with m32_spec as ⟨i3, hi3⟩
  step with mul_spec' i2 i3 (2 ^ 13) (2 ^ 11) as ⟨i4, hi4, _⟩
  step with shr_spec 18 as ⟨i5, hi5⟩
  step with m32_spec as ⟨k, hk⟩
  rw [show i1.val = i2.val by omega, show z.mu.val = i3.val by omega, ← hi4,
    show i4.val / 2 ^ 18 = k.val by omega] at k1 k2
  split
  · rename_i hs
    have hs := h.small.1 hs
    step with m32_spec as ⟨i6, hi6⟩
    step with mul_spec' k i6 (2 ^ 6) (2 ^ 32) as ⟨i7, hi7, _⟩
    rw [show i6.val = q by omega] at hi7
    step as ⟨r, hr, _⟩
    exact ⟨by omega, cast_of_eq (k := k.val) (l := 0) (by omega)⟩
  · rename_i hs
    have hs : ¬ q < 2 ^ 32 := fun e => hs (h.small.2 e)
    have e : q % 2 ^ 32 = 1 := by have := h.ok; unfold QOk at this; omega
    have : k.val * 1 ≤ k.val * q := Nat.mul_le_mul_left _ (by omega)
    step as ⟨i6, hi6, _⟩
    step with shr_spec 16 as ⟨i7, hi7⟩
    step with m32_spec as ⟨i8, hi8⟩
    step with mul_spec' k i8 (2 ^ 6) (2 ^ 32) as ⟨i9, hi9, _⟩
    step as ⟨i10, hi10⟩
    have e10 : i10.val = i9.val * 2 ^ 16 := by
      rw [hi10, Nat.shiftLeft_eq, Nat.mod_eq_of_lt]; simp [U64.size, U64.numBits]; omega
    have : k.val * q = i9.val * 2 ^ 16 + k.val := by
      rw [hi9, show q = i8.val * 2 ^ 16 + 1 by omega]; ring
    step as ⟨r, hr, _⟩
    exact ⟨by omega, cast_of_eq (k := k.val) (l := 0) (by omega)⟩

end Sylvanite.Impl
