import NistP.Field.FmaDefs
import NistP.Field.Defs
import Mathlib.Data.Rat.Floor
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic

/-!
# Exact integer products in double precision

A fused multiply-add rounds `a b + c` once. With a suitable constant `c` two of them split a
product of integers into a high and a low part without error. The idea goes back to the
error-free transformations of Dekker and Veltkamp; for multiprecision arithmetic see
J. van der Hoeven, G. Lecerf, *Faster FFTs in medium precision* (ARITH 2015),
N. Emmart, F. Zheng, C. Weems, *Faster modular exponentiation using double precision floating
point arithmetic on the GPU* (ARITH 2018), and D. J. Bernstein's floating-point Curve25519 and
Poly1305 code for the rounding by a large constant.

The model: numbers are rationals, `Rep` are those with a significand of 53 bits, and a rounding is
*any* function with the properties `Faithful` (meant for all IEEE modes; shown below for two) or
`Nearest` (ties broken in any way). The exponent is not limited. Binary64 to nearest even agrees with `rne`
wherever the exact result is 0 or between `2^-1022` and `2^1023` in size (`NistP.Field.Binary64`), and the splits of
products and the whole products for P-521 on integer limbs round nothing but multiples of `1/2` up to `2^105` in size
(`NistP.Field.FmaRange`). The method scales
its values by powers of two.
-/
namespace NistP.Limbs

/-- `x` has a significand of at most 53 bits. -/
def Rep (x : ℚ) : Prop := ∃ m e : ℤ, |m| ≤ 2 ^ 53 ∧ x = m * 2 ^ e

/-- `x` is an integer multiple of `2^g`. -/
def Grid (g : ℤ) (x : ℚ) : Prop := ∃ k : ℤ, x = k * 2 ^ g

/-- The result is representable and rounding never passes a representable number, as in the rounding
modes of IEEE 754. -/
structure Faithful (rnd : ℚ → ℚ) : Prop where
  rep : ∀ x, Rep (rnd x)
  le : ∀ x y, Rep y → x ≤ y → rnd x ≤ y
  ge : ∀ x y, Rep y → y ≤ x → y ≤ rnd x

/-- The result is a representable number nearest to the argument; nothing is said of ties. -/
structure Nearest (rnd : ℚ → ℚ) : Prop where
  rep : ∀ x, Rep (rnd x)
  near : ∀ x y, Rep y → |rnd x - x| ≤ |y - x|

theorem Nearest.faithful {rnd : ℚ → ℚ} (h : Nearest rnd) : Faithful rnd where
  rep := h.rep
  le x y hy hxy := by
    have := h.near x y hy
    rw [abs_of_nonneg (sub_nonneg.2 hxy)] at this
    have := (abs_le.1 this).2; linarith
  ge x y hy hxy := by
    have := h.near x y hy
    rw [abs_of_nonpos (sub_nonpos.2 hxy)] at this
    have := (abs_le.1 this).1; linarith

theorem two_zpow_pos (g : ℤ) : (0 : ℚ) < 2 ^ g := zpow_pos (by norm_num) g

namespace Grid
variable {f g : ℤ} {x y : ℚ}

theorem add (hx : Grid g x) (hy : Grid g y) : Grid g (x + y) := by
  obtain ⟨k, rfl⟩ := hx; obtain ⟨l, rfl⟩ := hy; exact ⟨k + l, by push_cast; ring⟩
theorem neg (hx : Grid g x) : Grid g (-x) := by
  obtain ⟨k, rfl⟩ := hx; exact ⟨-k, by push_cast; ring⟩
theorem sub (hx : Grid g x) (hy : Grid g y) : Grid g (x - y) := by
  rw [sub_eq_add_neg]; exact hx.add hy.neg
theorem zero (g : ℤ) : Grid g 0 := ⟨0, by simp⟩
theorem mono (h : f ≤ g) (hx : Grid g x) : Grid f x := by
  obtain ⟨k, rfl⟩ := hx
  obtain ⟨n, rfl⟩ := Int.le.dest h
  exact ⟨k * 2 ^ n, by rw [zpow_add₀ (by norm_num)]; push_cast; simp; ring⟩
theorem int (k : ℤ) : Grid 0 (k : ℚ) := ⟨k, by simp⟩
theorem mul (hx : Grid f x) (hy : Grid g y) : Grid (f + g) (x * y) := by
  obtain ⟨k, rfl⟩ := hx; obtain ⟨l, rfl⟩ := hy
  exact ⟨k * l, by rw [zpow_add₀ (by norm_num)]; push_cast; ring⟩

/-- A multiple of `2^g` up to `2^(53+g)` in size is representable. -/
theorem rep (hx : Grid g x) (h : |x| ≤ 2 ^ 53 * 2 ^ g) : Rep x := by
  obtain ⟨k, rfl⟩ := hx
  refine ⟨k, g, ?_, rfl⟩
  rw [abs_mul, abs_of_pos (two_zpow_pos g)] at h
  exact_mod_cast le_of_mul_le_mul_right h (two_zpow_pos g)
end Grid

/-- A representable number of size at least `2^(52+g)` is a multiple of `2^g`. -/
theorem Rep.grid {g : ℤ} {x : ℚ} (hx : Rep x) (h : 2 ^ 52 * 2 ^ g ≤ |x|) : Grid g x := by
  obtain ⟨m, e, hm, rfl⟩ := hx
  rcases le_or_gt g e with hge | hge
  · exact Grid.mono hge ⟨m, rfl⟩
  · have h1 : (2 : ℚ) ^ e * 2 ≤ 2 ^ g := by
      rw [← zpow_add_one₀ (by norm_num)]; exact zpow_le_zpow_right₀ (by norm_num) hge
    have hm' : |(m : ℚ)| ≤ 2 ^ 53 := by exact_mod_cast hm
    have h2 : |(m : ℚ) * 2 ^ e| ≤ 2 ^ 52 * 2 ^ g := by
      rw [abs_mul, abs_of_pos (two_zpow_pos e)]; nlinarith [two_zpow_pos e]
    rcases (abs_eq (by have := two_zpow_pos g; positivity)).1 (le_antisymm h2 h) with h3 | h3
    · exact ⟨2 ^ 52, by rw [h3]; norm_num⟩
    · exact ⟨-2 ^ 52, by rw [h3]; norm_num⟩

theorem rep_two52 (g : ℤ) : Rep (2 ^ 52 * 2 ^ g) := ⟨2 ^ 52, g, by norm_num, by norm_num⟩
theorem rep_two53 (g : ℤ) : Rep (2 ^ 53 * 2 ^ g) := ⟨2 ^ 53, g, by norm_num, by norm_num⟩

theorem floor_ceil_rep {g : ℤ} {x : ℚ} (h : |x| ≤ 2 ^ 53 * 2 ^ g) :
    ∃ a : ℚ, Rep a ∧ a ≤ x ∧ x < a + 2 ^ g ∧ (x = a ∨ Rep (a + 2 ^ g)) := by
  have hu := two_zpow_pos g
  set u : ℚ := 2 ^ g with hu'
  obtain ⟨h1, h2⟩ := abs_le.1 h
  have a1 : ((-2 ^ 53 : ℤ) : ℚ) ≤ x / u := by rw [le_div_iff₀ hu]; push_cast; linarith
  have a2 : x / u ≤ ((2 ^ 53 : ℤ) : ℚ) := by rw [div_le_iff₀ hu]; push_cast; linarith
  have b1 : -2 ^ 53 ≤ ⌊x / u⌋ := Int.le_floor.2 a1
  have b2 : ⌊x / u⌋ ≤ 2 ^ 53 := by exact_mod_cast (Int.floor_le (x / u)).trans a2
  have c1 : ⌊x / u⌋ * u ≤ x := (le_div_iff₀ hu).1 (Int.floor_le _)
  have c2 : x < (⌊x / u⌋ + 1) * u := (div_lt_iff₀ hu).1 (Int.lt_floor_add_one _)
  refine ⟨⌊x / u⌋ * u, ⟨_, g, abs_le.2 ⟨b1, b2⟩, rfl⟩, c1, by linarith, ?_⟩
  rcases b2.eq_or_lt with e | e
  · left; rw [e] at c1 ⊢; push_cast at c1 ⊢; linarith
  · right; exact ⟨⌊x / u⌋ + 1, g, abs_le.2 ⟨by omega, by omega⟩, by push_cast; ring⟩

namespace Faithful
variable {rnd : ℚ → ℚ} (hr : Faithful rnd) {f g : ℤ} {x : ℚ}
include hr

theorem exact (h : Rep x) : rnd x = x := le_antisymm (hr.le x x h le_rfl) (hr.ge x x h le_rfl)

theorem exact_grid (hx : Grid g x) (h : |x| ≤ 2 ^ 53 * 2 ^ g) : rnd x = x := hr.exact (hx.rep h)

theorem grid (h : 2 ^ 52 * 2 ^ g ≤ x) : Grid g (rnd x) :=
  (hr.rep x).grid ((hr.ge x _ (rep_two52 g) h).trans (le_abs_self _))

theorem err (h : |x| ≤ 2 ^ 53 * 2 ^ g) : |rnd x - x| < 2 ^ g := by
  obtain ⟨a, ha, h1, h2, h3⟩ := floor_ceil_rep h
  have := hr.ge x a ha h1
  rcases h3 with rfl | h3
  · rw [hr.exact ha]; simpa using two_zpow_pos g
  · have h4 := hr.le x _ h3 h2.le
    rcases h1.eq_or_lt with rfl | h1
    · rw [hr.exact ha]; simpa using two_zpow_pos g
    · rw [abs_lt]; constructor <;> linarith
end Faithful

theorem Nearest.err {rnd : ℚ → ℚ} (hr : Nearest rnd) {g : ℤ} {x : ℚ} (h : |x| ≤ 2 ^ 53 * 2 ^ g) :
    |rnd x - x| ≤ 2 ^ g / 2 := by
  obtain ⟨a, ha, h1, h2, h3⟩ := floor_ceil_rep h
  have e1 := hr.near x a ha
  rw [abs_of_nonpos (sub_nonpos.2 h1)] at e1
  rcases h3 with rfl | h3
  · have := two_zpow_pos g; linarith
  · have e2 := hr.near x _ h3
    rw [abs_of_nonneg (sub_nonneg.2 h2.le)] at e2; linarith

/-! ## The model is inhabited -/

/-- In the binade of `x` a nearest multiple of the unit is a nearest representable number. -/
theorem nearest_of_binade {g : ℤ} {x : ℚ} {k : ℤ} (h1 : 2 ^ 52 * 2 ^ g ≤ |x|)
    (hk : ∀ j : ℤ, |k * 2 ^ g - x| ≤ |j * 2 ^ g - x|) {y : ℚ} (hy : Rep y) :
    |k * 2 ^ g - x| ≤ |y - x| := by
  by_cases h : 2 ^ 52 * 2 ^ g ≤ |y|
  · obtain ⟨j, rfl⟩ := hy.grid h; exact hk j
  · obtain ⟨y1, y2⟩ := abs_lt.1 (not_le.1 h)
    rcases le_abs.1 h1 with h1 | h1
    · refine (hk (2 ^ 52)).trans ?_
      push_cast
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
    · refine (hk (-2 ^ 52)).trans ?_
      push_cast
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith

theorem roundEven_err (y : ℚ) : |(roundEven y : ℚ) - y| ≤ 1 / 2 := by
  have h1 : ((y.floor : ℤ) : ℚ) ≤ y := Int.floor_le y
  have h2 : y < (y.floor : ℤ) + 1 := Int.lt_floor_add_one y
  unfold roundEven
  simp only
  split_ifs <;> rw [abs_le] <;> constructor <;> push_cast <;> linarith

theorem roundEven_near (y : ℚ) (j : ℤ) : |(roundEven y : ℚ) - y| ≤ |(j : ℚ) - y| := by
  have h := roundEven_err y
  by_cases e : j = roundEven y
  · rw [e]
  · have : (1 : ℚ) ≤ |(j : ℚ) - roundEven y| := by
      exact_mod_cast Int.one_le_abs (sub_ne_zero.2 e)
    have t := abs_sub_le (j : ℚ) y (roundEven y)
    rw [abs_sub_comm y] at t; linarith

theorem ilog2_spec {x : ℚ} (hx : x ≠ 0) : 2 ^ ilog2 x ≤ |x| ∧ |x| < 2 ^ (ilog2 x + 1) := by
  have hn : x.num.natAbs ≠ 0 := by simpa using hx
  have hd : (0 : ℚ) < x.den := by exact_mod_cast x.den_pos
  have e : |x| = (x.num.natAbs : ℚ) / x.den := by
    conv_lhs => rw [← Rat.num_div_den x]
    rw [abs_div, abs_of_pos hd]; simp
  have n1 : (2 : ℚ) ^ x.num.natAbs.log2 ≤ x.num.natAbs := by exact_mod_cast Nat.log2_self_le hn
  have n2 : (x.num.natAbs : ℚ) < 2 ^ (x.num.natAbs.log2 + 1) := by exact_mod_cast Nat.lt_log2_self
  have d1 : (2 : ℚ) ^ x.den.log2 ≤ x.den := by exact_mod_cast Nat.log2_self_le x.den_nz
  have d2 : (x.den : ℚ) < 2 ^ (x.den.log2 + 1) := by exact_mod_cast Nat.lt_log2_self
  rw [e, le_div_iff₀ hd, div_lt_iff₀ hd]
  unfold ilog2
  simp only
  generalize x.num.natAbs.log2 = a at *
  generalize x.den.log2 = b at *
  have z : (2 : ℚ) ^ ((a : ℤ) - b) * 2 ^ b = 2 ^ a := by
    rw [zpow_sub₀ (by norm_num)]; simp
  have zp := two_zpow_pos ((a : ℤ) - b)
  split_ifs with h
  · refine ⟨h, ?_⟩
    rw [zpow_add_one₀ (by norm_num)]; rw [pow_succ] at n2; nlinarith
  · refine ⟨?_, by rw [sub_add_cancel]; exact not_le.1 h⟩
    rw [zpow_sub_one₀ (by norm_num)]; rw [pow_succ] at d2; nlinarith

/-- STATUS: the executable round-to-nearest-even at 53 bits is `Nearest` (hence `Faithful`), so
these hypotheses can be met. -/
theorem rne_nearest : Nearest rne := by
  have key : ∀ x : ℚ, x ≠ 0 → (2 : ℚ) ^ ilog2 x = 2 ^ 52 * 2 ^ (ilog2 x - 52) := fun x _ => by
    rw [zpow_sub₀ (by norm_num)]; field_simp
  constructor
  · intro x
    unfold rne
    split_ifs with hx
    · exact ⟨0, 0, by norm_num, by simp⟩
    · refine ⟨_, _, ?_, rfl⟩
      have hu := two_zpow_pos (ilog2 x - 52)
      have h2 := (ilog2_spec hx).2
      rw [zpow_add_one₀ (by norm_num), key x hx] at h2
      have h3 : |x / 2 ^ (ilog2 x - 52)| < 2 ^ 53 := by
        rw [abs_div, abs_of_pos hu, div_lt_iff₀ hu]; linarith
      have h4 := roundEven_err (x / 2 ^ (ilog2 x - 52))
      generalize x / 2 ^ (ilog2 x - 52) = y at *
      have : |(roundEven y : ℚ)| < 2 ^ 53 + 1 := by
        have := abs_sub_abs_le_abs_sub (roundEven y : ℚ) y; linarith
      have : |roundEven y| < 2 ^ 53 + 1 := by exact_mod_cast this
      omega
  · intro x y hy
    unfold rne
    split_ifs with hx
    · subst hx; simp
    · have hu := two_zpow_pos (ilog2 x - 52)
      refine nearest_of_binade (by rw [← key x hx]; exact (ilog2_spec hx).1) (fun j => ?_) hy
      have := mul_le_mul_of_nonneg_right (roundEven_near (x / 2 ^ (ilog2 x - 52)) j) hu.le
      rwa [← abs_of_pos hu, ← abs_mul, ← abs_mul, abs_of_pos hu, sub_mul, sub_mul,
        div_mul_cancel₀ _ hu.ne'] at this

theorem truncPos_spec {x : ℚ} (hx : 0 ≤ x) :
    Rep (truncPos x) ∧ truncPos x ≤ x ∧ ∀ y, Rep y → y ≤ x → y ≤ truncPos x := by
  rcases hx.eq_or_lt with rfl | hx
  · have : truncPos 0 = 0 := by decide +kernel
    rw [this]; exact ⟨⟨0, 0, by norm_num, by simp⟩, le_rfl, fun y _ h => h⟩
  obtain ⟨h1, h2⟩ := ilog2_spec hx.ne'
  have key : (2 : ℚ) ^ ilog2 x = 2 ^ 52 * 2 ^ (ilog2 x - 52) := by
    rw [zpow_sub₀ (by norm_num)]; field_simp
  rw [zpow_add_one₀ (by norm_num), key] at h2
  rw [key] at h1
  rw [abs_of_pos hx] at h1 h2
  have e : truncPos x = ⌊x / 2 ^ (ilog2 x - 52)⌋ * 2 ^ (ilog2 x - 52) := rfl
  rw [e]
  generalize ilog2 x - 52 = g at *
  have hu := two_zpow_pos g
  have up : ∀ j : ℤ, j * 2 ^ g ≤ x → j ≤ ⌊x / 2 ^ g⌋ := fun j h =>
    Int.le_floor.2 ((le_div_iff₀ hu).2 h)
  have c1 : ⌊x / 2 ^ g⌋ * 2 ^ g ≤ x := (le_div_iff₀ hu).1 (Int.floor_le _)
  have a1 := up (2 ^ 52) (by push_cast; linarith)
  have a2 : ⌊x / 2 ^ g⌋ ≤ 2 ^ 53 := by
    have : (⌊x / 2 ^ g⌋ : ℚ) ≤ 2 ^ 53 := le_of_mul_le_mul_right (by linarith) hu
    exact_mod_cast this
  refine ⟨⟨_, g, abs_le.2 ⟨by omega, a2⟩, rfl⟩, c1, fun y hy h => ?_⟩
  by_cases hb : 2 ^ 52 * 2 ^ g ≤ |y|
  · obtain ⟨j, rfl⟩ := hy.grid hb
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast up j h) hu.le
  · have : ((2 : ℚ) ^ 52) * 2 ^ g ≤ ⌊x / 2 ^ g⌋ * 2 ^ g :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast a1) hu.le
    linarith [(abs_lt.1 (not_le.1 hb)).2]

theorem Rep.neg {x : ℚ} (h : Rep x) : Rep (-x) := by
  obtain ⟨m, e, hm, rfl⟩ := h
  exact ⟨-m, e, by rwa [abs_neg], by push_cast; ring⟩

/-- STATUS: the executable round-toward-zero at 53 bits is `Faithful` and never rounds a non-negative
number up: the hypotheses of `split_toward_zero` can be met. -/
theorem rtz_faithful : Faithful rtz ∧ ∀ x, 0 ≤ x → rtz x ≤ x := by
  refine ⟨⟨fun x => ?_, fun x y hy h => ?_, fun x y hy h => ?_⟩, fun x hx => ?_⟩ <;> unfold rtz <;>
    split_ifs with h0
  · exact (truncPos_spec (by linarith)).1.neg
  · exact (truncPos_spec (not_lt.1 h0)).1
  · linarith [(truncPos_spec (x := -x) (by linarith)).2.2 (-y) hy.neg (by linarith)]
  · linarith [(truncPos_spec (not_lt.1 h0)).2.1]
  · linarith [(truncPos_spec (x := -x) (by linarith)).2.1]
  · exact (truncPos_spec (not_lt.1 h0)).2.2 y hy h
  · linarith
  · exact (truncPos_spec hx).2.1

example : rtz (2 ^ 53 + 3) = 2 ^ 53 + 2 ∧ rtz (-(2 ^ 53 + 3)) = -(2 ^ 53 + 2) ∧
    rne (2 ^ 53 + 3) = 2 ^ 53 + 4 := by decide +kernel

/-! ## Splitting a product -/

section Split
variable {rnd : ℚ → ℚ} {f g : ℤ}

theorem fmaLink_spec (hr : Faithful rnd) (hfg : f ≤ g) {H L P ε : ℚ} (hH : Grid g H) (hL : Grid f L)
    (hP : Grid f P) (hlo : 2 ^ 52 * 2 ^ g ≤ P + H) (he : |rnd (P + H) - (P + H)| ≤ ε)
    (h1 : |P| + ε ≤ 2 ^ 53 * 2 ^ g) (h2 : |L| + ε ≤ 2 ^ 53 * 2 ^ f) :
    fmaLink rnd (H, L) P = (rnd (P + H), L + (P + H - rnd (P + H))) ∧ Grid g (rnd (P + H)) := by
  have gH := hr.grid hlo
  obtain ⟨e1, e2⟩ := abs_le.1 he
  have s : rnd (H - rnd (P + H)) = H - rnd (P + H) :=
    hr.exact_grid (hH.sub gH) (abs_le.2 ⟨by linarith [le_abs_self P], by linarith [neg_abs_le P]⟩)
  have gl : Grid f (P + (H - rnd (P + H))) := hP.add ((hH.sub gH).mono hfg)
  have l : rnd (P + (H - rnd (P + H))) = P + (H - rnd (P + H)) :=
    hr.exact_grid gl (abs_le.2 ⟨by linarith [abs_nonneg L], by linarith [abs_nonneg L]⟩)
  have a : rnd (L + (P + (H - rnd (P + H)))) = L + (P + (H - rnd (P + H))) :=
    hr.exact_grid (hL.add gl) (abs_le.2 ⟨by linarith [neg_abs_le L], by linarith [le_abs_self L]⟩)
  refine ⟨?_, gH⟩
  simp only [fmaLink, s, l, a]; congr 1; ring

/-- STATUS: a chain of fused multiply-adds sums a column of products without error. The high part
starts at a multiple `H` of `2^g` and, with a margin of `ε` (the largest rounding error up to size
`T`) for each link, all partial sums stay between `2^(52+g)` and `T`; each product has
`|P| + ε ≤ 2^(53+g)`; the products and the low part are multiples of `2^f` and the low part has room for `ε` a link. Then the result `(H', L')` has
`H' + L' = H + L + ∑ P` exactly, `H'` is a multiple of `2^g`, and `L'` is within `n ε` of `L`.
Any rounding mode. -/
theorem fmaChain_spec (hr : Faithful rnd) (hfg : f ≤ g) {T ε : ℚ}
    (herr : ∀ x, |x| ≤ T → |rnd x - x| ≤ ε) (Ps : List ℚ) {H L : ℚ} (hH : Grid g H) (hL : Grid f L)
    (hP : ∀ P ∈ Ps, Grid f P ∧ |P| + ε ≤ 2 ^ 53 * 2 ^ g)
    (hpre : ∀ k : ℕ, k < Ps.length → 2 ^ 52 * 2 ^ g + k * ε ≤ H + (Ps.take (k + 1)).sum ∧
      H + (Ps.take (k + 1)).sum + k * ε ≤ T)
    (hroom : |L| + Ps.length * ε ≤ 2 ^ 53 * 2 ^ f) :
    let r := fmaChain rnd H L Ps
    r.1 + r.2 = H + L + Ps.sum ∧ Grid g r.1 ∧ Grid f r.2 ∧ |r.2 - L| ≤ Ps.length * ε := by
  induction Ps generalizing H L with
  | nil => simp [fmaChain, hH, hL]
  | cons P Ps ih =>
    obtain ⟨p1, p2⟩ := hP P List.mem_cons_self
    obtain ⟨q1, q2⟩ := hpre 0 (by simp)
    simp only [List.take_succ_cons, List.take_zero, List.sum_cons, List.sum_nil, Nat.cast_zero,
      zero_mul, add_zero] at q1 q2
    have hu := two_zpow_pos g
    have he : |rnd (P + H) - (P + H)| ≤ ε :=
      herr _ (by rw [abs_of_nonneg (by linarith)]; linarith)
    have ε0 : 0 ≤ ε := (abs_nonneg _).trans he
    have n0 : (0 : ℚ) ≤ Ps.length * ε := by positivity
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at hroom ⊢
    obtain ⟨e, gH⟩ := fmaLink_spec hr hfg hH hL p1 (by linarith) he p2 (by linarith)
    obtain ⟨e1, e2⟩ := abs_le.1 he
    have := ih (H := rnd (P + H)) (L := L + (P + H - rnd (P + H))) gH
      (hL.add ((p1.add (hH.mono hfg)).sub (gH.mono hfg)))
      (fun Q hQ => hP Q (List.mem_cons_of_mem _ hQ))
      (fun k hk => by
        have := hpre (k + 1) (by simpa using hk)
        simp only [List.take_succ_cons, List.sum_cons, Nat.cast_add, Nat.cast_one] at this
        constructor <;> linarith [this.1, this.2])
      (by
        have : |L + (P + H - rnd (P + H))| ≤ |L| + ε :=
          abs_le.2 ⟨by linarith [neg_abs_le L], by linarith [le_abs_self L]⟩
        linarith)
    simp only [fmaChain, List.foldl_cons, e] at this ⊢
    obtain ⟨t1, t2, t3, t4⟩ := this
    obtain ⟨t5, t6⟩ := abs_le.1 t4
    refine ⟨by rw [t1, List.sum_cons]; ring, t2, t3, abs_le.2 ⟨by linarith, by linarith⟩⟩

theorem abs_sum_take_le (Ps : List ℚ) (k : ℕ) : |(Ps.take k).sum| ≤ (Ps.map (|·|)).sum := by
  induction Ps generalizing k with
  | nil => simp
  | cons P Ps ih =>
    cases k with
    | zero =>
      have := ih 0
      simp only [List.take_zero, List.sum_nil, abs_zero, List.map_cons, List.sum_cons] at this ⊢
      positivity
    | succ k =>
      simp only [List.take_succ_cons, List.sum_cons, List.map_cons]
      exact (abs_add_le _ _).trans (by linarith [ih k])

/-- STATUS: columns in round to nearest, started at `K = 1.5 · 2^(52+g)` with low part 0: `n` integer
products with `∑ |P| + n 2^(g-1) ≤ 2^(51+g)` and `n 2^(g-1) ≤ 2^53` are summed exactly, as
`(H - K) + L` with `H` a multiple of `2^g` and `L` an integer of size at most `n 2^(g-1)`.
(Limbs of 48 bits: `g = 48`, room for `2^99`; a larger `g` gives room for larger sums.) -/
theorem fmaChain_nearest (hr : Nearest rnd) (hg : 0 ≤ g) (Ps : List ℚ) (hP : ∀ P ∈ Ps, Grid 0 P)
    (hsum : (Ps.map (|·|)).sum + Ps.length * (2 ^ g / 2) ≤ 2 ^ 51 * 2 ^ g)
    (hroom : Ps.length * ((2 : ℚ) ^ g / 2) ≤ 2 ^ 53) :
    let r := fmaChain rnd (3 * 2 ^ 51 * 2 ^ g) 0 Ps
    (r.1 - 3 * 2 ^ 51 * 2 ^ g) + r.2 = Ps.sum ∧ Grid g r.1 ∧ Grid 0 r.2 ∧
      |r.2| ≤ Ps.length * (2 ^ g / 2) := by
  have hu := two_zpow_pos g
  have := fmaChain_spec hr.faithful hg (T := 2 ^ 53 * 2 ^ g) (ε := 2 ^ g / 2)
    (fun x hx => hr.err hx) Ps (H := 3 * 2 ^ 51 * 2 ^ g) (L := 0)
    ⟨3 * 2 ^ 51, by norm_num⟩ (Grid.zero 0)
    (fun P h => ⟨hP P h, by
      have h1 : |P| ≤ (Ps.map (|·|)).sum :=
        List.single_le_sum (by simp) _ (List.mem_map_of_mem h)
      have h2 : (0 : ℚ) ≤ Ps.length * (2 ^ g / 2) := by positivity
      linarith⟩)
    (fun k hk => by
      obtain ⟨a, b⟩ := abs_le.1 (abs_sum_take_le Ps (k + 1))
      have : (k : ℚ) * (2 ^ g / 2) ≤ Ps.length * (2 ^ g / 2) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hk.le) (by positivity)
      constructor <;> linarith)
    (by simpa using hroom)
  obtain ⟨a, b, c, d⟩ := this
  exact ⟨by linarith, b, c, by simpa using d⟩

/-- STATUS: the split with both parts in one binade each. For an integer product `P = a b` and a
multiple `K` of `2^48` with `0 ≤ K ≤ 2^101 - C`, `C = 1.5 · 2^52`, and `2^100 ≤ K + P ≤ 2^101`:
`h = fma(a, b, K)`, `l = fma(a, b, (K + C) - h)` have `h + (l - C) = P + K` exactly, `h` is a
multiple of `2^48` in `[2^100, 2^101]` and `l` an integer with `|l - C| < 2^48`, in any rounding
mode. (`K = 1.5 · 2^100 + X` adds `X` to the product for free.) -/
theorem split_two_constants (hr : Faithful rnd) {P K : ℚ} (hP : Grid 0 P) (hK : Grid 48 K)
    (k0 : 0 ≤ K) (k1 : K + 3 * 2 ^ 51 ≤ 2 ^ 101) (lo : 2 ^ 100 ≤ P + K) (hi : P + K ≤ 2 ^ 101) :
    let h := rnd (P + K)
    let l := rnd (P + rnd (rnd (K + 3 * 2 ^ 51) - h))
    h + (l - 3 * 2 ^ 51) = P + K ∧ Grid 48 h ∧ 2 ^ 100 ≤ h ∧ h ≤ 2 ^ 101 ∧
      Grid 0 l ∧ |l - 3 * 2 ^ 51| < 2 ^ 48 := by
  intro h l
  have gh : Grid 48 h := hr.grid (by norm_num at lo ⊢; exact lo)
  have h0 : 2 ^ 100 ≤ h := hr.ge _ _ (by convert rep_two52 48 using 1; norm_num) lo
  have h1 : h ≤ 2 ^ 101 := hr.le _ _ (by convert rep_two53 48 using 1; norm_num) hi
  have he : |h - (P + K)| < 2 ^ (48 : ℤ) :=
    hr.err (abs_le.2 ⟨by norm_num at lo ⊢; linarith, by norm_num at hi ⊢; exact hi⟩)
  rw [zpow_ofNat] at he
  obtain ⟨e1, e2⟩ := abs_lt.1 he
  have gC : Grid 48 (K + 3 * 2 ^ 51) := hK.add ⟨24, by norm_num⟩
  have a : rnd (K + 3 * 2 ^ 51) = K + 3 * 2 ^ 51 :=
    hr.exact_grid gC (by simp only [zpow_ofNat]; exact abs_le.2 ⟨by linarith, by linarith⟩)
  have b : rnd (K + 3 * 2 ^ 51 - h) = K + 3 * 2 ^ 51 - h :=
    hr.exact_grid (gC.sub gh) (by simp only [zpow_ofNat]; exact abs_le.2 ⟨by linarith, by linarith⟩)
  have gl : Grid 0 (P + (K + 3 * 2 ^ 51 - h)) := hP.add ((gC.sub gh).mono (by norm_num))
  have c : l = P + (K + 3 * 2 ^ 51 - h) := by
    simp only [l, a, b]
    exact hr.exact_grid gl (by simp only [zpow_zero]; exact abs_le.2 ⟨by linarith, by linarith⟩)
  refine ⟨by rw [c]; ring, gh, h0, h1, c ▸ gl, ?_⟩
  rw [c, abs_lt]; constructor <;> linarith

/-- STATUS: limbs with an offset. If the integer product `P = a b` itself lies in
`[2^(52+g), 2^(53+g) - C]`, `C = 1.5 · 2^52`, `g ≤ 51`, then `h = fma(a, b, C)`, `l = fma(-a, b, h)`
have `P = h - l` exactly, `h` a multiple of `2^g` in the closed binade and `l` an integer in
`[2^52, 2^53]` with `|l - C| < 2^g`: no subtraction between the two, in any rounding mode. -/
theorem split_offset (hr : Faithful rnd) (g0 : 0 ≤ g) (g1 : g ≤ 51) {P : ℚ} (hP : Grid 0 P)
    (lo : 2 ^ 52 * 2 ^ g ≤ P) (hi : P + 3 * 2 ^ 51 ≤ 2 ^ 53 * 2 ^ g) :
    let h := rnd (P + 3 * 2 ^ 51)
    let l := rnd (-P + h)
    P = h - l ∧ Grid g h ∧ 2 ^ 52 * 2 ^ g ≤ h ∧ h ≤ 2 ^ 53 * 2 ^ g ∧
      Grid 0 l ∧ |l - 3 * 2 ^ 51| < 2 ^ g ∧ 2 ^ 52 ≤ l ∧ l ≤ 2 ^ 53 := by
  intro h l
  have hu := two_zpow_pos g
  have u1 : (2 : ℚ) ^ g ≤ 2 ^ 51 := by
    have := zpow_le_zpow_right₀ (a := (2 : ℚ)) (by norm_num) g1
    norm_num at this ⊢; exact this
  have lo' : 2 ^ 52 * 2 ^ g ≤ P + 3 * 2 ^ 51 := by linarith
  have gh : Grid g h := hr.grid lo'
  obtain ⟨e1, e2⟩ := abs_lt.1 (hr.err (g := g) (x := P + 3 * 2 ^ 51) (abs_le.2 ⟨by linarith, hi⟩))
  have gl : Grid 0 (-P + h) := hP.neg.add (gh.mono g0)
  have c : l = -P + h :=
    hr.exact_grid gl (abs_le.2 ⟨by simp only [h, zpow_zero]; linarith, by simp only [h, zpow_zero]; linarith⟩)
  refine ⟨by rw [c]; ring, gh, hr.ge _ _ (rep_two52 g) lo', hr.le _ _ (rep_two53 g) hi, c ▸ gl,
    ?_, ?_, ?_⟩ <;> rw [c] <;> simp only [h]
  · rw [abs_lt]; constructor <;> linarith
  · linarith
  · linarith

/-- STATUS: limbs with an offset, in round to nearest: the same split also holds for `g = 52`, that is for products
in the binade of `2^104`, with `|l - C| ≤ 2^(g-1)`. -/
theorem split_offset_nearest (hr : Nearest rnd) (g0 : 0 ≤ g) (g1 : g ≤ 52) {P : ℚ} (hP : Grid 0 P)
    (lo : 2 ^ 52 * 2 ^ g ≤ P) (hi : P + 3 * 2 ^ 51 ≤ 2 ^ 53 * 2 ^ g) :
    let h := rnd (P + 3 * 2 ^ 51)
    let l := rnd (-P + h)
    P = h - l ∧ Grid g h ∧ 2 ^ 52 * 2 ^ g ≤ h ∧ h ≤ 2 ^ 53 * 2 ^ g ∧
      Grid 0 l ∧ |l - 3 * 2 ^ 51| ≤ 2 ^ g / 2 ∧ 2 ^ 52 ≤ l ∧ l ≤ 2 ^ 53 := by
  intro h l
  have hf := hr.faithful
  have hu := two_zpow_pos g
  have u1 : (2 : ℚ) ^ g / 2 ≤ 2 ^ 51 := by
    have := zpow_le_zpow_right₀ (a := (2 : ℚ)) (by norm_num) g1
    rw [div_le_iff₀ (by norm_num)]
    norm_num at this ⊢; exact this
  have lo' : 2 ^ 52 * 2 ^ g ≤ P + 3 * 2 ^ 51 := by linarith
  have gh : Grid g h := hf.grid lo'
  obtain ⟨e1, e2⟩ := abs_le.1 (hr.err (g := g) (x := P + 3 * 2 ^ 51) (abs_le.2 ⟨by linarith, hi⟩))
  generalize (2 : ℚ) ^ g / 2 = ε at *
  have gl : Grid 0 (-P + h) := hP.neg.add (gh.mono g0)
  have c : l = -P + h :=
    hf.exact_grid gl (abs_le.2 ⟨by simp only [h, zpow_zero]; linarith, by simp only [h, zpow_zero]; linarith⟩)
  refine ⟨by rw [c]; ring, gh, hf.ge _ _ (rep_two52 g) lo', hf.le _ _ (rep_two53 g) hi, c ▸ gl,
    ?_, ?_, ?_⟩ <;> rw [c] <;> simp only [h]
  · rw [abs_le]; constructor <;> linarith
  · linarith
  · linarith

/-- In the binade of `2^104` rounding toward zero lets the low part fall out of its binade. -/
example : let P : ℚ := 2 ^ 104 + 1
    rtz (-P + rtz (P + 3 * 2 ^ 51)) = 2 ^ 52 - 1 := by decide +kernel

/-- STATUS: the split in round toward zero (Emmart, Zheng, Weems): for `a, b < 2^52`,
`h = fma(a, b, 2^104)` and `l = fma(a, b, (2^104 + 2^52) - h)` are `2^104 + 2^52 hi` and `2^52 + lo`,
where `hi`, `lo` are the upper and lower 52 bits of `a b`, as the integer instructions give them. -/
theorem split_toward_zero (hr : Faithful rnd) (hz : ∀ x, 0 ≤ x → rnd x ≤ x) {a b : ℕ}
    (ha : a < 2 ^ 52) (hb : b < 2 ^ 52) :
    let h := rnd (a * b + 2 ^ 104)
    h = 2 ^ 104 + 2 ^ 52 * hi52 a b ∧
      rnd (a * b + rnd (2 ^ 104 + 2 ^ 52 - h)) = 2 ^ 52 + lo52 a b := by
  intro h
  have e : (a * b : ℚ) = 2 ^ 52 * hi52 a b + lo52 a b := by
    unfold hi52 lo52
    rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
    exact_mod_cast (Nat.div_add_mod (a * b) (2 ^ 52)).symm
  have l1 : (lo52 a b : ℚ) < 2 ^ 52 := by exact_mod_cast Nat.mod_lt _ (by norm_num)
  have h1 : hi52 a b < 2 ^ 52 := by
    unfold hi52
    rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
    exact Nat.div_lt_of_lt_mul (Nat.mul_lt_mul'' ha hb)
  have h2 : (hi52 a b : ℚ) < 2 ^ 52 := by exact_mod_cast h1
  have l0 : (0 : ℚ) ≤ lo52 a b := by positivity
  have h0 : (0 : ℚ) ≤ hi52 a b := by positivity
  have eh : h = 2 ^ 104 + 2 ^ 52 * hi52 a b := by
    have g1 : Grid 52 (2 ^ 104 + 2 ^ 52 * (hi52 a b : ℚ)) := ⟨2 ^ 52 + hi52 a b, by norm_num; ring⟩
    have ge : 2 ^ 104 + 2 ^ 52 * (hi52 a b : ℚ) ≤ h :=
      hr.ge _ _ (g1.rep (by simp only [zpow_ofNat]; exact abs_le.2 ⟨by linarith, by linarith⟩))
        (by rw [e]; linarith)
    have le : h ≤ a * b + 2 ^ 104 := hz _ (by positivity)
    obtain ⟨k, hk⟩ : Grid 52 h := hr.grid (by norm_num; positivity)
    rw [zpow_ofNat] at hk
    have k1 : ((2 ^ 52 + hi52 a b : ℤ) : ℚ) ≤ k := by push_cast; linarith
    have k2 : (k : ℚ) < ((2 ^ 52 + hi52 a b + 1 : ℤ) : ℚ) := by push_cast; linarith
    have : k = 2 ^ 52 + hi52 a b := by
      have := Int.cast_le.1 k1; have := Int.cast_lt.1 k2; omega
    rw [hk, this]; norm_num; ring
  refine ⟨eh, ?_⟩
  have s : rnd (2 ^ 104 + 2 ^ 52 - h) = 2 ^ 52 - 2 ^ 52 * hi52 a b := by
    rw [eh, show (2 ^ 104 + 2 ^ 52 - (2 ^ 104 + 2 ^ 52 * hi52 a b) : ℚ)
      = 2 ^ 52 - 2 ^ 52 * hi52 a b by ring]
    exact hr.exact_grid (g := 52) ⟨1 - hi52 a b, by norm_num; ring⟩
      (by simp only [zpow_ofNat]; exact abs_le.2 ⟨by linarith, by linarith⟩)
  rw [s, e, show (2 ^ 52 * hi52 a b + lo52 a b + (2 ^ 52 - 2 ^ 52 * hi52 a b) : ℚ)
    = 2 ^ 52 + lo52 a b by ring]
  exact hr.exact_grid (g := 0) ⟨2 ^ 52 + lo52 a b, by norm_num⟩
    (by simp only [zpow_zero]; exact abs_le.2 ⟨by linarith, by linarith⟩)

/-! ## Carries -/

/-- STATUS: the carry by a large constant. For a multiple `x` of `2^f` with `|x| ≤ 2^(51+g)`,
`f ≤ g ≤ f + 54` and `M = 1.5 · 2^(52+g)`, in round to nearest, `hi = (x + M) - M` is a multiple of
`2^g` and `lo = x - hi` is exact with `|lo| ≤ 2^(g-1)`. -/
theorem magic_carry (hr : Nearest rnd) (hfg : f ≤ g) (hgf : g ≤ f + 54) {x : ℚ} (hx : Grid f x)
    (hb : |x| ≤ 2 ^ 51 * 2 ^ g) :
    let hi := rnd (rnd (x + 3 * 2 ^ 51 * 2 ^ g) - 3 * 2 ^ 51 * 2 ^ g)
    let lo := rnd (x - hi)
    hi + lo = x ∧ Grid g hi ∧ Grid f lo ∧ |lo| ≤ 2 ^ g / 2 := by
  intro hi lo
  have hu := two_zpow_pos g
  have hf := hr.faithful
  obtain ⟨b1, b2⟩ := abs_le.1 hb
  have gt : Grid g (rnd (x + 3 * 2 ^ 51 * 2 ^ g)) := hf.grid (by linarith)
  obtain ⟨e1, e2⟩ := abs_le.1 (hr.err (g := g) (x := x + 3 * 2 ^ 51 * 2 ^ g)
    (abs_le.2 ⟨by linarith, by linarith⟩))
  have gh := gt.sub (⟨3 * 2 ^ 51, by norm_num⟩ : Grid g (3 * 2 ^ 51 * 2 ^ g))
  have a : hi = rnd (x + 3 * 2 ^ 51 * 2 ^ g) - 3 * 2 ^ 51 * 2 ^ g :=
    hf.exact_grid gh (by
      generalize rnd (x + 3 * 2 ^ 51 * 2 ^ g) = t at e1 e2 ⊢
      generalize (2 : ℚ) ^ g = u at e1 e2 b1 b2 hu ⊢
      exact abs_le.2 ⟨by linarith, by linarith⟩)
  have u : (2 : ℚ) ^ g ≤ 2 ^ 54 * 2 ^ f := by
    have := zpow_le_zpow_right₀ (a := (2 : ℚ)) (by norm_num) hgf
    rw [zpow_add₀ (by norm_num)] at this; norm_num at this ⊢; linarith
  have gl : Grid f (x - hi) := hx.sub (a ▸ gh.mono hfg)
  have bl : |x - hi| ≤ 2 ^ g / 2 := by rw [a]; exact abs_le.2 ⟨by linarith, by linarith⟩
  have c : lo = x - hi := hf.exact_grid gl (by linarith)
  exact ⟨by rw [c]; ring, a ▸ gh, c ▸ gl, c ▸ bl⟩

/-- STATUS: the carry by a reduction instruction (`vreducepd`: `x` minus a nearest multiple `k 2^g`).
For a multiple `x` of `2^f`, `f ≤ g ≤ f + 54`, `|x| ≤ 2^(52+g)`, both `r = x - k 2^g` and `x - r`
are exact. (The instruction takes `-15 ≤ g ≤ 0` only, so limbs are kept scaled; see `rne_scale`.) -/
theorem reduce_carry (hr : Faithful rnd) (hfg : f ≤ g) (hgf : g ≤ f + 54) {x : ℚ} (hx : Grid f x)
    (hb : |x| ≤ 2 ^ 52 * 2 ^ g) {k : ℤ} (hk : |x - k * 2 ^ g| ≤ 2 ^ g / 2) :
    rnd (x - k * 2 ^ g) = x - k * 2 ^ g ∧ rnd (x - rnd (x - k * 2 ^ g)) = k * 2 ^ g := by
  have hu := two_zpow_pos g
  have u : (2 : ℚ) ^ g ≤ 2 ^ 54 * 2 ^ f := by
    have := zpow_le_zpow_right₀ (a := (2 : ℚ)) (by norm_num) hgf
    rw [zpow_add₀ (by norm_num)] at this; norm_num at this ⊢; linarith
  have a : rnd (x - k * 2 ^ g) = x - k * 2 ^ g :=
    hr.exact_grid (hx.sub (Grid.mono hfg ⟨k, rfl⟩)) (by linarith)
  obtain ⟨b1, b2⟩ := abs_le.1 hb
  obtain ⟨k1, k2⟩ := abs_le.1 hk
  refine ⟨a, ?_⟩
  rw [a, sub_sub_cancel]
  exact hr.exact_grid ⟨k, rfl⟩ (abs_le.2 ⟨by linarith, by linarith⟩)

/-- Scaling by a power of two changes nothing: limbs may be kept times `2^-48`. -/
theorem Rep.scale {x : ℚ} (h : Rep x) (s : ℤ) : Rep (x * 2 ^ s) := by
  obtain ⟨m, e, hm, rfl⟩ := h
  exact ⟨m, e + s, hm, by rw [zpow_add₀ (by norm_num)]; ring⟩

/-- A rounding seen through a scaling by `2^s` is again a rounding of the model. -/
theorem Nearest.scale (hr : Nearest rnd) (s : ℤ) : Nearest fun x => rnd (x * 2 ^ s) * 2 ^ (-s) where
  rep x := (hr.rep _).scale _
  near x y hy := by
    have hu := two_zpow_pos (-s)
    have := mul_le_mul_of_nonneg_right (hr.near (x * 2 ^ s) _ (hy.scale s)) hu.le
    have z : (2 : ℚ) ^ s * 2 ^ (-s) = 1 := by rw [← zpow_add₀ (by norm_num)]; simp
    have a : ∀ v : ℚ, |v| * 2 ^ (-s) = |v * 2 ^ (-s)| := fun v => by rw [abs_mul, abs_of_pos hu]
    rwa [a, a, sub_mul, sub_mul, mul_assoc, mul_assoc, z, mul_one, mul_one] at this

end Split

theorem ilog2_scale {x : ℚ} (hx : x ≠ 0) (s : ℤ) : ilog2 (x * 2 ^ s) = ilog2 x + s := by
  have hs := two_zpow_pos s
  obtain ⟨a, b⟩ := ilog2_spec hx
  obtain ⟨c, d⟩ := ilog2_spec (mul_ne_zero hx hs.ne')
  rw [abs_mul, abs_of_pos hs] at c d
  have e1 : (2:ℚ) ^ (ilog2 x + s) < 2 ^ (ilog2 (x * 2 ^ s) + 1) := by
    rw [zpow_add₀ (by norm_num)]; exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right a hs.le) d
  have e2 : (2:ℚ) ^ (ilog2 (x * 2 ^ s)) < 2 ^ (ilog2 x + 1 + s) := by
    rw [zpow_add₀ (by norm_num)]; exact lt_of_le_of_lt c (mul_lt_mul_of_pos_right b hs)
  have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1:ℚ) < 2)).1 e1
  have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1:ℚ) < 2)).1 e2
  omega

/-- STATUS: round to nearest even commutes with scaling by a power of two. So a kernel that keeps its
limbs times `2^-48` (products at `2^-96`) computes the scaled values of the kernel on integers, whatever
the scale of each step, as long as the exponent range is not left. -/
theorem rne_scale (x : ℚ) (s : ℤ) : rne (x * 2 ^ s) = rne x * 2 ^ s := by
  have hs := two_zpow_pos s
  unfold rne
  by_cases hx : x = 0
  · simp [hx]
  · rw [ite_eq_right hx, ite_eq_right (mul_ne_zero hx hs.ne'), ilog2_scale hx]
    simp only
    rw [show ilog2 x + s - 52 = (ilog2 x - 52) + s by ring, zpow_add₀ (by norm_num),
      mul_div_mul_right _ _ hs.ne', mul_assoc]

/-! ## Bit patterns as integers -/

theorem decodeNormal_word {E k : ℕ} (h1 : 2 ^ 52 ≤ k) (h2 : k ≤ 2 ^ 53) :
    decodeNormal (E * 2 ^ 52 + k) = k * 2 ^ ((E : ℤ) - 1074) := by
  unfold decodeNormal
  rcases h2.eq_or_lt with rfl | h2
  · have a : (E * 2 ^ 52 + 2 ^ 53) % 2 ^ 52 = 0 := by omega
    have b : (E * 2 ^ 52 + 2 ^ 53) / 2 ^ 52 = E + 2 := by omega
    rw [a, b, show (((E + 2 : ℕ) : ℤ) - 1075) = ((E : ℤ) - 1074) + 1 by push_cast; ring,
      zpow_add_one₀ (by norm_num)]
    push_cast; ring
  · have a : 2 ^ 52 + (E * 2 ^ 52 + k) % 2 ^ 52 = k := by omega
    have b : (E * 2 ^ 52 + k) / 2 ^ 52 = E + 1 := by omega
    rw [a, b, show (((E + 1 : ℕ) : ℤ) - 1075) = ((E : ℤ) - 1074) by push_cast; ring]

theorem decodeNormal_strictMono : StrictMono decodeNormal := by
  apply strictMono_nat_of_lt_succ
  intro w
  by_cases h : w < 2 ^ 52
  · unfold decodeNormal
    have b : w / 2 ^ 52 = 0 := by omega
    by_cases h' : w + 1 < 2 ^ 52
    · have b' : (w + 1) / 2 ^ 52 = 0 := by omega
      rw [b, b']
      exact mul_lt_mul_of_pos_right (by exact_mod_cast by omega) (two_zpow_pos _)
    · have b' : (w + 1) / 2 ^ 52 = 1 := by omega
      have a' : (w + 1) % 2 ^ 52 = 0 := by omega
      have a : w % 2 ^ 52 = 2 ^ 52 - 1 := by omega
      rw [a, a', b, b', show (((1 : ℕ) : ℤ) - 1075) = (((0 : ℕ) : ℤ) - 1075) + 1 by norm_num,
        zpow_add_one₀ (by norm_num)]
      have := two_zpow_pos (((0 : ℕ) : ℤ) - 1075)
      generalize (2 : ℚ) ^ (((0 : ℕ) : ℤ) - 1075) = u at *
      norm_num; linarith
  · have e : w = (w / 2 ^ 52 - 1) * 2 ^ 52 + (2 ^ 52 + w % 2 ^ 52) := by omega
    have e' : w + 1 = (w / 2 ^ 52 - 1) * 2 ^ 52 + (2 ^ 52 + w % 2 ^ 52 + 1) := by omega
    rw [e', decodeNormal_word (by omega) (by omega)]
    conv_lhs => rw [e, decodeNormal_word (by omega) (by omega)]
    exact mul_lt_mul_of_pos_right (by exact_mod_cast by omega) (two_zpow_pos _)

/-- STATUS: within a closed binade the 64-bit word of a double is its significand plus a constant:
the word that decodes to `k 2^(E - 1074)`, `2^52 ≤ k ≤ 2^53` (the upper end included), is
`E 2^52 + k` (the word of a double for `E ≤ 2044`). So such doubles can be summed by integer additions, and the constants removed once. -/
theorem word_of_binade {w E k : ℕ} (h1 : 2 ^ 52 ≤ k) (h2 : k ≤ 2 ^ 53)
    (h : decodeNormal w = k * 2 ^ ((E : ℤ) - 1074)) : w = E * 2 ^ 52 + k :=
  decodeNormal_strictMono.injective (h.trans (decodeNormal_word h1 h2).symm)

/-- The constants `1.5 · 2^52` and `1.5 · 2^100` as words. -/
example : decodeNormal 0x4338000000000000 = 3 * 2 ^ 51 ∧ decodeNormal 0x4638000000000000 = 3 * 2 ^ 99 := by
  decide +kernel

/-! ## Ties, and the room of a chain -/

/-- STATUS: how a product is divided into high and low part depends on the accumulator where
the rounding is a tie. The product `2^47` added to `K` and to `K + 2^48` (`K = 1.5 · 2^100`) gives high
parts 0 and `2^48`; so the high part of one chain must not be paired with the low part of another
chain over the same products in another order. -/
theorem tie_depends_on_sum :
    let K : ℚ := 3 * 2 ^ 99
    fmaLink rne (K, 0) (2 ^ 47) = (K, 2 ^ 47) ∧
    fmaLink rne (K + 2 ^ 48, 0) (2 ^ 47) = (K + 2 ^ 48 + 2 ^ 48, -2 ^ 47) := by decide +kernel

/-- The same two products in two orders give different parts. -/
example : fmaChain rne (3 * 2 ^ 99) 0 [2 ^ 47, 2 ^ 48] ≠ fmaChain rne (3 * 2 ^ 99) 0 [2 ^ 48, 2 ^ 47] := by
  decide +kernel

/-- STATUS: for a column of ten products of size `2^102` (centred limbs of 52 bits) no grid `2^g` meets
the two sufficient conditions of `fmaChain_nearest`. This concerns chained columns only and does
not exclude other arrangements (`split_toward_zero` does take 52-bit limbs,
one product at a time, the sums being made in integers). -/
theorem ten_limbs_no_room (g : ℤ) :
    ¬ ((10 : ℚ) * 2 ^ 102 + 10 * (2 ^ g / 2) ≤ 2 ^ 51 * 2 ^ g ∧ 10 * ((2 : ℚ) ^ g / 2) ≤ 2 ^ 53) := by
  rintro ⟨h1, h2⟩; linarith

/-- The hypotheses of the splits matter: outside the binade the low part is lost. -/
example : fmaLink rne (3 * 2 ^ 99, 0) (2 ^ 110 + 2 ^ 56 + 1) ≠
    (rne (2 ^ 110 + 3 * 2 ^ 99), 2 ^ 56 + 1) := by decide +kernel
example : fmaLink rne (3 * 2 ^ 99, 0) ((2 ^ 48 - 1) * (2 ^ 48 - 3)) = (3 * 2 ^ 99 + 2 ^ 96 - 2 ^ 50, 3) := by
  decide +kernel

end NistP.Limbs
