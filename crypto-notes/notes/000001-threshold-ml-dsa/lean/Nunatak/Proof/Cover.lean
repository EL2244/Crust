import Nunatak.Statement.Round
import Mathlib
/-! # Complementary coverage

The proof of `Covers` (Lemma 1). Write a piece as `q α + ξ` with `0 ≤ ξ < q`, and call `τ = ⌊2^b ξ/q⌋` its cell. The
index of the piece is `2^b α + τ`, so the rounding is the sum of the three `α` plus the carry `⌊(τ₁ + τ₂ + τ + 1)/2^b⌋`,
and the remainder is `ξ₁ + ξ₂ + ξ` less `q` times the carry. Write `τ₁ + τ₂ + 1 = 2^b p + p₀`. The carry is `p` or
`p + 1`, and it is `p + 1` exactly when the hidden `ξ` reaches the start `e = ⌈(2^b - p₀) q/2^b⌉` of one cell. So as `ξ`
runs over `[0, q)` the remainder runs over `[a₀, a₀ + q)` for `a₀ = e - q + ξ₁ + ξ₂ - q p`, which lies within one cell of
zero. Given the rounding and the remainder, the hidden piece is fixed, and a count gives the rest.

The proof runs for any positive modulus `m` in place of `q`: the definitions of `Statement.Round` are those below at
`m = q`. -/
noncomputable section
namespace Nunatak
open Common Finset

section General
variable (m : ℕ)

/-- The index `⌊2^b X/m⌋` of a point `X` of `ℤ/km`. -/
def indexAt (k b : ℕ) (x : ZMod (k * m)) : ℕ := 2 ^ b * x.val / m
/-- The rounding of a sum of three pieces, for the modulus `m`. -/
def rndAt (k b : ℕ) (x1 x2 x3 : ZMod (k * m)) : ZMod k :=
  (((indexAt m k b x1 + indexAt m k b x2 + indexAt m k b x3 + 1) / 2 ^ b : ℕ) : ZMod k)
/-- The remainder `X - m g`, for the modulus `m`. -/
def remAt (k b : ℕ) (x1 x2 x3 : ZMod (k * m)) : ZMod (k * m) :=
  x1 + x2 + x3 - (m : ZMod (k * m)) * ((rndAt m k b x1 x2 x3).val : ZMod (k * m))
/-- The representative of `v` in `[a, a + km)`. -/
def repAt (k : ℕ) (a : ℤ) (v : ZMod (k * m)) : ℤ := a + (v - (a : ZMod (k * m))).val
/-- The carry `⌊(τ₁ + τ₂ + τ₃ + 1)/2^b⌋` of the cells of three numbers. -/
def carry (b v1 v2 v3 : ℕ) : ℕ :=
  (2 ^ b * (v1 % m) / m + 2 ^ b * (v2 % m) / m + 2 ^ b * (v3 % m) / m + 1) / 2 ^ b

variable {m}

/-- The index of a point is `2^b α + τ`, for its top part `α = ⌊X/m⌋` and its cell `τ = ⌊2^b (X mod m)/m⌋`. -/
theorem indexAt_split (hm : 0 < m) (k b : ℕ) (x : ZMod (k * m)) :
    indexAt m k b x = 2 ^ b * (x.val / m) + 2 ^ b * (x.val % m) / m := by
  unfold indexAt
  conv_lhs => rw [← Nat.div_add_mod x.val m]
  rw [mul_add, show 2 ^ b * (m * (x.val / m)) = m * (2 ^ b * (x.val / m)) by ring, Nat.add_comm,
    Nat.add_mul_div_left _ _ hm]
  omega

/-- The rounding is the sum of the top parts plus the carry of the cells. -/
theorem rndAt_split (hm : 0 < m) (k b : ℕ) (x1 x2 x3 : ZMod (k * m)) :
    rndAt m k b x1 x2 x3 =
      (((x1.val / m + x2.val / m + x3.val / m) + carry m b x1.val x2.val x3.val : ℕ) : ZMod k) := by
  unfold rndAt carry
  rw [indexAt_split hm, indexAt_split hm, indexAt_split hm]
  congr 2
  rw [show 2 ^ b * (x1.val / m) + 2 ^ b * (x1.val % m) / m + (2 ^ b * (x2.val / m) + 2 ^ b * (x2.val % m) / m) +
      (2 ^ b * (x3.val / m) + 2 ^ b * (x3.val % m) / m) + 1 =
      (2 ^ b * (x1.val % m) / m + 2 ^ b * (x2.val % m) / m + 2 ^ b * (x3.val % m) / m + 1) +
        2 ^ b * (x1.val / m + x2.val / m + x3.val / m) by ring,
    Nat.add_mul_div_left _ _ (by positivity)]
  omega

/-- In `ℤ/km`, `m` times a number read modulo `k` is `m` times the number. -/
theorem mul_natCast_mod (k R : ℕ) :
    (m : ZMod (k * m)) * ((R % k : ℕ) : ZMod (k * m)) = (m : ZMod (k * m)) * (R : ZMod (k * m)) := by
  conv_rhs => rw [← Nat.mod_add_div R k]
  have h0 : ((k * m : ℕ) : ZMod (k * m)) = 0 := ZMod.natCast_self _
  push_cast at h0 ⊢
  linear_combination (-((R / k : ℕ) : ZMod (k * m))) * h0

/-- The remainder is `ξ₁ + ξ₂ + ξ₃` less `m` times the carry of the cells. -/
theorem remAt_split (hm : 0 < m) (k b : ℕ) (hk : 0 < k) (x1 x2 x3 : ZMod (k * m)) :
    remAt m k b x1 x2 x3 = ((((x1.val % m + x2.val % m + x3.val % m : ℕ) : ℤ) -
      m * (carry m b x1.val x2.val x3.val : ℕ) : ℤ) : ZMod (k * m)) := by
  have : NeZero (k * m) := ⟨(Nat.mul_pos hk hm).ne'⟩
  have key (x : ZMod (k * m)) :
      x = (m : ZMod (k * m)) * ((x.val / m : ℕ) : ZMod (k * m)) + ((x.val % m : ℕ) : ZMod (k * m)) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val x, ← Nat.div_add_mod x.val m]
    push_cast; ring
  have e1 := key x1
  have e2 := key x2
  have e3 := key x3
  unfold remAt
  rw [rndAt_split hm, ZMod.val_natCast, mul_natCast_mod]
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_add, Int.cast_natCast, Nat.cast_add]
  linear_combination e1 + e2 + e3

/-- The representative in `[a, a + km)` of the class of an integer `N` of that range is `N`. -/
theorem repAt_intCast (k : ℕ) [NeZero (k * m)] (a N : ℤ) (h1 : a ≤ N) (h2 : N < a + (k * m : ℕ)) :
    repAt m k a (N : ZMod (k * m)) = N := by
  unfold repAt
  have : ((N : ZMod (k * m)) - (a : ZMod (k * m))) = ((N - a : ℤ) : ZMod (k * m)) := by push_cast; ring
  rw [this]
  have hv : (((N - a : ℤ) : ZMod (k * m)).val : ℤ) = (N - a) % ((k * m : ℕ) : ℤ) := ZMod.val_intCast _
  rw [hv, Int.emod_eq_of_lt (by omega) (by omega)]
  ring

/-- The representative determines the class. -/
theorem repAt_inj (k : ℕ) [NeZero (k * m)] (a : ℤ) {v v' : ZMod (k * m)} (h : repAt m k a v = repAt m k a v') :
    v = v' := by
  unfold repAt at h
  have : (v - (a : ZMod (k * m))).val = (v' - (a : ZMod (k * m))).val := by omega
  have := ZMod.val_injective _ this
  simpa using this

/-- The carry is `p` or `p + 1`, where `τ₁ + τ₂ + 1 = 2^b p + p₀`, and it is `p + 1` exactly when the hidden `ξ`
reaches `e = ⌈(2^b - p₀) m/2^b⌉`. -/
theorem carry_cases (P ξ t1 t2 : ℕ) (hP : 0 < P) (hm : 0 < m) (hξ : ξ < m) :
    (t1 + t2 + P * ξ / m + 1) / P =
      (t1 + t2 + 1) / P + if ((P - (t1 + t2 + 1) % P) * m + P - 1) / P ≤ ξ then 1 else 0 := by
  have hT := Nat.div_add_mod (t1 + t2 + 1) P
  have hp0 : (t1 + t2 + 1) % P < P := Nat.mod_lt _ hP
  have hτP : P * ξ / m < P := (Nat.div_lt_iff_lt_mul hm).2 (Nat.mul_lt_mul_of_pos_left hξ hP)
  have hiff : ((P - (t1 + t2 + 1) % P) * m + P - 1) / P ≤ ξ ↔ P - (t1 + t2 + 1) % P ≤ P * ξ / m := by
    rw [Nat.le_div_iff_mul_le hm, ← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hP, Nat.succ_mul,
      Nat.mul_comm ξ P]
    omega
  rw [show t1 + t2 + P * ξ / m + 1 = ((t1 + t2 + 1) % P + P * ξ / m) + P * ((t1 + t2 + 1) / P) by omega,
    Nat.add_mul_div_left _ _ hP, Nat.add_comm]
  congr 1
  split_ifs with h
  · exact Nat.div_eq_of_lt_le (by rw [one_mul]; omega) (by omega)
  · exact Nat.div_eq_of_lt (by omega)

/-- The start `a₀ = e - m + ξ₁ + ξ₂ - m p` lies within one cell of zero. -/
theorem start_bounds (P ξ1 ξ2 : ℕ) (hP : 0 < P) (hm : 0 < m) :
    -(((m + P - 1) / P : ℕ) : ℤ) ≤ ((((P - (P * ξ1 / m + P * ξ2 / m + 1) % P) * m + P - 1) / P : ℕ) : ℤ) - m + ξ1 + ξ2 -
        m * ((P * ξ1 / m + P * ξ2 / m + 1) / P : ℕ) ∧
      ((((P - (P * ξ1 / m + P * ξ2 / m + 1) % P) * m + P - 1) / P : ℕ) : ℤ) - m + ξ1 + ξ2 -
        m * ((P * ξ1 / m + P * ξ2 / m + 1) / P : ℕ) ≤ (((m + P - 1) / P : ℕ) : ℤ) := by
  set t1 := P * ξ1 / m with ht1
  set t2 := P * ξ2 / m with ht2
  set p := (t1 + t2 + 1) / P with hp
  set p0 := (t1 + t2 + 1) % P with hp0
  set e := ((P - p0) * m + P - 1) / P with he
  set c := (m + P - 1) / P with hc
  have f1 : t1 * m ≤ P * ξ1 := Nat.div_mul_le_self _ _
  have f1' : P * ξ1 < t1 * m + m := Nat.lt_div_mul_add hm
  have f2 : t2 * m ≤ P * ξ2 := Nat.div_mul_le_self _ _
  have f2' : P * ξ2 < t2 * m + m := Nat.lt_div_mul_add hm
  have fT : P * p + p0 = t1 + t2 + 1 := Nat.div_add_mod _ _
  have fp0 : p0 < P := Nat.mod_lt _ hP
  have fe : e * P ≤ (P - p0) * m + P - 1 := Nat.div_mul_le_self _ _
  have fe' : (P - p0) * m + P - 1 < e * P + P := Nat.lt_div_mul_add hP
  have fc : c * P ≤ m + P - 1 := Nat.div_mul_le_self _ _
  have fc' : m + P - 1 < c * P + P := Nat.lt_div_mul_add hP
  have fpm : (P - p0) * m + p0 * m = P * m := by rw [← Nat.add_mul, Nat.sub_add_cancel fp0.le]
  have fe2 : (P - p0) * m ≤ e * P := by omega
  have fe3 : e * P + 1 ≤ (P - p0) * m + P := by omega
  have fc2 : m ≤ c * P := by omega
  have fc3 : c * P + 1 ≤ m + P := by omega
  have fTm : m * (P * p + p0) = m * (t1 + t2 + 1) := by rw [fT]
  zify [fp0.le, show 1 ≤ P from hP, show 1 ≤ m + P by omega] at *
  constructor
  · by_contra hlt
    push Not at hlt
    have : (P : ℤ) * (e - m + ξ1 + ξ2 - m * p + c + 1) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
    nlinarith
  · by_contra hlt
    push Not at hlt
    have : 0 ≤ (P : ℤ) * (e - m + ξ1 + ξ2 - m * p - c - 1) :=
      mul_nonneg (by positivity) (by linarith)
    nlinarith

variable (m) in
/-- The start `a₀ = e - m + ξ₁ + ξ₂ - m p` of the window, from the two known pieces. -/
def startAt (b v1 v2 : ℕ) : ℤ :=
  ((((2 ^ b - (2 ^ b * (v1 % m) / m + 2 ^ b * (v2 % m) / m + 1) % 2 ^ b) * m + 2 ^ b - 1) / 2 ^ b : ℕ) : ℤ) - m +
    (v1 % m : ℕ) + (v2 % m : ℕ) - m * ((2 ^ b * (v1 % m) / m + 2 ^ b * (v2 % m) / m + 1) / 2 ^ b : ℕ)

/-- As `ξ` runs over `[0, m)`, the remainder `ξ₁ + ξ₂ + ξ - m C` stays in `[a₀, a₀ + m)`. -/
theorem window_nat (P ξ1 ξ2 ξ : ℕ) (hP : 0 < P) (hm : 0 < m) (hξ : ξ < m) :
    ((((P - (P * ξ1 / m + P * ξ2 / m + 1) % P) * m + P - 1) / P : ℕ) : ℤ) - m + ξ1 + ξ2 -
        m * ((P * ξ1 / m + P * ξ2 / m + 1) / P : ℕ) ≤
      ((ξ1 + ξ2 + ξ : ℕ) : ℤ) - m * ((P * ξ1 / m + P * ξ2 / m + P * ξ / m + 1) / P : ℕ) ∧
    ((ξ1 + ξ2 + ξ : ℕ) : ℤ) - m * ((P * ξ1 / m + P * ξ2 / m + P * ξ / m + 1) / P : ℕ) <
      ((((P - (P * ξ1 / m + P * ξ2 / m + 1) % P) * m + P - 1) / P : ℕ) : ℤ) - m + ξ1 + ξ2 -
        m * ((P * ξ1 / m + P * ξ2 / m + 1) / P : ℕ) + m := by
  have he : ((P - (P * ξ1 / m + P * ξ2 / m + 1) % P) * m + P - 1) / P ≤ m := by
    have h1 : (P - (P * ξ1 / m + P * ξ2 / m + 1) % P) * m ≤ m * P := by
      rw [Nat.mul_comm m P]; exact Nat.mul_le_mul_right m (Nat.sub_le _ _)
    refine Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul hP).2 ?_)
    rw [Nat.succ_mul]
    generalize (P - (P * ξ1 / m + P * ξ2 / m + 1) % P) * m = X at h1 ⊢
    omega
  have hiff : ((P - (P * ξ1 / m + P * ξ2 / m + 1) % P) * m + P - 1) / P ≤ ξ ↔
      ((P - (P * ξ1 / m + P * ξ2 / m + 1) % P) * m + P - 1) / P ≤ ξ := Iff.rfl
  rw [carry_cases (m := m) P ξ (P * ξ1 / m) (P * ξ2 / m) hP hm hξ]
  generalize (P * ξ1 / m + P * ξ2 / m + 1) / P = p
  generalize ((P - (P * ξ1 / m + P * ξ2 / m + 1) % P) * m + P - 1) / P = e at he ⊢
  split_ifs with h
  · push_cast
    constructor <;> nlinarith
  · push_cast
    constructor <;> nlinarith

/-- Each remainder is the class of an integer in the window `[a₀, a₀ + m)`. -/
theorem window (hm : 0 < m) (k b : ℕ) (hk : 0 < k) (x1 x2 x : ZMod (k * m)) :
    ∃ N : ℤ, startAt m b x1.val x2.val ≤ N ∧ N < startAt m b x1.val x2.val + m ∧
      remAt m k b x1 x2 x = (N : ZMod (k * m)) :=
  ⟨_, (window_nat (m := m) (2 ^ b) (x1.val % m) (x2.val % m) (x.val % m) (by positivity) hm (Nat.mod_lt _ hm)).1,
    (window_nat (m := m) (2 ^ b) (x1.val % m) (x2.val % m) (x.val % m) (by positivity) hm (Nat.mod_lt _ hm)).2,
    remAt_split hm k b hk x1 x2 x⟩

/-- Complementary coverage for any positive modulus `m` in place of `q`, with the window's start `a₀` named: it is
`startAt m b` of the two known pieces. -/
theorem coversAt_start (hm : 0 < m) (k b : ℕ) (x1 x2 : ZMod (k * m)) (hk : 0 < k) :
    (-(((m + 2 ^ b - 1) / 2 ^ b : ℕ) : ℤ) ≤ startAt m b x1.val x2.val ∧
      startAt m b x1.val x2.val ≤ (((m + 2 ^ b - 1) / 2 ^ b : ℕ) : ℤ)) ∧
    (∀ x, startAt m b x1.val x2.val ≤ repAt m k (startAt m b x1.val x2.val) (remAt m k b x1 x2 x) ∧
      repAt m k (startAt m b x1.val x2.val) (remAt m k b x1 x2 x) < startAt m b x1.val x2.val + m) ∧
    ∀ (g : ZMod k) (N : ℤ), startAt m b x1.val x2.val ≤ N → N < startAt m b x1.val x2.val + m →
      ∃! x, rndAt m k b x1 x2 x = g ∧ repAt m k (startAt m b x1.val x2.val) (remAt m k b x1 x2 x) = N := by
  have : NeZero k := ⟨hk.ne'⟩
  have : NeZero (k * m) := ⟨(Nat.mul_pos hk hm).ne'⟩
  have hkm : (m : ℤ) ≤ ((k * m : ℕ) : ℤ) := by exact_mod_cast Nat.le_mul_of_pos_left m hk
  have hb := start_bounds (m := m) (2 ^ b) (x1.val % m) (x2.val % m) (by positivity) hm
  refine ⟨hb, ?_⟩
  have hw : ∀ x, startAt m b x1.val x2.val ≤ repAt m k (startAt m b x1.val x2.val) (remAt m k b x1 x2 x) ∧
      repAt m k (startAt m b x1.val x2.val) (remAt m k b x1 x2 x) < startAt m b x1.val x2.val + m := by
    intro x
    obtain ⟨N, h1, h2, hN⟩ := window hm k b hk x1 x2 x
    rw [hN, repAt_intCast k _ N h1 (by linarith)]
    exact ⟨h1, h2⟩
  refine ⟨hw, ?_⟩
  set a0 := startAt m b x1.val x2.val
  let F : ZMod (k * m) → ZMod k × ℤ := fun x => (rndAt m k b x1 x2 x, repAt m k a0 (remAt m k b x1 x2 x))
  have hinj : Function.Injective F := by
    intro x x' h
    simp only [F, Prod.mk.injEq] at h
    have h2 := repAt_inj k a0 h.2
    unfold remAt at h2
    rw [h.1] at h2
    linear_combination h2
  have hsub : univ.image F ⊆ (univ : Finset (ZMod k)) ×ˢ Finset.Ico a0 (a0 + m) := by
    intro y hy
    obtain ⟨x, -, rfl⟩ := mem_image.1 hy
    exact mem_product.2 ⟨mem_univ _, mem_Ico.2 (hw x)⟩
  have hcard : ((univ : Finset (ZMod k)) ×ˢ Finset.Ico a0 (a0 + m)).card ≤ (univ.image F).card := by
    rw [card_image_of_injective _ hinj, card_product, card_univ, card_univ, ZMod.card, ZMod.card, Int.card_Ico]
    simp
  have heq := eq_of_subset_of_card_le hsub hcard
  intro g N h1 h2
  have hmem : (g, N) ∈ univ.image F := heq ▸ mem_product.2 ⟨mem_univ _, mem_Ico.2 ⟨h1, h2⟩⟩
  obtain ⟨x, -, hx⟩ := mem_image.1 hmem
  simp only [F, Prod.mk.injEq] at hx
  refine ⟨x, hx, fun y hy => hinj ?_⟩
  simp only [F]
  rw [hy.1, hy.2, hx.1, hx.2]

/-- Complementary coverage for any positive modulus `m` in place of `q`. -/
theorem coversAt (hm : 0 < m) (k b : ℕ) (x1 x2 : ZMod (k * m)) (hk : 0 < k) :
    ∃ a0 : ℤ, -(((m + 2 ^ b - 1) / 2 ^ b : ℕ) : ℤ) ≤ a0 ∧ a0 ≤ (((m + 2 ^ b - 1) / 2 ^ b : ℕ) : ℤ) ∧
      (∀ x, repAt m k a0 (remAt m k b x1 x2 x) < a0 + m) ∧
      ∀ (g : ZMod k) (N : ℤ), a0 ≤ N → N < a0 + m →
        ∃! x, rndAt m k b x1 x2 x = g ∧ repAt m k a0 (remAt m k b x1 x2 x) = N :=
  have h := coversAt_start hm k b x1 x2 hk
  ⟨_, h.1.1, h.1.2, fun x => (h.2.1 x).2, h.2.2⟩

/-- The rounding does not depend on the order of the three pieces. -/
theorem rndAt_cycle (k b : ℕ) (x1 x2 x3 : ZMod (k * m)) : rndAt m k b x1 x2 x3 = rndAt m k b x2 x3 x1 := by
  unfold rndAt
  congr 3
  omega

/-- The remainder does not depend on the order of the three pieces. -/
theorem remAt_cycle (k b : ℕ) (x1 x2 x3 : ZMod (k * m)) : remAt m k b x1 x2 x3 = remAt m k b x2 x3 x1 := by
  unfold remAt
  rw [rndAt_cycle]
  ring

/-- The start of the window does not depend on the order of the two known pieces. -/
theorem startAt_comm (b v1 v2 : ℕ) : startAt m b v1 v2 = startAt m b v2 v1 := by
  unfold startAt
  rw [Nat.add_comm (2 ^ b * (v1 % m) / m) (2 ^ b * (v2 % m) / m)]
  ring

variable (m) in
/-- The rounding of the three pieces at one place, given as a function of the piece. -/
def rnd3At (k b : ℕ) (P : Fin 3 → ZMod (k * m)) : ZMod k := rndAt m k b (P 0) (P 1) (P 2)
variable (m) in
/-- The remainder of the three pieces at one place. -/
def rem3At (k b : ℕ) (P : Fin 3 → ZMod (k * m)) : ZMod (k * m) := remAt m k b (P 0) (P 1) (P 2)
variable (m) in
/-- The start of the window when piece `J` is hidden: it reads the two other pieces. -/
def start3At {k : ℕ} (b : ℕ) (J : Fin 3) (P : Fin 3 → ZMod (k * m)) : ℤ := startAt m b (P (J + 1)).val (P (J + 2)).val

/-- With piece `J` set to `x`, the rounding is that of the two other pieces and `x`, in this order. -/
theorem rnd3At_update (k b : ℕ) (J : Fin 3) (P : Fin 3 → ZMod (k * m)) (x : ZMod (k * m)) :
    rnd3At m k b (Function.update P J x) = rndAt m k b (P (J + 1)) (P (J + 2)) x := by
  fin_cases J <;> simp [rnd3At]
  · rw [rndAt_cycle]
  · rw [rndAt_cycle, rndAt_cycle]

/-- With piece `J` set to `x`, the remainder is that of the two other pieces and `x`, in this order. -/
theorem rem3At_update (k b : ℕ) (J : Fin 3) (P : Fin 3 → ZMod (k * m)) (x : ZMod (k * m)) :
    rem3At m k b (Function.update P J x) = remAt m k b (P (J + 1)) (P (J + 2)) x := by
  fin_cases J <;> simp [rem3At]
  · rw [remAt_cycle]
  · rw [remAt_cycle, remAt_cycle]

/-- Coverage with the hidden piece in any place `J`. -/
theorem cover3At (hm : 0 < m) (k b : ℕ) (hk : 0 < k) (J : Fin 3) (P : Fin 3 → ZMod (k * m)) :
    (-(((m + 2 ^ b - 1) / 2 ^ b : ℕ) : ℤ) ≤ start3At m b J P ∧ start3At m b J P ≤ (((m + 2 ^ b - 1) / 2 ^ b : ℕ) : ℤ)) ∧
    (∀ x, start3At m b J P ≤ repAt m k (start3At m b J P) (rem3At m k b (Function.update P J x)) ∧
      repAt m k (start3At m b J P) (rem3At m k b (Function.update P J x)) < start3At m b J P + m) ∧
    ∀ (g : ZMod k) (N : ℤ), start3At m b J P ≤ N → N < start3At m b J P + m →
      ∃! x, rnd3At m k b (Function.update P J x) = g ∧
        repAt m k (start3At m b J P) (rem3At m k b (Function.update P J x)) = N := by
  simp only [rnd3At_update, rem3At_update, start3At]
  exact coversAt_start hm k b (P (J + 1)) (P (J + 2)) hk

/-- Read modulo `m`, the sum of the three pieces is the representative of their remainder, in any window. -/
theorem sum_val_eq_rep (hm : 0 < m) (k b : ℕ) (hk : 0 < k) (a : ℤ) (P : Fin 3 → ZMod (k * m)) :
    ((P 0).val : ZMod m) + ((P 1).val : ZMod m) + ((P 2).val : ZMod m) =
      ((repAt m k a (rem3At m k b P) : ℤ) : ZMod m) := by
  have : NeZero (k * m) := ⟨(Nat.mul_pos hk hm).ne'⟩
  have : NeZero m := ⟨hm.ne'⟩
  let φ := ZMod.castHom (Dvd.intro_left k rfl : m ∣ k * m) (ZMod m)
  have hv : ∀ v : ZMod (k * m), ((v.val : ℕ) : ZMod m) = φ v := fun v => by
    rw [ZMod.castHom_apply, ZMod.cast_eq_val]
  unfold repAt rem3At remAt
  push_cast
  rw [hv, hv, hv, hv]
  simp only [map_add, map_sub, map_mul, map_natCast, map_intCast, ZMod.natCast_self]
  ring

end General

/-- The rounding of the three pieces at one place, given as a function of the piece. -/
def rnd3 (k b : ℕ) (P : Fin 3 → ZMod (k * q)) : ZMod k := rnd k b (P 0) (P 1) (P 2)
/-- The remainder of the three pieces at one place. -/
def rem3 (k b : ℕ) (P : Fin 3 → ZMod (k * q)) : ZMod (k * q) := rem k b (P 0) (P 1) (P 2)
/-- The start of the window when piece `J` is hidden. It reads only the two other pieces. -/
def start3 {k : ℕ} (b : ℕ) (J : Fin 3) (P : Fin 3 → ZMod (k * q)) : ℤ := startAt q b (P (J + 1)).val (P (J + 2)).val

/-- **Coverage with the hidden piece in any place** `J`, at `k = 8` or `k = 16`. The window starts at `start3 b J P`,
within one cell of zero; as the hidden piece runs over `ℤ/kq`, the rounding and the representative of the remainder in
the window take each value of `ℤ/k × [a₀, a₀ + q)` exactly once. -/
theorem cover3 (k b : ℕ) (hk : k = 8 ∨ k = 16) (J : Fin 3) (P : Fin 3 → ZMod (k * q)) :
    (-(cell b : ℤ) ≤ start3 b J P ∧ start3 b J P ≤ cell b) ∧
    (∀ x, start3 b J P ≤ repFrom k (start3 b J P) (rem3 k b (Function.update P J x)) ∧
      repFrom k (start3 b J P) (rem3 k b (Function.update P J x)) < start3 b J P + q) ∧
    ∀ (g : ZMod k) (N : ℤ), start3 b J P ≤ N → N < start3 b J P + q →
      ∃! x, rnd3 k b (Function.update P J x) = g ∧ repFrom k (start3 b J P) (rem3 k b (Function.update P J x)) = N := by
  rcases hk with rfl | rfl
  · exact cover3At (m := q) (by norm_num) 8 b (by norm_num) J P
  · exact cover3At (m := q) (by norm_num) 16 b (by norm_num) J P

/-- Read modulo `q`, the sum of the three pieces is the representative of their remainder, at `k = 8` or `k = 16`. -/
theorem sum_val_eq (k b : ℕ) (hk : k = 8 ∨ k = 16) (a : ℤ) (P : Fin 3 → ZMod (k * q)) :
    ((P 0).val : Fq) + ((P 1).val : Fq) + ((P 2).val : Fq) = ((repFrom k a (rem3 k b P) : ℤ) : Fq) := by
  rcases hk with rfl | rfl
  · exact sum_val_eq_rep (m := q) (by norm_num) 8 b (by norm_num) a P
  · exact sum_val_eq_rep (m := q) (by norm_num) 16 b (by norm_num) a P

/-- The body of `Covers` at one value of `k`. -/
def CoverAt (k : ℕ) : Prop := ∀ (b : ℕ) (x1 x2 : ZMod (k * q)), 1 ≤ b → 2 ^ b < q →
  ∃ a0 : ℤ, -(cell b : ℤ) ≤ a0 ∧ a0 ≤ cell b ∧ (∀ x, repFrom k a0 (rem k b x1 x2 x) < a0 + q) ∧
    ∀ (g : ZMod k) (N : ℤ), a0 ≤ N → N < a0 + q → ∃! x, rnd k b x1 x2 x = g ∧ repFrom k a0 (rem k b x1 x2 x) = N

/-- Complementary coverage for the nonce: `k = 8`, any precision. -/
theorem cover8 : CoverAt 8 := fun b x1 x2 _ _ => coversAt (m := q) (by norm_num) 8 b x1 x2 (by norm_num)

/-- Complementary coverage for the commitment: `k = 16`, any precision. -/
theorem cover16 : CoverAt 16 := fun b x1 x2 _ _ => coversAt (m := q) (by norm_num) 16 b x1 x2 (by norm_num)

/-- **Complementary coverage** (Lemma 1), at the nonce's `k = 8` and the commitment's `k = 16`. -/
theorem covers : Covers := by
  intro k b x1 x2 hk hb hbq
  rcases hk with rfl | rfl
  · exact cover8 b x1 x2 hb hbq
  · exact cover16 b x1 x2 hb hbq

end Nunatak
