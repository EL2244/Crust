import Mathlib
open Polynomial Finset
namespace NormLiftMoment

/-- Model of R = Z[X]/(X^d+1): orthonormal unitary Z-basis, involution st, constant term ct. -/
structure Mdl (R ι : Type) [CommRing R] [Fintype ι] where
  b : Module.Basis ι ℤ R
  st : R →+* R
  inv : ∀ x, st (st x) = x
  ct : R →+ ℤ
  form : ∀ x y, ct (x * st y) = ∑ i, b.repr x i * b.repr y i
  unit : ∀ i, b i * st (b i) = 1

namespace Mdl
variable {R ι : Type} [CommRing R] [Fintype ι] (m : Mdl R ι)

/-- squared l2 norm of the coefficient vector -/
def sq (x : R) : ℤ := ∑ i, m.b.repr x i ^ 2
noncomputable def vec (x : R) : EuclideanSpace ℝ ι := WithLp.toLp 2 fun i => (m.b.repr x i : ℝ)
/-- l2 norm of the coefficient vector -/
noncomputable def nm (x : R) : ℝ := ‖m.vec x‖
/-- 0 mod q -/
def Z (_m : Mdl R ι) (q : ℕ) (x : R) : Prop := ∃ y, x = (q : R) * y

lemma nm_nonneg (x) : 0 ≤ m.nm x := norm_nonneg _
lemma nm_sq (x) : m.nm x ^ 2 = m.sq x := by
  simp [nm, vec, sq, EuclideanSpace.real_norm_sq_eq]
lemma nm_sub (x y) : m.nm (x - y) ≤ m.nm x + m.nm y := by
  have : m.vec (x - y) = m.vec x - m.vec y := by ext i; simp [vec]
  rw [nm, this]; exact norm_sub_le _ _
lemma nm_add (x y) : m.nm (x + y) ≤ m.nm x + m.nm y := by
  have : m.vec (x + y) = m.vec x + m.vec y := by ext i; simp [vec]
  rw [nm, this]; exact norm_add_le _ _
lemma ct_sq (x) : m.ct (x * m.st x) = m.sq x := by simp [m.form, sq, pow_two]
lemma nm_congr {x y} (h : m.sq x = m.sq y) : m.nm x = m.nm y := by
  rw [← pow_left_inj₀ (m.nm_nonneg _) (m.nm_nonneg _) two_ne_zero, nm_sq, nm_sq, h]
lemma sq_st (x) : m.sq (m.st x) = m.sq x := by rw [← ct_sq, ← ct_sq, m.inv, mul_comm]
lemma sq_mul_b (x i) : m.sq (x * m.b i) = m.sq x := by
  rw [← ct_sq, ← ct_sq, map_mul m.st, mul_mul_mul_comm, m.unit, mul_one]
lemma sq_b (i) : m.sq (m.b i) = 1 := by
  classical
  simp [sq, Finsupp.single_apply]
lemma ct_st (x) : m.ct (m.st x) = m.ct x := by
  have h1 := m.form 1 x
  have h2 := m.form x 1
  simp only [one_mul, map_one, mul_one] at h1 h2
  rw [h1, h2]; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
lemma coord (x i) : m.b.repr x i = m.ct (x * m.st (m.b i)) := by
  classical
  simp [m.form, Finsupp.single_apply]
lemma coord_mul (x y i) : m.b.repr (x * y) i = ∑ k, m.b.repr x k * m.b.repr (m.st y * m.b i) k := by
  rw [coord, ← m.form, map_mul m.st, m.inv, mul_assoc]
lemma coord_le (x i) : |(m.b.repr x i : ℝ)| ≤ m.nm x := by
  simpa [vec, nm] using PiLp.norm_apply_le (m.vec x) i

/-- Cauchy-Schwarz: every coefficient of xy is at most |x|_2 |y|_2 -/
lemma cs (x y i) : |(m.b.repr (x * y) i : ℝ)| ≤ m.nm x * m.nm y := by
  have h : m.nm (m.st y * m.b i) = m.nm y := m.nm_congr (by rw [sq_mul_b, sq_st])
  rw [← h, coord_mul]
  have := abs_real_inner_le_norm (m.vec x) (m.vec (m.st y * m.b i))
  simpa [vec, nm, PiLp.inner_apply, mul_comm] using this

/-- |xy|_inf <= |x|_1 |y|_inf -/
lemma l1_inf (x y : R) (B : ℝ) (hy : ∀ i, |(m.b.repr y i : ℝ)| ≤ B) (i) :
    |(m.b.repr (x * y) i : ℝ)| ≤ (∑ k, |(m.b.repr x k : ℝ)|) * B := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (hy i)
  have h1 : ∀ k, |(m.b.repr (y * m.b k) i : ℝ)| ≤ B := by
    intro k
    rw [coord_mul]; push_cast
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have hs : m.sq (m.st (m.b k) * m.b i) = 1 := by rw [sq_mul_b, sq_st, sq_b]
    have hs' : ∑ j, ((m.b.repr (m.st (m.b k) * m.b i) j : ℝ)) ^ 2 = 1 := by exact_mod_cast hs
    calc _ ≤ ∑ j, B * ((m.b.repr (m.st (m.b k) * m.b i) j : ℝ)) ^ 2 := by
          refine sum_le_sum fun j _ => ?_
          rw [abs_mul]
          refine mul_le_mul (hy j) ?_ (abs_nonneg _) hB
          have := Int.le_self_sq |m.b.repr (m.st (m.b k) * m.b i) j|
          rw [sq_abs] at this
          exact_mod_cast this
      _ = B := by rw [← mul_sum, hs', mul_one]
  have : x * y = ∑ k, m.b.repr x k • (y * m.b k) := by
    conv_lhs => rw [← m.b.sum_repr x, sum_mul]
    exact sum_congr rfl fun k _ => by rw [smul_mul_assoc, mul_comm]
  rw [this, map_sum, Finsupp.finsetSum_apply, sum_mul]; push_cast
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
  rw [map_smul, Finsupp.smul_apply, smul_eq_mul]; push_cast
  rw [abs_mul]; exact mul_le_mul_of_nonneg_left (h1 k) (abs_nonneg _)

lemma lift (q : ℕ) (x : R) (h : m.Z q x) (hs : ∀ i, |(m.b.repr x i : ℝ)| < q) : x = 0 := by
  obtain ⟨y, rfl⟩ := h
  apply m.b.repr.injective
  ext i
  have h1 := hs i
  have h2 : m.b.repr ((q : R) * y) i = q * m.b.repr y i := by
    rw [← nsmul_eq_mul, map_nsmul]; simp
  have h3 : |m.b.repr ((q : R) * y) i| < q := by exact_mod_cast h1
  rw [map_zero]
  exact Int.eq_zero_of_abs_lt_dvd ⟨_, h2⟩ h3

/-- challenge: ternary of weight <= w, operator norm <= T -/
structure Ch (w : ℕ) (T : ℝ) (c : R) : Prop where
  tern : ∀ i, m.b.repr c i = -1 ∨ m.b.repr c i = 0 ∨ m.b.repr c i = 1
  wt : (univ.filter fun i => m.b.repr c i ≠ 0).card ≤ w
  op : ∀ x, m.nm (c * x) ≤ T * m.nm x

/-- the monomials are such challenges -/
theorem ch_basis {w : ℕ} {T : ℝ} (hw : 1 ≤ w) (hT : 1 ≤ T) (i : ι) : m.Ch w T (m.b i) := by
  classical
  refine ⟨fun k => ?_, le_trans (card_le_one.2 fun a ha b hb => ?_) hw, fun x => ?_⟩
  · by_cases h : i = k <;> simp [Finsupp.single_apply, h]
  · simp only [mem_filter, Module.Basis.repr_self, Finsupp.single_apply_ne_zero] at ha hb
    exact ha.2.1.trans hb.2.1.symm
  · rw [mul_comm (m.b i), m.nm_congr (m.sq_mul_b x i)]
    exact le_mul_of_one_le_left (m.nm_nonneg x) hT

lemma Ch.l1 {w T c} (h : m.Ch w T c) : ∑ k, |(m.b.repr c k : ℝ)| ≤ w := by
  have : ∑ k, |(m.b.repr c k : ℝ)| = (univ.filter fun i => m.b.repr c i ≠ 0).card := by
    rw [← sum_boole]
    exact sum_congr rfl fun k _ => by rcases h.tern k with e | e | e <;> simp [e]
  rw [this]; exact_mod_cast h.wt
lemma Ch.l2 {w T c} (h : m.Ch w T c) : m.nm c ≤ √w := by
  apply Real.le_sqrt_of_sq_le
  rw [nm_sq, sq]; push_cast
  refine le_trans (le_of_eq ?_) h.l1
  exact sum_congr rfl fun k _ => by rcases h.tern k with e | e | e <;> simp [e]
lemma op_sub {w T c c'} (h : m.Ch w T c) (h' : m.Ch w T c') (x) :
    m.nm ((c - c') * x) ≤ 2 * T * m.nm x := by
  rw [sub_mul]; have := m.nm_sub (c * x) (c' * x); have := h.op x; have := h'.op x; linarith

variable {κ : Type} [Fintype κ]
lemma diff_sq (z z' : κ → R) (β : ℝ) (hz : ∑ j, m.nm (z j) ^ 2 ≤ β ^ 2)
    (hz' : ∑ j, m.nm (z' j) ^ 2 ≤ β ^ 2) (Bk : Finset κ) :
    ∑ j ∈ Bk, m.nm (z j - z' j) ^ 2 ≤ (2 * β) ^ 2 := by
  calc _ ≤ ∑ j, m.nm (z j - z' j) ^ 2 :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
    _ ≤ ∑ j, (2 * m.nm (z j) ^ 2 + 2 * m.nm (z' j) ^ 2) := by
        refine sum_le_sum fun j _ => ?_
        have h := pow_le_pow_left₀ (m.nm_nonneg _) (m.nm_sub (z j) (z' j)) 2
        nlinarith [sq_nonneg (m.nm (z j) - m.nm (z' j))]
    _ ≤ _ := by rw [sum_add_distrib, ← mul_sum, ← mul_sum]; nlinarith

/-- coefficients of s ≤ 2 B0, |z|,|z'| ≤ β, 2w·2B0 + 2β < q give (c - c') s = z - z' in R (w = 36: 72·2B0) -/
theorem chal_cancel_ring {w : ℕ} {T B0 β : ℝ} {q : ℕ} {c c' : R} (h : m.Ch w T c) (h' : m.Ch w T c')
    (s z z' : κ → R) (hβ : 0 ≤ β) (hz : ∑ j, m.nm (z j) ^ 2 ≤ β ^ 2)
    (hz' : ∑ j, m.nm (z' j) ^ 2 ≤ β ^ 2) (hs : ∀ j i, |(m.b.repr (s j) i : ℝ)| ≤ 2 * B0)
    (hq : ∀ j, m.Z q ((c - c') * s j - (z j - z' j)))
    (hW : 2 * w * (2 * B0) + 2 * β < q) (j) : (c - c') * s j = z j - z' j := by
  refine sub_eq_zero.1 (m.lift q _ (hq j) fun i => ?_)
  have hB : 0 ≤ 2 * B0 := (abs_nonneg _).trans (hs j i)
  have a1 := (m.l1_inf c (s j) _ (hs j) i).trans (mul_le_mul_of_nonneg_right h.l1 hB)
  have a2 := (m.l1_inf c' (s j) _ (hs j) i).trans (mul_le_mul_of_nonneg_right h'.l1 hB)
  have a3 := m.diff_sq z z' β hz hz' {j}
  rw [sum_singleton] at a3
  have a4 := (m.coord_le (z j - z' j) i).trans
    ((abs_le_of_sq_le_sq' a3 (by linarith)).2 : m.nm (z j - z' j) ≤ 2 * β)
  rw [sub_mul, map_sub, map_sub, Finsupp.sub_apply, Finsupp.sub_apply]
  push_cast
  rw [abs_le] at a1 a2 a4
  rw [abs_lt]; constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a4.1, a4.2]

omit [Fintype κ] in
/-- shared core of quad_lift_digit and quad_lift_bit: x arbitrary integral (no bound used), (c - c') x_j = u_j, sum |u_j|^2 <= U -/
theorem quad_lift_core {w : ℕ} {T H U : ℝ} {q : ℕ} {c c' : R} (hT : 0 ≤ T) (h : m.Ch w T c) (h' : m.Ch w T c')
    (hreg : ∀ x, (c - c') * x = 0 → x = 0) (Bk : Finset κ) (x u : κ → R) (g : R)
    (hu : ∀ j, (c - c') * x j = u j) (hU : ∑ j ∈ Bk, m.nm (u j) ^ 2 ≤ U)
    (hH : m.nm (g + m.st g) ≤ 2 * H)
    (hq : m.Z q (g + m.st g - 2 * ∑ j ∈ Bk, x j * m.st (x j)))
    (hW : 2 * (4 * √w * T * H + U) < q) :
    g + m.st g = 2 * ∑ j ∈ Bk, x j * m.st (x j) ∧ m.ct g = ∑ j ∈ Bk, m.sq (x j) := by
  set cb := c - c' with hcb
  have e : cb * (m.st cb * (g + m.st g - 2 * ∑ j ∈ Bk, x j * m.st (x j))) =
      cb * m.st cb * (g + m.st g) - (∑ j ∈ Bk, u j * m.st (u j) + ∑ j ∈ Bk, u j * m.st (u j)) := by
    have : ∑ j ∈ Bk, u j * m.st (u j) = cb * m.st cb * ∑ j ∈ Bk, x j * m.st (x j) := by
      rw [mul_sum]; exact sum_congr rfl fun j _ => by rw [← hu, map_mul]; ring
    rw [this]; ring
  have z0 : cb * (m.st cb * (g + m.st g - 2 * ∑ j ∈ Bk, x j * m.st (x j))) = 0 := by
    refine m.lift q _ ?_ fun i => ?_
    · obtain ⟨y, hy⟩ := hq
      exact ⟨cb * m.st cb * y, by rw [hy]; ring⟩
    have n1 : m.nm (m.st cb) ≤ 2 * √w := by
      rw [m.nm_congr (m.sq_st _)]
      have := m.nm_sub c c'; have := h.l2; have := h'.l2; linarith
    have n2 : m.nm (cb * m.st cb) ≤ 2 * T * (2 * √w) :=
      (m.op_sub h h' _).trans (mul_le_mul_of_nonneg_left n1 (by linarith))
    have a1 := (m.cs (cb * m.st cb) (g + m.st g) i).trans
      (mul_le_mul n2 hH (m.nm_nonneg _) ((m.nm_nonneg _).trans n2))
    have a2 : |(m.b.repr (∑ j ∈ Bk, u j * m.st (u j)) i : ℝ)| ≤ U := by
      rw [map_sum, Finsupp.finsetSum_apply]; push_cast
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun j _ => ?_).trans hU)
      have := m.cs (u j) (m.st (u j)) i
      rwa [m.nm_congr (m.sq_st _), ← pow_two] at this
    rw [e, map_sub, map_add, Finsupp.sub_apply, Finsupp.add_apply]
    push_cast
    rw [abs_le] at a1 a2
    rw [abs_lt]; constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
  have z1 := congrArg m.st (hreg _ z0)
  rw [map_mul, m.inv, map_zero] at z1
  have z2 := congrArg m.st (hreg _ z1)
  rw [m.inv, map_zero, sub_eq_zero] at z2
  refine ⟨z2, ?_⟩
  have z3 := congrArg m.ct z2
  rw [map_add, ct_st, two_mul, map_add, map_sum] at z3
  simp only [ct_sq] at z3
  omega

/-- digit block: ct g = Σ |s_j|^2 (w = 36: 4 √w = 24) -/
theorem quad_lift_digit {w : ℕ} {T H β N : ℝ} {q : ℕ} {c c' : R} (hT : 0 ≤ T) (hβ : 0 ≤ β) (hN : 0 ≤ N)
    (h : m.Ch w T c) (h' : m.Ch w T c')
    (hreg : ∀ x, (c - c') * x = 0 → x = 0) (Bk : Finset κ) (s z z' : κ → R) (g : R)
    (hz : ∑ j, m.nm (z j) ^ 2 ≤ β ^ 2) (hz' : ∑ j, m.nm (z' j) ^ 2 ≤ β ^ 2)
    (hu : ∀ j, (c - c') * s j = z j - z' j) (hH : m.nm (g + m.st g) ≤ 2 * H)
    (hq : m.Z q (g + m.st g - 2 * ∑ j ∈ Bk, s j * m.st (s j)))
    (hW : 2 * (4 * √w * T * H + 16 * β ^ 2 + 16 * T * β * √N + 4 * T ^ 2 * N) < q) :
    m.ct g = ∑ j ∈ Bk, m.sq (s j) := by
  refine (m.quad_lift_core hT h h' hreg Bk s _ g hu (m.diff_sq z z' β hz hz' Bk) hH hq ?_).2
  have : 0 ≤ 16 * T * β * √N := by positivity
  have : 0 ≤ 4 * T ^ 2 * N := by positivity
  nlinarith [sq_nonneg β]

/-- odd integers of mean square 1 are +-1 -/
theorem odd_pm {α : Type} (S : Finset α) (f : α → ℤ) (ho : ∀ a ∈ S, Odd (f a))
    (hs : ∑ a ∈ S, f a ^ 2 = S.card) : ∀ a ∈ S, f a = 1 ∨ f a = -1 := by
  have h1 : ∀ a ∈ S, (1 : ℤ) ≤ f a ^ 2 := fun a ha => by
    have : f a ≠ 0 := by rintro e; simpa [e] using ho a ha
    exact Int.add_one_le_of_lt (by positivity : 0 < f a ^ 2)
  have := (sum_eq_sum_iff_of_le h1).1 (by simp [hs])
  intro a ha
  exact mul_self_eq_one_iff.1 (by rw [← pow_two]; exact (this a ha).symm)

/-- bit block: with J the sum of the basis elements, 2 s_j - J in place of s_j, and ct g = number of cells ≤ N, all cells are bits -/
theorem quad_lift_bit {w : ℕ} {T H β N : ℝ} {q : ℕ} {c c' : R} (hT : 0 ≤ T) (hβ : 0 ≤ β)
    (h : m.Ch w T c) (h' : m.Ch w T c')
    (hreg : ∀ x, (c - c') * x = 0 → x = 0) (Bk : Finset κ) (s z z' : κ → R) (g J : R)
    (hJ : J = ∑ i, m.b i) (hN : (Bk.card : ℝ) * Fintype.card ι ≤ N)
    (hz : ∑ j, m.nm (z j) ^ 2 ≤ β ^ 2) (hz' : ∑ j, m.nm (z' j) ^ 2 ≤ β ^ 2)
    (hu : ∀ j, (c - c') * s j = z j - z' j) (hH : m.nm (g + m.st g) ≤ 2 * H)
    (hq : m.Z q (g + m.st g - 2 * ∑ j ∈ Bk, (2 * s j - J) * m.st (2 * s j - J)))
    (hW : 2 * (4 * √w * T * H + 16 * β ^ 2 + 16 * T * β * √N + 4 * T ^ 2 * N) < q)
    (hct : m.ct g = Bk.card * Fintype.card ι) :
    ∀ j ∈ Bk, ∀ i, m.b.repr (s j) i = 0 ∨ m.b.repr (s j) i = 1 := by
  classical
  have hJ1 : ∀ i, m.b.repr J i = 1 := by
    intro i; simp [hJ, Finsupp.finsetSum_apply, Finsupp.single_apply]
  have hJ2 : m.nm J ^ 2 = Fintype.card ι := by rw [nm_sq]; simp [sq, hJ1]
  have hJ0 := m.nm_nonneg J
  have hd := m.diff_sq z z' β hz hz' Bk
  have hJN : ∑ _j ∈ Bk, m.nm J ^ 2 ≤ N := by simpa [hJ2] using hN
  have hN0 : 0 ≤ N := le_trans (by positivity) hN
  have hcs : ∑ j ∈ Bk, m.nm (z j - z' j) * m.nm J ≤ 2 * β * √N := by
    apply abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    refine (sum_mul_sq_le_sq_mul_sq Bk _ _).trans ?_
    rw [mul_pow, Real.sq_sqrt hN0]
    exact mul_le_mul hd hJN (by positivity) (by positivity)
  have hU : ∑ j ∈ Bk, m.nm ((z j - z' j) + (z j - z' j) - (c - c') * J) ^ 2 ≤
      16 * β ^ 2 + 16 * T * β * √N + 4 * T ^ 2 * N := by
    calc _ ≤ ∑ j ∈ Bk, (4 * m.nm (z j - z' j) ^ 2 + 8 * T * (m.nm (z j - z' j) * m.nm J)
            + 4 * T ^ 2 * m.nm J ^ 2) := by
          refine sum_le_sum fun j _ => ?_
          have a := m.nm_sub ((z j - z' j) + (z j - z' j)) ((c - c') * J)
          have a2 := m.nm_add (z j - z' j) (z j - z' j)
          have a3 := m.op_sub h h' J
          have a4 : m.nm ((z j - z' j) + (z j - z' j) - (c - c') * J) ≤
            2 * m.nm (z j - z' j) + 2 * T * m.nm J := by linarith
          exact (pow_le_pow_left₀ (m.nm_nonneg _) a4 2).trans (le_of_eq (by ring))
      _ ≤ _ := by
          rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum]
          have := mul_le_mul_of_nonneg_left hcs (by positivity : 0 ≤ 8 * T)
          have := mul_le_mul_of_nonneg_left hJN (by positivity : 0 ≤ 4 * T ^ 2)
          nlinarith
  have k := (m.quad_lift_core hT h h' hreg Bk (fun j => 2 * s j - J) _ g
    (fun j => by rw [← hu j]; ring) hU hH hq (by linarith)).2
  have hr : ∀ j i, m.b.repr (2 * s j - J) i = 2 * m.b.repr (s j) i - 1 := by
    intro j i; rw [two_mul, two_mul]; simp [hJ1]
  have := odd_pm (Bk ×ˢ (univ : Finset ι)) (fun a => 2 * m.b.repr (s a.1) a.2 - 1)
    (fun a _ => ⟨m.b.repr (s a.1) a.2 - 1, by ring⟩) (by
      rw [sum_product, card_product]; push_cast
      rw [card_univ, ← hct, k]; simp only [sq, hr])
  intro j hj i
  have := this (j, i) (by simp [hj])
  simp only at this; omega

end Mdl

theorem constants_w36 : 2 * ((36 : ℕ) : ℝ) = 72 ∧ 4 * √((36 : ℕ) : ℝ) = 24 := by
  have : √((36 : ℕ) : ℝ) = 6 := by
    rw [show ((36 : ℕ) : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [this]; norm_num

/-- a coefficient of O + Y O is a signed sum of <= 2 coordinates, in the basis 1, Y^k + Y^-k of O (V = 1/Y) -/
theorem two_coords {R : Type} [CommRing R] (Y V : R) (h8 : Y ^ 8 = -1) (hV : V = -Y ^ 7)
    (a0 a1 a2 a3 b0 b1 b2 b3 : R) :
    (a0 + a1 * (Y + V) + a2 * (Y ^ 2 + V ^ 2) + a3 * (Y ^ 3 + V ^ 3)) +
      Y * (b0 + b1 * (Y + V) + b2 * (Y ^ 2 + V ^ 2) + b3 * (Y ^ 3 + V ^ 3)) =
    (a0 + b1) + (a1 + b0) * Y + (a2 + b1) * Y ^ 2 + (a3 + b2) * Y ^ 3 + b3 * Y ^ 4 + (-a3) * Y ^ 5
      + (-a2 - b3) * Y ^ 6 + (-a1 - b2) * Y ^ 7 := by
  subst hV
  linear_combination (a2 * Y ^ 6 - a3 * (Y ^ 13 - Y ^ 5) - b1 + b2 * Y ^ 7 - b3 * (Y ^ 14 - Y ^ 6)) * h8

/-! Instance: R = Z[X]/(X^d+1) -/
abbrev Rd (d : ℕ) := AdjoinRoot (X ^ d + 1 : ℤ[X])
section inst
variable (d : ℕ) [NeZero d]
lemma mon : (X ^ d + 1 : ℤ[X]).Monic := by
  simpa using monic_X_pow_add_C (1 : ℤ) (NeZero.ne d)
lemma deg : (X ^ d + 1 : ℤ[X]).natDegree = d := by
  simpa using natDegree_X_pow_add_C (n := d) (r := (1 : ℤ))
noncomputable def rt : Rd d := AdjoinRoot.root _
omit [NeZero d] in
lemma rt_pow : rt d ^ d = -1 := by
  have := AdjoinRoot.eval₂_root (X ^ d + 1 : ℤ[X])
  simp only [eval₂_add, eval₂_X_pow, eval₂_one] at this
  exact eq_neg_of_add_eq_zero_left this
noncomputable def ri : Rd d := -rt d ^ (d - 1)
lemma rt_ri : rt d * ri d = 1 := by
  rw [ri, mul_neg, ← pow_succ', Nat.sub_add_cancel (NeZero.one_le), rt_pow, neg_neg]
lemma ri_pow : ri d ^ d = -1 := by
  have : rt d ^ d * ri d ^ d = 1 := by rw [← mul_pow, rt_ri, one_pow]
  rw [rt_pow] at this; linear_combination -this
noncomputable def stR : Rd d →+* Rd d :=
  AdjoinRoot.lift (Int.castRingHom _) (ri d) (by simp [eval₂_add, eval₂_X_pow, ri_pow])
lemma st_rt : stR d (rt d) = ri d := AdjoinRoot.lift_root _
lemma st_ri : stR d (ri d) = rt d := by
  have := congrArg (stR d) (rt_ri d)
  rw [map_mul, st_rt, map_one] at this
  linear_combination rt d * this - stR d (ri d) * rt_ri d
noncomputable def bs : Module.Basis (Fin d) ℤ (Rd d) :=
  (AdjoinRoot.powerBasis' (mon d)).basis.reindex (finCongr (deg d))
lemma bs_eq (i : Fin d) : bs d i = rt d ^ (i : ℕ) := by
  simp [bs, rt]; rfl
lemma ct_pow (k : ℕ) (h0 : k ≠ 0) (hk : k < d) : (bs d).repr (rt d ^ k) 0 = 0 := by
  have := bs_eq d ⟨k, hk⟩
  simp only at this
  rw [← this, Module.Basis.repr_self, Finsupp.single_eq_of_ne]
  intro e; exact h0 (by simpa using congrArg Fin.val e.symm)
lemma pw (i k : ℕ) : rt d ^ (i + k) * ri d ^ i = rt d ^ k := by
  rw [pow_add, mul_right_comm, ← mul_pow, rt_ri, one_pow, one_mul]
lemma ct_bb (i j : Fin d) : (bs d).repr (bs d i * stR d (bs d j)) 0 = if i = j then 1 else 0 := by
  rw [bs_eq, bs_eq, map_pow, st_rt]
  have hi := i.2
  have hj := j.2
  rcases lt_trichotomy (i : ℕ) j with h | h | h
  · rw [if_neg (fun e => by simp [e] at h)]
    have e : rt d ^ (i : ℕ) * ri d ^ (j : ℕ) = -rt d ^ (d + i - j) := by
      have := pw d j (d + i - j)
      rw [show (j : ℕ) + (d + i - j) = d + i by omega, pow_add, rt_pow] at this
      linear_combination -this
    rw [e, map_neg, Finsupp.neg_apply, ct_pow d _ (by omega) (by omega), neg_zero]
  · rw [if_pos (Fin.ext h), h, ← mul_pow, rt_ri, one_pow]
    have : bs d 0 = 1 := by simp [bs_eq]
    rw [← this]; simp
  · rw [if_neg (fun e => by simp [e] at h)]
    have := pw d j (i - j)
    rw [show (j : ℕ) + (i - j) = i by omega] at this
    rw [this, ct_pow d _ (by omega) (by omega)]

/-- basis X^i, st : X -> 1/X, ct = constant coefficient -/
noncomputable def model : Mdl (Rd d) (Fin d) where
  b := bs d
  st := stR d
  inv x := by
    rw [← (bs d).sum_repr x]
    simp only [map_sum, map_zsmul, bs_eq, map_pow, st_rt, st_ri]
  ct := ((bs d).coord 0).toAddMonoidHom
  form x y := by
    have : x * stR d y = ∑ i, ∑ j, ((bs d).repr x i * (bs d).repr y j) • (bs d i * stR d (bs d j)) := by
      conv_lhs => rw [← (bs d).sum_repr x, ← (bs d).sum_repr y, map_sum, sum_mul_sum]
      simp only [map_zsmul, smul_mul_smul_comm]
    rw [this]
    simp only [map_sum, map_zsmul]
    simp [ct_bb]
  unit i := by rw [bs_eq, map_pow, st_rt, ← mul_pow, rt_ri, one_pow]
end inst

/-- d a power of two: R is a domain, so c != c' gives hreg -/
theorem dom (k : ℕ) : IsDomain (Rd (2 ^ k)) := by
  have e : (X ^ 2 ^ k + 1 : ℤ[X]) = cyclotomic (2 ^ (k + 1)) ℤ := by
    rw [cyclotomic_prime_pow_eq_geom_sum Nat.prime_two]; simp [sum_range_succ, add_comm]
  apply AdjoinRoot.isDomain_of_prime
  rw [e]; exact (cyclotomic.irreducible (by positivity)).prime
theorem hreg_of_ne (k : ℕ) (c c' : Rd (2 ^ k)) (h : c ≠ c') (x) (hx : (c - c') * x = 0) : x = 0 :=
  haveI := dom k
  (mul_eq_zero.1 hx).resolve_left (sub_ne_zero.2 h)

/-- Instance: R = Z[X]/(X^128+1), weight 36: (c - c') s = z - z' in R; digit blocks: ct g = |s|^2; bit blocks with ct g = number of cells: bits. -/
theorem chal_cancel_lift {κ : Type} [Fintype κ] {T B0 β H N : ℝ} {q : ℕ} {c c' : Rd (2 ^ 7)}
    (hT : 0 ≤ T) (hβ : 0 ≤ β) (hne : c ≠ c')
    (h : (model _).Ch 36 T c) (h' : (model _).Ch 36 T c') (s z z' : κ → Rd (2 ^ 7))
    (hz : ∑ j, (model _).nm (z j) ^ 2 ≤ β ^ 2) (hz' : ∑ j, (model _).nm (z' j) ^ 2 ≤ β ^ 2)
    (hs : ∀ j i, |((bs _).repr (s j) i : ℝ)| ≤ 2 * B0)
    (hq : ∀ j, (model _).Z q ((c - c') * s j - (z j - z' j)))
    (hW1 : 72 * (2 * B0) + 2 * β < q)
    (hW2 : 2 * (24 * T * H + 16 * β ^ 2 + 16 * T * β * √N + 4 * T ^ 2 * N) < q)
    (Bk : Finset κ) (hN : (Bk.card : ℝ) * 128 ≤ N) (g : Rd (2 ^ 7))
    (hH : (model _).nm (g + stR _ g) ≤ 2 * H) :
    (∀ j, (c - c') * s j = z j - z' j) ∧
    ((model _).Z q (g + stR _ g - 2 * ∑ j ∈ Bk, s j * stR _ (s j)) →
      (bs _).repr g 0 = ∑ j ∈ Bk, ∑ i, (bs _).repr (s j) i ^ 2) ∧
    ((model _).Z q (g + stR _ g - 2 * ∑ j ∈ Bk, (2 * s j - ∑ i, bs _ i) * stR _ (2 * s j - ∑ i, bs _ i)) →
      (bs _).repr g 0 = Bk.card * 128 →
      ∀ j ∈ Bk, ∀ i, (bs _).repr (s j) i = 0 ∨ (bs _).repr (s j) i = 1) := by
  have k := (model _).chal_cancel_ring h h' s z z' hβ hz hz' hs hq (by rw [constants_w36.1]; exact hW1)
  have r := hreg_of_ne 7 c c' hne
  refine ⟨k, fun e => ?_, fun e hc => ?_⟩
  · exact (model _).quad_lift_digit hT hβ (le_trans (by positivity) hN) h h' r Bk s z z' g hz hz' k hH e
      (by rw [constants_w36.2]; exact hW2)
  · exact (model _).quad_lift_bit (N := N) hT hβ h h' r Bk s z z' g _ rfl
      (by rw [Fintype.card_fin]; exact_mod_cast hN) hz hz' k hH e
      (by rw [constants_w36.2]; exact hW2) (by rw [Fintype.card_fin]; exact_mod_cast hc)

/-- The layout of Section F: q = 2^40 + 141, Ω = 14, columns of 390 rows, and upper bounds on
η (2^24.56), β (2^15.54) and H (2^28.56). Here (W1) and (W2) hold. -/
theorem chal_cancel_lift_layout {c c' : Rd (2 ^ 7)} (hne : c ≠ c')
    (h : (model _).Ch 36 14 c) (h' : (model _).Ch 36 14 c') (s z z' : Fin 390 → Rd (2 ^ 7))
    (hz : ∑ j, (model _).nm (z j) ^ 2 ≤ 48000 ^ 2) (hz' : ∑ j, (model _).nm (z' j) ^ 2 ≤ 48000 ^ 2)
    (hs : ∀ j i, |((bs _).repr (s j) i : ℝ)| ≤ 160 * 25000000)
    (hq : ∀ j, (model _).Z (2 ^ 40 + 141) ((c - c') * s j - (z j - z' j)))
    (Bk : Finset (Fin 390)) (g : Rd (2 ^ 7)) (hH : (model _).nm g ≤ 400000000) :
    ((model _).Z (2 ^ 40 + 141) (g + stR _ g - 2 * ∑ j ∈ Bk, s j * stR _ (s j)) →
      (bs _).repr g 0 = ∑ j ∈ Bk, ∑ i, (bs _).repr (s j) i ^ 2) ∧
    ((model _).Z (2 ^ 40 + 141)
        (g + stR _ g - 2 * ∑ j ∈ Bk, (2 * s j - ∑ i, bs _ i) * stR _ (2 * s j - ∑ i, bs _ i)) →
      (bs _).repr g 0 = Bk.card * 128 →
      ∀ j ∈ Bk, ∀ i, (bs _).repr (s j) i = 0 ∨ (bs _).repr (s j) i = 1) := by
  have hN : √(224 ^ 2 : ℝ) = 224 := Real.sqrt_sq (by norm_num)
  have hB : (Bk.card : ℝ) ≤ 390 := by exact_mod_cast (card_le_univ Bk).trans_eq (Fintype.card_fin _)
  refine (chal_cancel_lift (B0 := 80 * 25000000) (H := 400000000) (N := 224 ^ 2) (by norm_num) (by norm_num) hne h h'
    s z z' hz hz' (fun j i => (hs j i).trans (by norm_num)) hq (by norm_num) (by rw [hN]; norm_num) Bk
    (by linarith) g ?_).2
  have := (model (2 ^ 7)).nm_add g (stR _ g)
  have e : (model (2 ^ 7)).nm (stR _ g) = (model _).nm g := (model _).nm_congr ((model _).sq_st g)
  linarith

/-- n copies of x st(x) form a self-conjugate element with small coefficients -/
lemma Mdl.block {R ι κ : Type} [CommRing R] [Fintype ι] [Fintype κ] (m : Mdl R ι) (q : ℕ) (x : R) {B : ℝ}
    (hx : m.nm x ^ 2 ≤ B) : m.nm (∑ _j : κ, x * m.st x) ^ 2 ≤ Fintype.card ι * (Fintype.card κ * B) ^ 2 ∧
      m.Z q (∑ _j : κ, x * m.st x + m.st (∑ _j : κ, x * m.st x) - 2 * ∑ _j : κ, x * m.st x) := by
  refine ⟨?_, 0, by simp only [map_sum, map_mul, m.inv, mul_comm (m.st x)]; ring⟩
  rw [m.nm_sq, Mdl.sq, ← card_univ (α := ι), ← nsmul_eq_mul]; push_cast
  refine sum_le_card_nsmul _ _ _ fun i _ => ?_
  have := m.cs x (m.st x) i
  rw [m.nm_congr (m.sq_st x), ← pow_two] at this
  rw [map_sum, Finsupp.finsetSum_apply, sum_const, card_univ, nsmul_eq_mul, ← sq_abs]
  push_cast
  rw [abs_mul, Nat.abs_cast]
  exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (this.trans hx) (Nat.cast_nonneg _)) 2

lemma Mdl.sq_sign {R ι : Type} [CommRing R] [Fintype ι] (m : Mdl R ι) (k : ι) :
    m.sq (2 * m.b k - ∑ i, m.b i) = Fintype.card ι := by
  classical
  rw [Mdl.sq, sum_congr rfl (g := fun _ => 1) fun i _ => ?_]
  · simp
  · rw [two_mul]
    by_cases h : k = i <;> simp [Finsupp.finsetSum_apply, Finsupp.single_apply, h]

/-- The hypotheses of chal_cancel_lift_layout hold together, with the challenges 1 and X, the column of 390 ones and
the block of all rows. The premises of the digit case hold for g, and those of the bit case for g'. -/
theorem layout_meets : ∃ (c c' g g' : Rd (2 ^ 7)) (s z z' : Fin 390 → Rd (2 ^ 7)), c ≠ c' ∧
    (model _).Ch 36 14 c ∧ (model _).Ch 36 14 c' ∧ (∀ j, s j = 1) ∧
    ∑ j, (model _).nm (z j) ^ 2 ≤ 48000 ^ 2 ∧ ∑ j, (model _).nm (z' j) ^ 2 ≤ 48000 ^ 2 ∧
    (∀ j i, |((bs _).repr (s j) i : ℝ)| ≤ 160 * 25000000) ∧
    (∀ j, (model _).Z (2 ^ 40 + 141) ((c - c') * s j - (z j - z' j))) ∧
    ((model _).nm g ≤ 400000000 ∧ (model _).Z (2 ^ 40 + 141) (g + stR _ g - 2 * ∑ j, s j * stR _ (s j))) ∧
    (model _).nm g' ≤ 400000000 ∧ (model _).Z (2 ^ 40 + 141)
      (g' + stR _ g' - 2 * ∑ j, (2 * s j - ∑ i, bs _ i) * stR _ (2 * s j - ∑ i, bs _ i)) ∧
    (bs _).repr g' 0 = (univ : Finset (Fin 390)).card * 128 := by
  obtain ⟨m, hm⟩ : ∃ m, m = model (2 ^ 7) := ⟨_, rfl⟩
  have b0 : m.b 0 = 1 := by rw [hm]; exact (bs_eq _ 0).trans (pow_zero _)
  have ct : ∀ x, m.b.repr x 0 = m.ct x := fun x => by rw [m.coord, b0, map_one, mul_one]
  have nb : ∀ i, m.nm (m.b i) ^ 2 = 1 := fun i => by rw [m.nm_sq, m.sq_b, Int.cast_one]
  have ns : ∀ i, ∑ _j : Fin 390, m.nm (m.b i) ^ 2 ≤ 48000 ^ 2 := fun i => by
    rw [nb, sum_const, card_univ, Fintype.card_fin]; norm_num
  have key := fun x (hx : m.nm x ^ 2 ≤ 128) => (m.block (κ := Fin 390) (2 ^ 40 + 141) x hx).imp_left fun h =>
    (abs_le_of_sq_le_sq' (b := 400000000) (h.trans (by rw [Fintype.card_fin, Fintype.card_fin]; norm_num))
      (by norm_num)).2
  have sy := m.sq_sign 0
  rw [Fintype.card_fin] at sy
  have k := key _ (by rw [m.nm_sq, sy]; norm_num)
  have c : ∀ i, |(m.b.repr (m.b 0) i : ℝ)| ≤ 160 * 25000000 := fun i =>
    (m.coord_le _ i).trans (by nlinarith [nb 0, m.nm_nonneg (m.b 0)])
  have t : m.b.repr (∑ _j : Fin 390, (2 * m.b 0 - ∑ i, m.b i) * m.st (2 * m.b 0 - ∑ i, m.b i)) 0
      = (univ : Finset (Fin 390)).card * 128 := by
    rw [ct, map_sum, m.ct_sq, sy, sum_const, nsmul_eq_mul]; rfl
  have z : m.Z (2 ^ 40 + 141) ((m.b 0 - m.b 1) * m.b 0 - (m.b 0 - m.b 1)) := ⟨0, by rw [b0]; ring⟩
  have k' := key _ (by rw [nb 0]; norm_num)
  have ne : m.b 0 ≠ m.b 1 := m.b.injective.ne (by decide)
  subst hm
  exact ⟨_, _, _, _, _, _, _, ne, Mdl.ch_basis _ (by norm_num) (by norm_num) _,
    Mdl.ch_basis _ (by norm_num) (by norm_num) _, fun _ => b0, ns 0, ns 1, fun _ => c, fun _ => z, k', k.1, k.2, t⟩

/-! Second moment, with one sign per polynomial and one per power in each layer -/
section mom
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
def sgn (b : Bool) : ℝ := if b then -1 else 1
def bt (b : Bool) : ℝ := if b then 1 else 0
/-- the challenges of a layer with n polynomials of degree below D: signs ε_i, signs ε'_t, bits β_(i,t) -/
abbrev LC (n D : ℕ) := (Fin n → Bool) × (Fin D → Bool) × (Fin n × Fin D → Bool)
/-- the coefficient ε_i ε'_t β_(i,t) -/
def xv {n D : ℕ} (o : LC n D) (k : Fin n × Fin D) : ℝ := sgn (o.1 k.1) * sgn (o.2.1 k.2) * bt (o.2.2 k)

lemma sum_upd {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] (j : α) (f : (α → β) → ℝ) :
    (Fintype.card β : ℝ) * ∑ b, f b = ∑ b, ∑ x, f (Function.update b j x) := by
  have inv : Function.Involutive (fun p : (α → β) × β => (Function.update p.1 j p.2, p.1 j)) := by
    rintro ⟨b, x⟩; simp
  have := Equiv.sum_comp inv.toPerm (fun p => f p.1)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at this
  simp only [Function.Involutive.coe_toPerm] at this
  rw [this, Finset.mul_sum]
  simp

lemma sgn_orth {α : Type*} [Fintype α] [DecidableEq α] (i i' : α) :
    ∑ e : α → Bool, sgn (e i) * sgn (e i') = if i = i' then (Fintype.card (α → Bool) : ℝ) else 0 := by
  split_ifs with h
  · subst h
    have : ∀ b, sgn b * sgn b = 1 := fun b => by cases b <;> simp [sgn]
    simp [this]
  · have := sum_upd (β := Bool) i (fun e => sgn (e i) * sgn (e i'))
    have h2 : ∑ x : Bool, sgn x = 0 := by simp [sgn]
    simp only [Function.update_self, Function.update_of_ne (Ne.symm h), ← sum_mul, h2, zero_mul,
      sum_const_zero, Fintype.card_bool, Nat.cast_ofNat] at this
    linarith

lemma bt_half {α : Type*} [Fintype α] [DecidableEq α] (i : α) :
    ∑ e : α → Bool, bt (e i) * bt (e i) = (Fintype.card (α → Bool) : ℝ) * (1 / 2) := by
  have := sum_upd (β := Bool) i (fun e => bt (e i) * bt (e i))
  have h2 : ∑ x : Bool, bt x * bt x = 1 := by simp [bt]
  simp only [Function.update_self, h2, sum_const, card_univ, nsmul_eq_mul, Fintype.card_bool,
    Nat.cast_ofNat] at this
  linarith

lemma one_layer {n D : ℕ} (v : Fin n × Fin D → V) :
    ∑ o : LC n D, ‖∑ k, xv o k • v k‖ ^ 2 = Fintype.card (LC n D) * (1 / 2 * ∑ k, ‖v k‖ ^ 2) := by
  have h : ∀ k k', ∑ o : LC n D, xv o k * xv o k' =
      if k = k' then (Fintype.card (LC n D) : ℝ) * (1 / 2) else 0 := by
    intro k k'
    have e : ∑ o : LC n D, xv o k * xv o k' = (∑ e : Fin n → Bool, sgn (e k.1) * sgn (e k'.1)) *
        ((∑ e : Fin D → Bool, sgn (e k.2) * sgn (e k'.2)) *
          ∑ e : Fin n × Fin D → Bool, bt (e k) * bt (e k')) := by
      rw [Fintype.sum_prod_type, sum_mul_sum, sum_mul]
      refine sum_congr rfl fun a _ => ?_
      rw [Fintype.sum_prod_type, mul_sum]
      refine sum_congr rfl fun b _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun c _ => by simp only [xv]; ring
    rw [e, sgn_orth, sgn_orth]
    by_cases hk : k = k'
    · subst hk
      simp only [if_true, bt_half, Fintype.card_prod (Fin n → Bool), Fintype.card_prod (Fin D → Bool), Nat.cast_mul]
      ring
    · rw [if_neg hk]
      by_cases h1 : k.1 = k'.1
      · rw [if_neg (fun h2 => hk (Prod.ext h1 h2))]; simp
      · rw [if_neg h1]; simp
  simp only [← real_inner_self_eq_norm_sq, sum_inner, inner_sum, real_inner_smul_left,
    real_inner_smul_right, ← mul_assoc]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_comm]
  simp only [← sum_mul, h]
  simp

/-- layers (n, D), outermost first -/
def Ix : List (ℕ × ℕ) → Type
  | [] => Unit
  | l :: L => Fin l.1 × Ix L
def Cn : List (ℕ × ℕ) → Type
  | [] => Unit
  | l :: L => LC l.1 l.2 × Cn L
instance ixF : ∀ L, Fintype (Ix L)
  | [] => inferInstanceAs (Fintype Unit)
  | l :: L => haveI := ixF L; inferInstanceAs (Fintype (Fin l.1 × Ix L))
instance cnF : ∀ L, Fintype (Cn L)
  | [] => inferInstanceAs (Fintype Unit)
  | l :: L => haveI := cnF L; inferInstanceAs (Fintype (LC l.1 l.2 × Cn L))
/-- y, layer by layer: sum_j a_j(T) y_j, a_j = sum_t ε_j ε'_t β_(j,t) T^t -/
noncomputable def yy (T : V → V) : ∀ L, Cn L → (Ix L → V) → V
  | [], _, s => s ()
  | l :: L, c, s => ∑ k : Fin l.1 × Fin l.2,
      xv c.1 k • T^[(k.2 : ℕ)] (yy T L c.2 fun i => s (k.1, i))

/-- E|y|^2 = |s|^2 prod (D_l/2), T norm-preserving (the shift on unreduced polynomials) -/
theorem moment (T : V → V) (hT : ∀ x, ‖T x‖ = ‖x‖) : ∀ (L) (s : Ix L → V),
    ∑ c : Cn L, ‖yy T L c s‖ ^ 2 =
      Fintype.card (Cn L) * ((L.map fun l => (l.2 : ℝ) / 2).prod * ∑ i, ‖s i‖ ^ 2)
  | [], s => by
    show ∑ _c : Unit, ‖s ()‖ ^ 2 = Fintype.card Unit * (_ * ∑ i : Unit, ‖s i‖ ^ 2)
    simp
  | l :: L, s => by
    have hi : ∀ (t : ℕ) x, ‖T^[t] x‖ = ‖x‖ := by
      intro t; induction t with
      | zero => simp
      | succ t ih => intro x; rw [Function.iterate_succ_apply, ih, hT]
    have h1 : (Fintype.card (Cn (l :: L)) : ℝ) =
        Fintype.card (LC l.1 l.2) * Fintype.card (Cn L) := by
      rw [← Nat.cast_mul, ← Fintype.card_prod]; rfl
    have h2 := Fintype.sum_prod_type_right
      (fun c : LC l.1 l.2 × Cn L => ‖yy T (l :: L) c s‖ ^ 2)
    have h3 := Fintype.sum_prod_type (fun i : Fin l.1 × Ix L => ‖s i‖ ^ 2)
    refine h2.trans ?_
    rw [h1, show ∑ i, ‖s i‖ ^ 2 = _ from h3]
    simp only [yy, one_layer, hi]
    rw [← mul_sum, ← mul_sum, sum_comm]
    simp only [moment T hT L]
    rw [Fintype.sum_prod_type]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum, List.map_cons,
      List.prod_cons]
    ring
end mom

end NormLiftMoment
#print axioms NormLiftMoment.chal_cancel_lift
#print axioms NormLiftMoment.Mdl.chal_cancel_ring
#print axioms NormLiftMoment.Mdl.quad_lift_digit
#print axioms NormLiftMoment.Mdl.quad_lift_bit
#print axioms NormLiftMoment.two_coords
#print axioms NormLiftMoment.chal_cancel_lift_layout
#print axioms NormLiftMoment.Mdl.ch_basis
#print axioms NormLiftMoment.moment
#print axioms NormLiftMoment.layout_meets
