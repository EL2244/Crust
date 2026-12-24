import LeftoverHashInstance

/-! The leftover hash for R_q = F x F'. -/
set_option linter.unusedSectionVars false
open Finset Function Matrix
namespace ListRejectionSig.ListSignerMasking

section Mass
variable {K X1 X2 S Y : Type*} [Fintype K] [Fintype X1] [Fintype X2] [Nonempty X2] [Fintype S] [Fintype Y]
  [DecidableEq Y] [AddCommGroup Y]

/-- the pass mass of Rand fluctuates only by the collision weight of r1, when the r2-box packs the grid -/
theorem mass_var {μ : K → ℝ} (hμ : IsLaw μ) (t : K → Y) (hh : K → X1 → Y) (ι : X2 → Y) {T : Finset Y}
    (hT : T.Nonempty) (tile : ∀ w x x', w + ι x ∈ T → w + ι x' ∈ T → x = x')
    (bad : X1 → X1 → ℝ) (hb0 : ∀ x x', 0 ≤ bad x x')
    (hb : ∀ x x', 1 ≤ bad x x' ∨ ∀ u, ∑ k, μ k * ind (hh k x' - hh k x) u = 1 / Fintype.card Y)
    (p1 : X1 → ℝ) (P : (X1 × X2) × S → ℝ) (P0 : ∀ z, 0 ≤ P z)
    (hP : ∀ x : X1 × X2, ∑ y, P (x, y) ≤ p1 x.1 / Fintype.card X2) {c0 : ℝ} (c1 : 1 ≤ c0)
    (c2 : Fintype.card Y / (T.card * Fintype.card X2 : ℝ) ≤ c0) :
    ∑ k, μ k * ∑ b, unif Y b * mdev (shiftT b T) (fun x => t k + (hh k x.1 + ι x.2)) P ^ 2
      ≤ c0 ^ 2 * ∑ x, ∑ x', p1 x * p1 x' * bad x x' := by
  classical
  have hν := unifOn_isLaw hT
  have hN : (0 : ℝ) < Fintype.card Y := by positivity
  have h2 : (0 : ℝ) < Fintype.card X2 := by positivity
  have hc : (0 : ℝ) < T.card := by have := hT.card_pos; positivity
  have q0 : ∀ x, 0 ≤ ∑ y, P (x, y) := fun x => sum_nonneg fun _ _ => P0 _
  have := pair_var hμ t hh bad hb0 hb
    (fun x w => ∑ x2, (∑ y, P ((x, x2), y)) * (Fintype.card Y * unifOn T (w + ι x2) - 1))
    (fun x => by
      rw [sum_comm]
      refine sum_eq_zero fun x2 _ => ?_
      have : ∑ w, unifOn T (w + ι x2) = 1 := (Equiv.sum_comp (Equiv.addRight (ι x2)) (unifOn T)).trans hν.sum
      rw [← mul_sum, sum_sub_distrib, ← mul_sum, this]; simp)
    (fun x => c0 * p1 x) (fun x w => by
      have p0 : 0 ≤ p1 x / Fintype.card X2 := (q0 _).trans (hP (x, Classical.arbitrary _))
      have p0' : 0 ≤ p1 x := by rwa [le_div_iff₀ h2, zero_mul] at p0
      have u1 : ∑ x2, unifOn T (w + ι x2) ≤ 1 / T.card := by
        simp only [unifOn]
        rw [← sum_filter, sum_const, nsmul_eq_mul]
        refine mul_le_of_le_one_left (by positivity) ?_
        exact_mod_cast card_le_one.mpr fun a ha b hb => tile w a b (mem_filter.mp ha).2 (mem_filter.mp hb).2
      have a0 : 0 ≤ ∑ x2, (∑ y, P ((x, x2), y)) * (Fintype.card Y * unifOn T (w + ι x2)) :=
        sum_nonneg fun _ _ => mul_nonneg (q0 _) (mul_nonneg hN.le (hν.nonneg _))
      have a1 : ∑ x2, (∑ y, P ((x, x2), y)) * (Fintype.card Y * unifOn T (w + ι x2)) ≤ c0 * p1 x :=
        calc _ ≤ ∑ x2, p1 x / Fintype.card X2 * (Fintype.card Y * unifOn T (w + ι x2)) :=
              sum_le_sum fun x2 _ => mul_le_mul_of_nonneg_right (hP (x, x2)) (mul_nonneg hN.le (hν.nonneg _))
          _ ≤ p1 x / Fintype.card X2 * (Fintype.card Y * (1 / T.card)) := by
              rw [← mul_sum, ← mul_sum]; gcongr
          _ = Fintype.card Y / (T.card * Fintype.card X2 : ℝ) * p1 x := by field_simp
          _ ≤ _ := by gcongr
      have b0 : 0 ≤ ∑ x2, ∑ y, P ((x, x2), y) := sum_nonneg fun _ _ => q0 _
      have b1 : ∑ x2, ∑ y, P ((x, x2), y) ≤ p1 x :=
        (sum_le_sum fun x2 _ => hP (x, x2)).trans (le_of_eq (by simp; field_simp))
      simp only [mul_sub, sum_sub_distrib, mul_one]
      rw [abs_le]; constructor <;> nlinarith)
  refine le_trans (le_of_eq ?_) (this.trans (le_of_eq ?_))
  · refine sum_congr rfl fun k _ => congrArg _ (sum_congr rfl fun b _ => ?_)
    congr 2
    simp only [mdev, Fintype.sum_prod_type, ← sum_mul, unifOn_shift]
    refine sum_congr rfl fun x _ => sum_congr rfl fun x2 _ => ?_
    congr 4; abel
  · simp only [mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
end Mass

section ProductRing
variable {F F' a c X X1 X2 S I Ω : Type*} [Field F] [Fintype F] [DecidableEq F] [Field F'] [Fintype F']
  [DecidableEq F'] [Fintype a] [DecidableEq a] [Fintype c] [DecidableEq c] [Fintype X] [Fintype X1] [Fintype X2]
  [Nonempty X2] [Fintype S] [Fintype I] [Nonempty I] [Fintype Ω]

local notation "Y" => (c → F) × (c → F')
local notation "K" => Matrix c a F × Matrix c a F'

/-- Q = q^n + n (q^(n/2) + q^(n/2)) = q^n (1 + 2 n q^(-n/2)) -/
def Qtwo (F F' c : Type*) [Fintype (c → F)] [Fintype (c → F')] (n : ℝ) : ℝ :=
  Fintype.card (c → F) * Fintype.card (c → F') + n * (Fintype.card (c → F) + Fintype.card (c → F'))

/-- at most n points of Bx in each class of pi -/
def Fib {X Z : Type*} [DecidableEq Z] (π : X → Z) (Bx : Finset X) (n : ℝ) : Prop :=
  ∀ x ∈ Bx, ((Bx.filter fun x' => π x' = π x).card : ℝ) ≤ n

theorem col_two (π : X → (a → F) × (c → F)) (π' : X → (a → F') × (c → F')) (Bx : Finset X) {n : ℝ}
    (h0 : Fib (fun x => (π x, π' x)) Bx 1) (h1 : Fib π Bx n) (h2 : Fib π' Bx n) (p : X → ℝ)
    (hp : ∀ x, x ∉ Bx → p x = 0) :
    Fintype.card (c → F) * Fintype.card (c → F') * colp (fun x => (π x, π' x)) p
        + Fintype.card (c → F) * colp π p + Fintype.card (c → F') * colp π' p
      ≤ Qtwo F F' c n * ∑ x, p x ^ 2 := by
  have a0 := colp_fibre _ Bx 1 h0 p hp
  have a1 := colp_fibre _ Bx n h1 p hp
  have a2 := colp_fibre _ Bx n h2 p hp
  calc _ ≤ Fintype.card (c → F) * Fintype.card (c → F') * (1 * ∑ x, p x ^ 2)
        + Fintype.card (c → F) * (n * ∑ x, p x ^ 2) + Fintype.card (c → F') * (n * ∑ x, p x ^ 2) := by gcongr
    _ = _ := by unfold Qtwo; ring

/-- the off-diagonal step of the leftover hash -/
theorem mom_two (π : X → (a → F) × (c → F)) (π' : X → (a → F') × (c → F')) (Bx : Finset X) {n : ℝ}
    (h0 : Fib (fun x => (π x, π' x)) Bx 1) (h1 : Fib π Bx n) (h2 : Fib π' Bx n) (t : K → Y) :
    Mom (μ2 F F' a c) (fun k x => t k + (k.1 *ᵥ (π x).1 + (π x).2, k.2 *ᵥ (π' x).1 + (π' x).2))
      (Bx : Set X) (Qtwo F F' c n) := fun p p0 pB =>
  (mom2_two π π' t p p0).trans (col_two π π' Bx h0 h1 h2 p pB)

theorem Qtwo_pos {n : ℝ} (hn : 0 ≤ n) : 0 < Qtwo F F' c n := by unfold Qtwo; positivity

/-- data of Rand: r = (r1, r2) in X1 x X2, residues mod the two primes, grid T -/
structure Geo (π : X1 → a → F) (π' : X1 → a → F') (ι : X2 → Y) (T : Finset Y) (n n1 c0 : ℝ) : Prop where
  T0 : T.Nonempty
  n0 : 0 ≤ n
  inj : Fib (fun x : X1 × X2 => ((π x.1, (ι x.2).1), (π' x.1, (ι x.2).2))) univ 1
  fib : Fib (fun x : X1 × X2 => (π x.1, (ι x.2).1)) univ n
  fib' : Fib (fun x : X1 × X2 => (π' x.1, (ι x.2).2)) univ n
  fib1 : Fib π univ n1
  fib1' : Fib π' univ n1
  tile : ∀ w x x', w + ι x ∈ T → w + ι x' ∈ T → x = x'
  c1 : 1 ≤ c0
  c2 : Fintype.card (Y) / (T.card * Fintype.card X2 : ℝ) ≤ c0

/-- rk = t + A r1 + r2 -/
def rkOf (π : X1 → a → F) (π' : X1 → a → F') (ι : X2 → Y) (k : K) (t : Y) (x : X1 × X2) : Y :=
  t + ((k.1 *ᵥ π x.1, k.2 *ᵥ π' x.1) + ι x.2)

/-- eps_U for N keys -/
noncomputable def epsL (s pmin Xb Q V prand N : ℝ) : ℝ :=
  (3 / 2) * (bal s Xb (N * Q) / pmin + Real.sqrt (N * V)) / prand

variable {π : X1 → a → F} {π' : X1 → a → F'} {ι : X2 → (c → F) × (c → F')} {T : Finset ((c → F) × (c → F'))}
  {n n1 c0 s pmin Xb κ : ℝ} {om P : (X1 × X2) × S → ℝ} {m : S → ℝ} {p1 : X1 → ℝ} {ω : Ω → ℝ}

theorem leftover_general (G : Geo π π' ι T n n1 c0) (h : Ord s pmin Xb om P m Set.univ)
    (hP : ∀ x : X1 × X2, ∑ y, P (x, y) ≤ p1 x.1 / Fintype.card X2) (hω : IsLaw ω) (t : I → K → Ω → Y)
    (hκ : 0 < κ) (θ : K × Y → ℝ) (h0 : ∀ v, 0 ≤ θ v) (h1 : ∀ v, θ v ≤ κ)
    (h2 : ∑ v : K × Y, μ2 F F' a c v.1 * unif Y v.2 * θ v = 1) :
    ∑ v : K × Y, μ2 F F' a c v.1 * unif Y v.2 * θ v *
        ∑ o, ω o * ⨆ i, dU (shiftT v.2 T) (rkOf π π' ι v.1 (t i v.1 o)) P
      ≤ epsL s pmin Xb (Qtwo F F' c n) (c0 ^ 2 * (2 * n1 * ∑ x, p1 x ^ 2)) (∑ z, P z) (Fintype.card I * κ) := by
  have hμ : IsLaw (μ2 F F' a c) := μ2_isLaw
  have one : ∀ o, ∑ k, μ2 F F' a c k * ∑ b, unif Y b * θ (k, b) *
        ⨆ i, dU (shiftT b T) (rkOf π π' ι k (t i k o)) P
      ≤ epsL s pmin Xb (Qtwo F F' c n) (c0 ^ 2 * (2 * n1 * ∑ x, p1 x ^ 2)) (∑ z, P z) (Fintype.card I * κ) := by
    intro o
    refine leftover_theta' h hμ.nonneg hκ (Qtwo_pos G.n0) G.T0 (fun k b => θ (k, b)) (fun _ _ => h0 _)
      (fun _ _ => h1 _) ?_ (fun i k => rkOf π π' ι k (t i k o)) (fun i => ?_) (fun i P' p0 pp => ?_)
    · rw [Fintype.sum_prod_type] at h2
      simpa only [mul_assoc, ← mul_sum] using h2.le
    · have := mom_two (fun x : X1 × X2 => (π x.1, (ι x.2).1)) (fun x => (π' x.1, (ι x.2).2)) univ
        G.inj G.fib G.fib' (fun k => t i k o)
      rw [coe_univ] at this
      exact this
    · refine (mass_var hμ (fun k => t i k o) (fun k x => (k.1 *ᵥ π x, k.2 *ᵥ π' x)) ι G.T0 G.tile
        (fun x x' => ind (π x) (π x') + ind (π' x) (π' x'))
        (fun _ _ => add_nonneg (ind_nonneg _ _) (ind_nonneg _ _)) (fun x x' => ?_) p1 P' p0
        (fun x => (sum_le_sum fun y _ => pp _).trans (hP x)) G.c1 G.c2).trans
        (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
      · by_cases e : π x = π x'
        · left; have := ind_nonneg (π' x) (π' x'); rw [show ind (π x) (π x') = 1 by simp [ind, e]]; linarith
        by_cases e' : π' x = π' x'
        · left; have := ind_nonneg (π x) (π x'); rw [show ind (π' x) (π' x') = 1 by simp [ind, e']]; linarith
        refine Or.inr fun u => ?_
        have o1 := one_point (c := c) (π x' - π x) (sub_ne_zero.mpr (Ne.symm e)) 0 u.1
        have o2 := one_point (c := c) (π' x' - π' x) (sub_ne_zero.mpr (Ne.symm e')) 0 u.2
        rw [Fintype.card_prod, Nat.cast_mul, ← one_div_mul_one_div, ← o1, ← o2, sum_mul_sum,
          Fintype.sum_prod_type]
        refine sum_congr rfl fun A _ => sum_congr rfl fun A' _ => ?_
        simp only [μ2, ind, Prod.ext_iff, Prod.fst_sub, Prod.snd_sub, mulVec_sub, add_zero, ite_and]
        split_ifs <;> simp
      · have a1 := colp_fibre π univ n1 G.fib1 p1 (fun x hx => absurd (mem_univ x) hx)
        have a2 := colp_fibre π' univ n1 G.fib1' p1 (fun x hx => absurd (mem_univ x) hx)
        simp only [mul_add, sum_add_distrib]
        unfold colp at a1 a2
        linarith
  refine le_trans (le_of_eq ?_) ((sum_le_sum fun o (_ : o ∈ univ) =>
    mul_le_mul_of_nonneg_left (one o) (hω.nonneg o)).trans (le_of_eq (by rw [← sum_mul, hω.sum, one_mul])))
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun o _ => ?_
  rw [Fintype.sum_prod_type]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

/-- **Leftover hash** (no grid condition on V): A, e uniform, keys t_i any functions of A and of coins o. -/
theorem leftover_hash_bound (G : Geo π π' ι T n n1 c0) (h : Ord s pmin Xb om P m Set.univ)
    (hP : ∀ x : X1 × X2, ∑ y, P (x, y) ≤ p1 x.1 / Fintype.card X2) (hω : IsLaw ω) (t : I → K → Ω → Y) :
    ∑ v : K × Y, μ2 F F' a c v.1 * unif Y v.2 *
        ∑ o, ω o * ⨆ i, dU (shiftT v.2 T) (rkOf π π' ι v.1 (t i v.1 o)) P
      ≤ epsL s pmin Xb (Qtwo F F' c n) (c0 ^ 2 * (2 * n1 * ∑ x, p1 x ^ 2)) (∑ z, P z) (Fintype.card I) := by
  have := leftover_general G h hP hω t one_pos (fun _ => 1) (fun _ => zero_le_one) (fun _ => le_rfl)
    (by simpa only [mul_one] using (μ2_isLaw.prod (unif_isLaw : IsLaw (unif (Y)))).sum)
  simpa only [mul_one] using this

/-- for all but a fraction phi of (A, e): the bound with N'/phi keys -/
theorem leftover_most (G : Geo π π' ι T n n1 c0) (h : Ord s pmin Xb om P m Set.univ)
    (hP : ∀ x : X1 × X2, ∑ y, P (x, y) ≤ p1 x.1 / Fintype.card X2) (hω : IsLaw ω) (t : I → K → Ω → Y)
    {φ : ℝ} (hφ : 0 < φ) :
    ∑ v : K × Y, (if epsL s pmin Xb (Qtwo F F' c n) (c0 ^ 2 * (2 * n1 * ∑ x, p1 x ^ 2)) (∑ z, P z)
          (Fintype.card I * (1 / φ)) < ∑ o, ω o * ⨆ i, dU (shiftT v.2 T) (rkOf π π' ι v.1 (t i v.1 o)) P
        then μ2 F F' a c v.1 * unif Y v.2 else 0) ≤ φ :=
  most (fun v : K × Y => μ2 F F' a c v.1 * unif Y v.2) _
    (fun _ => mul_nonneg (μ2_isLaw.nonneg _) (unif_isLaw.nonneg _)) hφ
    fun θ h0 h1 h2 => leftover_general G h hP hω t (by positivity) θ h0 h1 h2

/-- closed form: (3/2) 2^(-s(Delta - lg N')/o) / (prand pmin) + mass term, Delta = H - lg Q -/
theorem epsL_pow2 {H Q V prand N : ℝ} (hs : 0 < s) (hN : 0 < N) (hQ : 0 < Q) :
    epsL s pmin ((2 : ℝ) ^ (-s * H)) Q V prand N
      = (3 / 2) * (2 : ℝ) ^ (-s * ((H - Real.logb 2 Q) - Real.logb 2 N) / (1 + s)) / (prand * pmin)
        + (3 / 2) * Real.sqrt (N * V) / prand := by
  rw [epsL, bal_pow2 hs hN hQ]; ring
end ProductRing
end ListRejectionSig.ListSignerMasking

#print axioms ListRejectionSig.ListSignerMasking.mass_var
#print axioms ListRejectionSig.ListSignerMasking.mom_two
#print axioms ListRejectionSig.ListSignerMasking.leftover_general
#print axioms ListRejectionSig.ListSignerMasking.leftover_hash_bound
#print axioms ListRejectionSig.ListSignerMasking.leftover_most
#print axioms ListRejectionSig.ListSignerMasking.epsL_pow2
