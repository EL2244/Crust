import Unlinkability.CosetLeafDefs
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
/-! Leaf hiding bound, primal (collision) form. -/
set_option linter.unusedSectionVars false
namespace HashProofs
open Finset
variable {M V K Z : Type*} [AddCommGroup M] [Fintype M] [Fintype V] [Fintype K] [Fintype Z]
  [DecidableEq Z]

/-- difference-universality of the key family: for s ≠ s', T_k s - T_k s' is uniform on M -/
def DiffUniform [DecidableEq M] (T : K → V → M) : Prop :=
  ∀ s s' : V, s ≠ s' → ∀ δ : M,
    (univ.filter (fun k : K => T k s - T k s' = δ)).card * Fintype.card M = Fintype.card K

theorem sum_shift (a : M → ℝ) (c : M) : ∑ m, a (m + c) = ∑ m, a m :=
  Equiv.sum_comp (Equiv.addRight c) a

theorem offdiag [DecidableEq M] (u v : K → M)
    (hu : ∀ δ : M, (univ.filter (fun k : K => u k - v k = δ)).card * Fintype.card M
      = Fintype.card K) (a b : M → ℝ) :
    ∑ k, ∑ m, a (m + u k) * b (m + v k)
      = (Fintype.card K : ℝ) / (Fintype.card M : ℝ) * ((∑ m, a m) * ∑ m, b m) := by
  have hM : (Fintype.card M : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have h1 : ∀ k, ∑ m, a (m + u k) * b (m + v k) = ∑ m, a (m + (u k - v k)) * b m := by
    intro k
    rw [← sum_shift (fun m => a (m + (u k - v k)) * b m) (v k)]
    refine Finset.sum_congr rfl fun m _ => ?_
    congr 2; abel
  simp_rw [h1]
  have h2 : ∑ k, ∑ m, a (m + (u k - v k)) * b m
      = ∑ δ : M, ∑ k ∈ univ.filter (fun k : K => u k - v k = δ), ∑ m, a (m + δ) * b m := by
    rw [← Finset.sum_fiberwise univ (fun k => u k - v k)]
    refine Finset.sum_congr rfl fun δ _ => Finset.sum_congr rfl fun k hk => ?_
    rw [(Finset.mem_filter.mp hk).2]
  rw [h2]
  have h3 : ∀ δ : M, ((univ.filter (fun k : K => u k - v k = δ)).card : ℝ)
      = (Fintype.card K : ℝ) / (Fintype.card M : ℝ) := by
    intro δ
    rw [eq_div_iff hM]; exact_mod_cast hu δ
  simp_rw [Finset.sum_const, nsmul_eq_mul, h3]
  rw [← Finset.mul_sum, Finset.sum_comm]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← Finset.sum_mul]
  congr 1
  rw [← sum_shift a m]
  exact Finset.sum_congr rfl fun x _ => by rw [add_comm]

theorem second_moment [DecidableEq M] (T : K → V → M) (hT : DiffUniform T)
    (g : M → V → ℝ) (hg : ∀ m s, g m s * g m s = g m s) :
    ∑ k, ∑ m, (∑ s, g (m + T k s) s) ^ 2
      = (Fintype.card K : ℝ) / (Fintype.card M : ℝ) * (∑ s, ∑ m, g m s) ^ 2
        + (Fintype.card K : ℝ) * (∑ s, ∑ m, g m s)
        - (Fintype.card K : ℝ) / (Fintype.card M : ℝ) * ∑ s, (∑ m, g m s) ^ 2 := by
  classical
  have hX : ∀ s s', ∑ k, ∑ m, g (m + T k s) s * g (m + T k s') s'
      = (Fintype.card K : ℝ) / (Fintype.card M : ℝ) * ((∑ m, g m s) * ∑ m, g m s')
        + if s = s' then (Fintype.card K : ℝ) * (∑ m, g m s)
          - (Fintype.card K : ℝ) / (Fintype.card M : ℝ) * (∑ m, g m s) ^ 2 else 0 := by
    intro s s'
    by_cases h : s = s'
    · subst h
      simp_rw [hg]
      have : ∀ k, ∑ m, g (m + T k s) s = ∑ m, g m s := fun k => sum_shift (fun m => g m s) _
      simp only [this, Finset.sum_const, nsmul_eq_mul, ite_true, Finset.card_univ]
      ring
    · simp only [h, ite_false, add_zero]
      exact offdiag (fun k => T k s) (fun k => T k s') (hT s s' h) (fun m => g m s)
        (fun m => g m s')
  have h1 : ∑ k, ∑ m, (∑ s, g (m + T k s) s) ^ 2
      = ∑ s, ∑ s', ∑ k, ∑ m, g (m + T k s) s * g (m + T k s') s' := by
    simp_rw [sq, Finset.sum_mul_sum]
    calc ∑ k, ∑ m, ∑ s, ∑ s', g (m + T k s) s * g (m + T k s') s'
        = ∑ k, ∑ s, ∑ s', ∑ m, g (m + T k s) s * g (m + T k s') s' := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun s _ => Finset.sum_comm
      _ = _ := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun s _ => Finset.sum_comm
  rw [h1]
  simp_rw [hX, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  ring

theorem P0_nonneg (h : M × V → Z) (z : Z) : 0 ≤ P0 h z := by unfold P0; positivity

theorem Pk_nonneg (T : K → V → M) (h : M × V → Z) (k : K) (m : M) (z : Z) :
    0 ≤ Pk T h k m z := by unfold Pk; positivity

theorem sum_P0 [Nonempty V] (h : M × V → Z) : ∑ z, P0 h z = 1 := by
  unfold P0
  rw [← Finset.sum_div, div_eq_one_iff_eq (by exact_mod_cast Fintype.card_ne_zero)]
  rw [← Nat.cast_sum, ← Finset.card_univ,
    Finset.card_eq_sum_card_fiberwise (f := h) (t := univ) (by simp)]

theorem sum_Pk [Nonempty V] (T : K → V → M) (h : M × V → Z) (k : K) (m : M) :
    ∑ z, Pk T h k m z = 1 := by
  unfold Pk
  rw [← Finset.sum_div, div_eq_one_iff_eq (by exact_mod_cast Fintype.card_ne_zero)]
  rw [← Nat.cast_sum, ← Finset.card_univ,
    Finset.card_eq_sum_card_fiberwise (f := fun s => h (m + T k s, s)) (t := univ) (by simp)]

/-- pointwise variance bound -/
theorem variance_bound [DecidableEq M] [Nonempty V] (T : K → V → M) (hT : DiffUniform T)
    (h : M × V → Z) (z : Z) :
    ∑ k, ∑ m, (Pk T h k m z - P0 h z) ^ 2
      ≤ (Fintype.card K : ℝ) * Fintype.card M * (P0 h z * (1 - P0 h z)) / Fintype.card V := by
  have hM : (0 : ℝ) < Fintype.card M := by exact_mod_cast Fintype.card_pos
  have hV : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hK : (0 : ℝ) ≤ Fintype.card K := by positivity
  set g : M → V → ℝ := fun m s => if h (m, s) = z then 1 else 0 with hgdef
  have hg : ∀ m s, g m s * g m s = g m s := by
    intro m s; simp only [hgdef]; split_ifs <;> simp
  have hP : ∀ k m, Pk T h k m z = (∑ s, g (m + T k s) s) / Fintype.card V := by
    intro k m; simp [Pk, hgdef]
  have hQ : P0 h z = (∑ s, ∑ m, g m s) / (Fintype.card M * Fintype.card V) := by
    rw [Finset.sum_comm, ← Fintype.sum_prod_type']
    simp [P0, hgdef]
  have h2 := second_moment T hT g hg
  have h1 : ∑ k, ∑ m, ∑ s, g (m + T k s) s = (Fintype.card K : ℝ) * ∑ s, ∑ m, g m s := by
    have : ∀ k, ∑ m, ∑ s, g (m + T k s) s = ∑ s, ∑ m, g m s := by
      intro k
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun s _ => sum_shift (fun m => g m s) _
    simp [this]
  have hC : (∑ s, ∑ m, g m s) ^ 2 ≤ (Fintype.card V : ℝ) * ∑ s, (∑ m, g m s) ^ 2 := by
    simpa using sq_sum_le_card_mul_sum_sq (s := univ) (f := fun s => ∑ m, g m s)
  have hexp : ∑ k, ∑ m, (Pk T h k m z - P0 h z) ^ 2
      = (∑ k, ∑ m, (∑ s, g (m + T k s) s) ^ 2) / (Fintype.card V : ℝ) ^ 2
        - 2 * P0 h z / Fintype.card V * (∑ k, ∑ m, ∑ s, g (m + T k s) s)
        + (Fintype.card K : ℝ) * Fintype.card M * P0 h z ^ 2 := by
    have : ∀ k m, (Pk T h k m z - P0 h z) ^ 2
        = (∑ s, g (m + T k s) s) ^ 2 / (Fintype.card V : ℝ) ^ 2
          - 2 * P0 h z / Fintype.card V * (∑ s, g (m + T k s) s) + P0 h z ^ 2 := by
      intro k m; rw [hP]; ring
    simp_rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_div, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    ring
  rw [hexp, h2, h1, hQ]
  generalize (∑ s, ∑ m, g m s) = S at hC ⊢
  generalize (∑ s, (∑ m, g m s) ^ 2) = B at hC ⊢
  generalize (Fintype.card K : ℝ) = k at *
  generalize (Fintype.card M : ℝ) = m at *
  generalize (Fintype.card V : ℝ) = v at *
  rw [← sub_nonneg]
  have : k * m * (S / (m * v) * (1 - S / (m * v))) / v -
      ((k / m * S ^ 2 + k * S - k / m * B) / v ^ 2 - 2 * (S / (m * v)) / v * (k * S) +
        k * m * (S / (m * v)) ^ 2) = k * (v * B - S ^ 2) / (m * v ^ 3) := by
    field_simp; ring
  rw [this]
  have := sub_nonneg.mpr hC
  positivity

/-- sharp form: (|Z| - 1)/|V| -/
theorem leaf_hiding_sharp [DecidableEq M] [Nonempty V] [Nonempty K] (T : K → V → M)
    (hT : DiffUniform T) (h : M × V → Z) :
    avgChi2 T h ≤ ((Fintype.card Z : ℝ) - 1) / Fintype.card V := by
  have hM : (0 : ℝ) < Fintype.card M := by exact_mod_cast Fintype.card_pos
  have hV : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hK : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos
  unfold avgChi2 chi2
  rw [div_le_iff₀ (by positivity)]
  have h1 : ∑ k, ∑ m, ∑ z, (Pk T h k m z - P0 h z) ^ 2 / P0 h z
      = ∑ z, (∑ k, ∑ m, (Pk T h k m z - P0 h z) ^ 2) / P0 h z := by
    simp_rw [Finset.sum_div]
    rw [Finset.sum_comm (s := (univ : Finset Z))]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_comm
  rw [h1]
  calc ∑ z, (∑ k, ∑ m, (Pk T h k m z - P0 h z) ^ 2) / P0 h z
      ≤ ∑ z, (Fintype.card K : ℝ) * Fintype.card M / Fintype.card V * (1 - P0 h z) := by
        refine Finset.sum_le_sum fun z _ => ?_
        rcases (P0_nonneg h z).eq_or_lt with h0 | h0
        · rw [← h0]; simp only [div_zero, sub_zero, mul_one]; positivity
        · rw [div_le_iff₀ h0]
          refine (variance_bound T hT h z).trans (le_of_eq ?_)
          ring
    _ = _ := by
        rw [← Finset.mul_sum, Finset.sum_sub_distrib, sum_P0]
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
        ring

/-- leaf hiding bound: E chi2 ≤ |Z|/|V| = 2^(sigma - l), for every h -/
theorem leaf_hiding_primal [DecidableEq M] [Nonempty V] [Nonempty K] (T : K → V → M)
    (hT : DiffUniform T) (h : M × V → Z) :
    avgChi2 T h ≤ (Fintype.card Z : ℝ) / Fintype.card V := by
  refine (leaf_hiding_sharp T hT h).trans ?_
  gcongr
  linarith

/-- worst-case data with a fresh public shift k0 -/
theorem avgChi2_shift (T : K → V → M) (h : M × V → Z) (m0 : M) :
    (∑ k, ∑ k0 : M, chi2 (Pk T h k (m0 + k0)) (P0 h))
      / ((Fintype.card K : ℝ) * (Fintype.card M : ℝ)) = avgChi2 T h := by
  unfold avgChi2
  congr 1
  exact Finset.sum_congr rfl fun k _ =>
    Equiv.sum_comp (Equiv.addLeft m0) (fun m => chi2 (Pk T h k m) (P0 h))

/-- total variation distance -/
noncomputable def tvZ (p q : Z → ℝ) : ℝ := (∑ z, |p z - q z|) / 2

theorem l1_sq_le_chi2 (p q : Z → ℝ) (hq : ∀ z, 0 ≤ q z) (h1 : ∑ z, q z = 1)
    (hac : ∀ z, q z = 0 → p z = 0) : (∑ z, |p z - q z|) ^ 2 ≤ chi2 p q := by
  have := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (univ : Finset Z)
    (r := fun z => |p z - q z|) (f := fun z => (p z - q z) ^ 2 / q z) (g := q)
    (fun z _ => div_nonneg (sq_nonneg _) (hq z)) (fun z _ => hq z) (fun z _ => by
      by_cases h0 : q z = 0
      · simp [h0, hac z h0]
      · rw [sq_abs, div_mul_cancel₀ _ h0])
  rw [h1, mul_one] at this
  exact this

/-- average TV ≤ sqrt(avg chi2)/2, for any key family -/
theorem avgTV_le_sqrt [Nonempty V] [Nonempty K] (T : K → V → M) (h : M × V → Z) :
    (∑ k, ∑ m, tvZ (Pk T h k m) (P0 h)) / ((Fintype.card K : ℝ) * (Fintype.card M : ℝ))
      ≤ Real.sqrt (avgChi2 T h) / 2 := by
  have hM : (0 : ℝ) < Fintype.card M := by exact_mod_cast Fintype.card_pos
  have hK : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos
  unfold tvZ
  simp_rw [← Finset.sum_div]
  rw [div_right_comm]
  gcongr
  apply Real.le_sqrt_of_sq_le
  unfold avgChi2
  rw [← Fintype.sum_prod_type' (fun k m => ∑ z, |Pk T h k m z - P0 h z|),
    ← Fintype.sum_prod_type' (fun k m => chi2 (Pk T h k m) (P0 h))]
  have hC := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (K × M)))
    (f := fun x => ∑ z, |Pk T h x.1 x.2 z - P0 h z|)
  have hD : ∑ x : K × M, (∑ z, |Pk T h x.1 x.2 z - P0 h z|) ^ 2
      ≤ ∑ x : K × M, chi2 (Pk T h x.1 x.2) (P0 h) :=
    Finset.sum_le_sum fun x _ => l1_sq_le_chi2 _ _ (P0_nonneg h) (sum_P0 h)
      (fun z => Pk_eq_zero_of_P0 T h x.1 x.2 z)
  simp only [Finset.card_univ, Fintype.card_prod, Nat.cast_mul] at hC
  rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  have hp : (0 : ℝ) < (Fintype.card K : ℝ) * (Fintype.card M : ℝ) := by positivity
  calc _ ≤ ((Fintype.card K : ℝ) * (Fintype.card M : ℝ) * ∑ x : K × M, chi2 (Pk T h x.1 x.2) (P0 h))
        * ((Fintype.card K : ℝ) * (Fintype.card M : ℝ)) := by
        gcongr
        exact hC.trans (by gcongr)
    _ = _ := by ring

theorem leaf_hiding_tv [DecidableEq M] [Nonempty V] [Nonempty K] (T : K → V → M)
    (hT : DiffUniform T) (h : M × V → Z) :
    (∑ k, ∑ m, tvZ (Pk T h k m) (P0 h)) / ((Fintype.card K : ℝ) * (Fintype.card M : ℝ))
      ≤ Real.sqrt ((Fintype.card Z : ℝ) / Fintype.card V) / 2 := by
  refine (avgTV_le_sqrt T h).trans ?_
  gcongr
  exact leaf_hiding_primal T hT h
end HashProofs
#print axioms HashProofs.leaf_hiding_sharp
#print axioms HashProofs.leaf_hiding_primal
#print axioms HashProofs.avgChi2_shift
#print axioms HashProofs.leaf_hiding_tv
