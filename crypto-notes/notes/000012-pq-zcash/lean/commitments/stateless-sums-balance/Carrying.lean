import ValueMap
/-! Bound (F) of Section D.2: carrying gives every value in range a short representative. -/
open Finset Ring256
namespace OneMessageBalance
variable (g₀ a : ℕ)

/-- t_i, where g₀ t_i is the multiple of g₀ nearest to x_i = t_(i-1) - t_(i-a), and x_0 = v -/
def carry (v : ℤ) (i : ℕ) : ℤ :=
  ((if i = 0 then v else carry v (i - 1) - if 0 < a ∧ a ≤ i then carry v (i - a) else 0) + (g₀ - 1) / 2) / g₀
termination_by i
decreasing_by all_goals omega
/-- x_i -/
def inflow (v : ℤ) (i : ℕ) : ℤ :=
  if i = 0 then v else carry g₀ a v (i - 1) - if 0 < a ∧ a ≤ i then carry g₀ a v (i - a) else 0
/-- f_v -/
noncomputable def rep (v : ℤ) : R := basis.equivFun.symm fun i => inflow g₀ a v i - g₀ * carry g₀ a v i

/-- bounds on |t_i|, ..., |t_0| -/
def tops : ℕ → List ℕ
  | 0 => [(2 ^ 51 + (g₀ - 1) / 2) / g₀]
  | i + 1 => let l := tops i; (l.getD 0 0 + l.getD (a - 1) 0 + (g₀ - 1) / 2) / g₀ :: l
def top (l : List ℕ) (i : ℕ) : ℕ := l.getD (255 - i) 0
def topIn (l : List ℕ) (i : ℕ) : ℕ := if i = 0 then 2 ^ 51 else top l (i - 1) + if a ≤ i then top l (i - a) else 0
def Dies (l : List ℕ) (β : ℕ) : Prop :=
  (∀ i < 256, (topIn a l i + (g₀ - 1) / 2) / g₀ ≤ top l i) ∧ (∀ i < 256, 256 - a ≤ i → top l i = 0) ∧
    ∑ i ∈ range 256, min (topIn a l i) ((g₀ - 1) / 2) ^ 2 ≤ β ^ 2
instance (l β) : Decidable (Dies g₀ a l β) := by unfold Dies; infer_instance

variable {g₀ a}
theorem rep_ok {h : ℕ} (hg : g₀ = 2 * h + 1) (ha : 0 < a ∧ a ≤ 256) {l β} (hd : Dies g₀ a l β) {v : ℤ} (hv : |v| ≤ 2 ^ 51) :
    (g₀ - x + x ^ a : R) ∣ v - rep g₀ a v ∧ len ![rep g₀ a v] ≤ β := by
  obtain ⟨d1, d2, d3⟩ := hd
  have e1 : (g₀ - 1) / 2 = h := by omega
  have e2 : ((g₀ : ℤ) - 1) / 2 = h := by omega
  rw [e1] at d1 d3
  have hc : ∀ i, carry g₀ a v i = (inflow g₀ a v i + h) / g₀ := fun i => by rw [carry, inflow, e2]
  have g0 : (0 : ℤ) < g₀ := by omega
  have step : ∀ (y : ℤ) (B : ℕ), |y| ≤ B → |(y + h) / g₀| ≤ ((B + h) / g₀ : ℕ) ∧ |y - g₀ * ((y + h) / g₀)| ≤ min B h := by
    intro y B hy
    have m1 := Int.emod_nonneg (y + h) g0.ne'; have m2 := Int.emod_lt_of_pos (y + h) g0
    have m3 := Int.mul_ediv_add_emod (y + h) g₀
    have b := abs_le.1 hy
    have hgz : (g₀ : ℤ) = 2 * h + 1 := by exact_mod_cast hg
    refine ⟨abs_le.2 ⟨?_, by push_cast; exact Int.ediv_le_ediv g0 (by omega)⟩, ?_⟩
    · push_cast; rw [neg_le, Int.le_ediv_iff_mul_le g0]; linarith
    · push_cast; refine le_min ?_ (abs_le.2 ⟨by omega, by omega⟩)
      by_cases c : |y| ≤ h
      · have := abs_le.1 c
        rw [Int.ediv_eq_zero_of_lt (by omega) (by omega)]; simpa using hy
      · exact abs_le.2 ⟨by omega, by omega⟩
  have bd : ∀ i < 256, |inflow g₀ a v i| ≤ topIn a l i ∧ |carry g₀ a v i| ≤ top l i := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro hi
      have h1 : |inflow g₀ a v i| ≤ topIn a l i := by
        rw [inflow, topIn]; simp only [ha.1, true_and]
        split_ifs with c c'
        · exact_mod_cast hv
        · push_cast; exact (abs_sub _ _).trans (add_le_add (ih _ (by omega) (by omega)).2 (ih _ (by omega) (by omega)).2)
        · simpa using (ih _ (by omega) (by omega)).2
      exact ⟨h1, hc i ▸ (step _ _ h1).1.trans (by exact_mod_cast d1 i hi)⟩
  have z : ∀ i < 256, 256 - a ≤ i → carry g₀ a v i = 0 := fun i hi h => by simpa [d2 i hi h] using (bd i hi).2
  have cf : ∀ i, coef (rep g₀ a v) i = inflow g₀ a v i - g₀ * carry g₀ a v i :=
    fun i => congrFun (basis.equivFun.apply_symm_apply _) i
  constructor
  · refine ⟨∑ i ∈ range 256, carry g₀ a v i * x ^ i, ?_⟩
    have s0 : rep g₀ a v = ∑ i ∈ range 256, ((inflow g₀ a v i - g₀ * carry g₀ a v i : ℤ) : R) * x ^ i := by
      rw [← Fin.sum_univ_eq_sum_range (fun i => ((inflow g₀ a v i - g₀ * carry g₀ a v i : ℤ) : R) * x ^ i), rep,
        basis.equivFun_symm_apply]
      simp only [basis_apply, zsmul_eq_mul]
    have s1 : ∀ b, 0 < b → b ≤ a → ∑ i ∈ range 256, (if b ≤ i then (carry g₀ a v (i - b) : R) else 0) * x ^ i
        = x ^ b * ∑ i ∈ range 256, carry g₀ a v i * x ^ i := fun b b0 hb => by
      rw [← sum_range_add_sum_Ico _ (show b ≤ 256 by omega), sum_eq_zero fun i hi => by
        rw [if_neg (by simpa using hi), zero_mul], zero_add, sum_Ico_eq_sum_range, mul_sum]
      refine Eq.trans (sum_congr rfl fun i _ => by simp [pow_add]; ring) (sum_subset (range_mono (Nat.sub_le _ _)) fun i hi hi' => ?_)
      rw [z i (mem_range.1 hi) (by simp at hi'; omega)]; simp
    have s2 : ∀ i, (inflow g₀ a v i : R) = (if i = 0 then (v : R) else 0) + (if 1 ≤ i then (carry g₀ a v (i - 1) : R) else 0)
        - if a ≤ i then (carry g₀ a v (i - a) : R) else 0 := fun i => by
      rw [inflow]; simp only [ha.1, true_and]
      split_ifs <;> first | omega | simp
    rw [s0]; push_cast
    simp only [s2, sub_mul, add_mul, sum_sub_distrib, sum_add_distrib, s1 1 one_pos ha.1, s1 a ha.1 le_rfl, mul_assoc,
      ← mul_sum]
    simp; ring
  · rw [len, Real.sqrt_le_left (by positivity)]
    have : nsq (rep g₀ a v) ≤ (β : ℤ) ^ 2 := by
      have d4 := (Nat.cast_le (α := ℤ)).2 d3
      rw [Nat.cast_sum, Nat.cast_pow, ← Fin.sum_univ_eq_sum_range fun i => ((min (topIn a l i) h ^ 2 : ℕ) : ℤ)] at d4
      refine le_trans (sum_le_sum fun i _ => ?_) d4
      rw [Nat.cast_pow]
      rw [cf, hc, ← sq_abs]; gcongr; exact_mod_cast (step _ _ (bd i i.2).1).2
    simpa using (by exact_mod_cast this : (nsq (rep g₀ a v) : ℝ) ≤ β ^ 2)

/-- Bound (F) -/
theorem bound_F {P : Params} (hP : P ∈ sets) {v : ℤ} (hv : |v| ≤ 2 ^ 51) :
    P.φ (rep P.g₀ P.a v) = v ∧ len ![rep P.g₀ P.a v] ≤ P.βf := by
  have s := rep_ok (g₀ := 11) (a := 15) (h := 5) rfl (by norm_num) (l := tops 11 15 255) (β := 65) (by decide +kernel) hv
  have l := rep_ok (g₀ := 17) (a := 2) (h := 8) rfl (by norm_num) (l := tops 17 2 255) (β := 45) (by decide +kernel) hv
  have k : P.g ∣ v - rep P.g₀ P.a v ∧ len ![rep P.g₀ P.a v] ≤ P.βf := by
    simp only [sets, List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [s, s, s, l, l, l]
  refine ⟨?_, k.2⟩
  rw [← map_intCast P.φ, eq_comm, Ideal.Quotient.eq, Ideal.mem_span_singleton]; exact k.1
end OneMessageBalance
#print axioms OneMessageBalance.bound_F
