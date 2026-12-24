import Ml87.Common.Regularity.Proof.Windows
-- A copy of `Common.Regularity.Proof.WindowsRuns` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # Sums over an ideal by cyclic runs of coefficients -/
noncomputable section
namespace Common.Regularity.Windows
open Classical Finset _root_.Common.Regularity.Ring _root_.Common.Regularity.Slots
open scoped BigOperators
attribute [local irreducible] ideal

/-- Place p of the run that starts at r. -/
def along {s : ℕ} (h : s ≤ 256) (r : Fin 256) (p : Fin s) : Fin 256 := Fin.castLE h p + r

theorem run_zero {J : Finset (Fin 256)} (h : #J ≤ 256) (r : Fin 256) {x : Fin 256 → Fq} (hx : x ∈ ideal J)
    (h0 : ∀ p, x (along h r p) = 0) : x = 0 := by
  have ht : turn (-r) x = 0 := by
    refine determined J 0 (by omega) _ (mem_ideal.2 fun i hi => ?_) fun e _ he => ?_
    · rw [ev_turn (rt_pow i), mem_ideal.1 hx i hi, zero_mul]
    · have := h0 ⟨e, by omega⟩
      rw [along, show Fin.castLE h ⟨e, by omega⟩ = e from rfl] at this
      rw [turn, sub_neg_eq_add, this, neg_zero, ite_self]
  refine (eq_zero_iff_ev x).2 fun i => ?_
  have := ev_turn (rt_pow i) (-r) x
  rw [ht, ev_zero] at this
  exact (mul_eq_zero.1 this.symm).resolve_right (pow_ne_zero _ (rt_ne_zero i))

theorem run_injOn {J : Finset (Fin 256)} (h : #J ≤ 256) (r : Fin 256) :
    Set.InjOn (fun (x : Fin 256 → Fq) (p : Fin #J) => x (along h r p)) (ideal J) := fun _ hx _ hy hxy =>
  sub_eq_zero.1 (run_zero h r (sub_mem (mem_coe.1 hx) (mem_coe.1 hy)) fun p => sub_eq_zero.2 (congrFun hxy p))

/-- If s values determine each member of S, a sum of products over S is at most the product of the sums. -/
theorem sum_le_prod {X F : Type} [Fintype F] {s : ℕ} (S : Finset X) {g : X → Fin s → F} (hg : Set.InjOn g S)
    {φ : Fin s → F → ℝ} (hφ : ∀ t z, 0 ≤ φ t z) : ∑ x ∈ S, ∏ t, φ t (g x t) ≤ ∏ t, ∑ z, φ t z := by
  rw [prod_univ_sum, ← sum_image (f := fun u : Fin s → F => ∏ t, φ t (u t)) hg]
  exact sum_le_sum_of_subset_of_nonneg (fun u _ => Fintype.mem_piFinset.2 fun _ => mem_univ _)
    fun u _ _ => prod_nonneg fun t _ => hφ t _

/-- A number whose 256th power is a product of 256 numbers is at most their mean. -/
theorem le_mean {P : ℝ} (hP : 0 ≤ P) (B : Fin 256 → ℝ) (hB : ∀ r, 0 ≤ B r) (h : P ^ 256 = ∏ r, B r) :
    P ≤ (256 : ℝ)⁻¹ * ∑ r, B r := by
  have g := Real.geom_mean_le_arith_mean_weighted univ (fun _ : Fin 256 => (256 : ℝ)⁻¹) B
    (fun _ _ => by positivity) (by simp) fun r _ => hB r
  rw [Real.finsetProd_rpow _ _ fun r _ => hB r, ← h] at g
  have e := Real.pow_rpow_inv_natCast hP (show (256 : ℕ) ≠ 0 by norm_num)
  rw [Nat.cast_ofNat] at e
  rwa [e, ← mul_sum] at g

theorem prod_runs {s : ℕ} (h : s ≤ 256) (f : Fin 256 → ℝ) (e : Fin s → ℕ) (he : ∑ p, e p = 256) :
    (∏ n, f n) ^ 256 = ∏ r, ∏ p, f (along h r p) ^ e p := by
  rw [prod_comm]
  refine (congrArg ((∏ n, f n) ^ ·) he.symm).trans ((prod_pow_eq_pow_sum _ _ _).symm.trans ?_)
  refine prod_congr rfl fun p _ => ?_
  rw [prod_pow]
  exact congrArg (· ^ e p) (Equiv.prod_comp (Equiv.addLeft (Fin.castLE h p)) f).symm

theorem runs : Runs := by
  intro psi J e hs he
  have h : #J ≤ 256 := (card_le_univ J).trans_eq (Fintype.card_fin 256)
  calc total psi J ≤ ∑ x ∈ ideal J, (256 : ℝ)⁻¹ * ∑ r, ∏ p, psi (x (along h r p)) ^ e p :=
        sum_le_sum fun x _ => le_mean (prod_nonneg fun _ _ => (hs.2 _).1) _
          (fun _ => prod_nonneg fun _ _ => pow_nonneg (hs.2 _).1 _) (prod_runs h (fun n => psi (x n)) e he)
    _ = (256 : ℝ)⁻¹ * ∑ r, ∑ x ∈ ideal J, ∏ p, psi (x (along h r p)) ^ e p := by rw [← mul_sum, sum_comm]
    _ ≤ (256 : ℝ)⁻¹ * ∑ _r : Fin 256, ∏ p, power psi (e p) := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun r _ => ?_) (by positivity)
        exact sum_le_prod _ (run_injOn h r) (φ := fun p z => psi z ^ e p) fun p z => pow_nonneg (hs.2 z).1 _
    _ = _ := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat, inv_mul_cancel_left₀ (by norm_num)]

end Common.Regularity.Windows
