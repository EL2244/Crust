import Rime.Proof.Lemmas.Hybrids.CMCosh
import Rime.Proof.Lemmas.Hybrids.CMGrow
import Rime.Proof.Lemmas.Hybrids.CMRing

open Finset Matrix
open scoped BigOperators

namespace Rime.Lemmas.Hybrids.C
open Rime.Lemmas.SampleInBall (ball weight mem_ball card_ball ball_nonempty sum_ball_prod support_mem_powersetCard)
open Common.Smoothing (nega rmul)

set_option maxRecDepth 8000
set_option linter.constructorNameAsVariable false

lemma avgB_mono {w : ℕ} {F G : (Fin 256 → ℤ) → ℝ} (h : ∀ c ∈ ball w, F c ≤ G c) : avgB w F ≤ avgB w G := by
  unfold avgB; exact div_le_div_of_nonneg_right (Finset.sum_le_sum h) (Nat.cast_nonneg _)

lemma avgB_const_mul (w : ℕ) (b : ℝ) (F : (Fin 256 → ℤ) → ℝ) :
    avgB w (fun c => b * F c) = b * avgB w F := by
  unfold avgB; rw [← Finset.mul_sum, mul_div_assoc]

lemma avgB_const {w : ℕ} (hw : w ≤ 256) (b : ℝ) : avgB w (fun _ => b) = b := by
  unfold avgB
  have h : ((ball w).card : ℝ) ≠ 0 := by
    have := (ball_nonempty (w := w) hw).card_pos
    positivity
  rw [Finset.sum_const, nsmul_eq_mul]; field_simp

lemma exp_pair (q v : ℝ) : Real.exp (q + 2 * v) + Real.exp (q - 2 * v) = 2 * Real.exp q * Real.cosh (2 * v) := by
  rw [Real.cosh_eq, Real.exp_add, Real.exp_sub, Real.exp_neg]
  field_simp

lemma step_inner {a : Fin 256 → ℝ} (ha : SA a) (ha0 : a 0 = 0) {k : ℕ} (hk : 2 ≤ k) (hk' : k ≤ 256)
    {c : Fin 256 → ℤ} (hc : c ∈ ball (k - 1)) {U θ : ℝ}
    (hU : ∀ j, c j = 0 → |2 * (nega a *ᵥ cR c) j| ≤ U) (hθ : psi U ≤ θ) :
    (∑ j ∈ univ.filter (fun j => c j = 0), ∑ e ∈ ({-1, 1} : Finset ℤ),
        Real.exp (Q a (cR (c + Pi.single j e)))) / (2 * (257 - k : ℕ)) ≤
      Real.exp (Q a (cR c) + 2 * θ / (257 - k : ℕ) * ((nega a *ᵥ cR c) ⬝ᵥ (nega a *ᵥ cR c))) := by
  have hpair : ∀ j, ∑ e ∈ ({-1, 1} : Finset ℤ), Real.exp (Q a (cR (c + Pi.single j e))) =
      2 * Real.exp (Q a (cR c)) * Real.cosh (2 * (nega a *ᵥ cR c) j) := by
    intro j
    rw [Finset.sum_pair (by norm_num), cR_add_single, cR_add_single, Q_add_single ha, Q_add_single ha,
      ha0, add_comm, ← exp_pair]
    push_cast
    congr 1 <;> congr 1 <;> ring
  set v := nega a *ᵥ cR c with hv
  set q := Q a (cR c)
  have hm : (0 : ℝ) < (257 - k : ℕ) := by
    have : 0 < 257 - k := by omega
    exact_mod_cast this
  have hθ0 : 0 ≤ θ := (zero_le_one.trans (one_le_psi U)).trans hθ
  have hcosh : ∀ j ∈ univ.filter (fun j => c j = 0), Real.cosh (2 * v j) ≤ 1 + 2 * θ * v j ^ 2 := by
    intro j hj
    have h1 := cosh_le_psi (hU j (Finset.mem_filter.1 hj).2)
    have h2 : psi U * (2 * v j) ^ 2 / 2 ≤ 2 * θ * v j ^ 2 := by
      have : 0 ≤ v j ^ 2 := sq_nonneg _
      nlinarith
    linarith
  have hsum : ∑ j ∈ univ.filter (fun j => c j = 0), v j ^ 2 ≤ v ⬝ᵥ v := by
    rw [dotProduct]
    simp only [← sq]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
  have hcard := card_unused (by omega : 1 ≤ k) (by omega : k ≤ 257) hc
  calc (∑ j ∈ univ.filter (fun j => c j = 0), ∑ e ∈ ({-1, 1} : Finset ℤ),
        Real.exp (Q a (cR (c + Pi.single j e)))) / (2 * (257 - k : ℕ))
      = (2 * Real.exp q * ∑ j ∈ univ.filter (fun j => c j = 0), Real.cosh (2 * v j)) /
          (2 * (257 - k : ℕ)) := by
        rw [Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun j _ => hpair j
    _ ≤ (2 * Real.exp q * ∑ j ∈ univ.filter (fun j => c j = 0), (1 + 2 * θ * v j ^ 2)) /
          (2 * (257 - k : ℕ)) := by
        gcongr with j hj
        exact hcosh j hj
    _ = Real.exp q * (1 + 2 * θ / (257 - k : ℕ) *
          ∑ j ∈ univ.filter (fun j => c j = 0), v j ^ 2) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, hcard, nsmul_eq_mul, ← Finset.mul_sum]
        field_simp
    _ ≤ Real.exp q * (1 + 2 * θ / (257 - k : ℕ) * (v ⬝ᵥ v)) := by
        gcongr
    _ ≤ Real.exp q * Real.exp (2 * θ / (257 - k : ℕ) * (v ⬝ᵥ v)) := by
        gcongr
        exact Real.add_one_le_exp _ |>.trans_eq' (by ring)
    _ = _ := by rw [← Real.exp_add]

lemma ball_zero {c : Fin 256 → ℤ} (hc : c ∈ ball 0) : c = 0 := by
  rw [mem_ball, weight, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hc
  funext k; simpa using hc.2 (Finset.mem_univ k)

theorem thm1 : Thm1 := by
  intro a U θ β hsa h0 hU hθ hstep
  have key : ∀ k, 1 ≤ k → k ≤ 49 →
      avgB k (fun c => Real.exp (Q (a k) (cR c))) ≤ Real.exp (∑ i ∈ Icc 2 k, β i) := by
    intro k hk1 hk49
    induction k with
    | zero => omega
    | succ k ih =>
      rcases Nat.eq_zero_or_pos k with rfl | hk
      ·
        rw [avg_grow 1 le_rfl (by norm_num)]
        have : ∀ c ∈ ball (1 - 1), (∑ j ∈ univ.filter (fun j => c j = 0), ∑ e ∈ ({-1, 1} : Finset ℤ),
            Real.exp (Q (a (0 + 1)) (cR (c + Pi.single j e)))) / (2 * (257 - 1 : ℕ)) ≤ 1 := by
          intro c hc
          have hc0 := ball_zero hc
          subst hc0
          have hQ : ∀ j (e : ℤ), e ∈ ({-1, 1} : Finset ℤ) →
              Q (a (0 + 1)) (cR (0 + Pi.single j e)) = 0 := by
            intro j e he
            have hcr : cR (0 : Fin 256 → ℤ) = 0 := by funext i; simp [cR]
            rw [cR_add_single, hcr, Q_add_single (hsa _), h0]
            simp [Q]
          have hcard := card_unused (k := 1) le_rfl (by norm_num) hc
          rw [div_le_one (by norm_num)]
          calc (∑ j ∈ univ.filter (fun j => (0 : Fin 256 → ℤ) j = 0), ∑ e ∈ ({-1, 1} : Finset ℤ),
                Real.exp (Q (a (0 + 1)) (cR (0 + Pi.single j e))))
              = ∑ j ∈ univ.filter (fun j => (0 : Fin 256 → ℤ) j = 0), ∑ e ∈ ({-1, 1} : Finset ℤ),
                  (1 : ℝ) := by
                refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun e he => ?_
                rw [hQ j e he, Real.exp_zero]
            _ = 2 * (257 - 1 : ℕ) := by
                simp only [Finset.sum_const, Finset.card_pair (by norm_num : (-1 : ℤ) ≠ 1), hcard]
                norm_num
            _ ≤ _ := le_rfl
        refine (avgB_mono this).trans ?_
        rw [avgB_const (by norm_num)]
        simp
      · have hk2 : 2 ≤ k + 1 := by omega
        have hmem : k + 1 ∈ Icc 2 49 := Finset.mem_Icc.2 ⟨hk2, hk49⟩
        have ih' := ih (by omega) (by omega)
        rw [avg_grow (k + 1) (by omega) (by omega)]
        have hpt : ∀ c ∈ ball (k + 1 - 1),
            (∑ j ∈ univ.filter (fun j => c j = 0), ∑ e ∈ ({-1, 1} : Finset ℤ),
              Real.exp (Q (a (k + 1)) (cR (c + Pi.single j e)))) / (2 * (257 - (k + 1) : ℕ)) ≤
            Real.exp (β (k + 1)) * Real.exp (Q (a k) (cR c)) := by
          intro c hc
          refine (step_inner (hsa _) (h0 _) hk2 (by omega) hc (hU _ hmem c hc) (hθ _ hmem).2).trans ?_
          rw [← Real.exp_add]
          refine Real.exp_le_exp.2 ?_
          have := hstep _ hmem c hc
          simp only [Nat.add_sub_cancel] at this
          linarith
        refine (avgB_mono hpt).trans ?_
        rw [avgB_const_mul]
        simp only [Nat.add_sub_cancel]
        calc Real.exp (β (k + 1)) * avgB k (fun c => Real.exp (Q (a k) (cR c)))
            ≤ Real.exp (β (k + 1)) * Real.exp (∑ i ∈ Icc 2 k, β i) := by gcongr
          _ = Real.exp (∑ i ∈ Icc 2 (k + 1), β i) := by
              rw [← Real.exp_add, Finset.sum_Icc_succ_top (by omega : 2 ≤ k + 1)]
              ring_nf
  exact key 49 (by norm_num) le_rfl

end Rime.Lemmas.Hybrids.C
