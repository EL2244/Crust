import EscrowLeaves.IopParameters
open Polynomial Finset Classical
namespace BinaryTwoChallenge
variable {B K F E σ α ι Λ : Type} [Field B] [Field K] [Field F] [Field E] [Algebra B K]
  [Algebra B F] [Algebra K F] [IsScalarTower B K F] [Algebra K E]
  [Fintype σ] [Fintype ι]

theorem cnt {X Y : Type*} (s : Finset X) (t : Finset Y) (p : X → Y → Prop) (b : ℕ)
    (h : ∀ x ∈ s, (t.filter (p x)).card ≤ b) :
    ((s ×ˢ t).filter fun z => p z.1 z.2).card ≤ s.card * b := by
  rw [card_filter, sum_product]
  refine (sum_le_card_nsmul s _ b fun x hx => ?_)
  rw [← card_filter]; exact h x hx

theorem cnt' {X Y : Type*} (s : Finset X) (t : Finset Y) (p : X → Y → Prop) (b : ℕ)
    (h : ∀ y ∈ t, (s.filter (p · y)).card ≤ b) :
    ((s ×ˢ t).filter fun z => p z.1 z.2).card ≤ t.card * b := by
  rw [card_filter, sum_product_right]
  refine (sum_le_card_nsmul t _ b fun x hx => ?_)
  rw [← card_filter]; exact h x hx

theorem cntU {X T : Type*} (s : Finset X) (L : Finset T) (p : T → X → Prop) (b : ℕ)
    (h : ∀ t ∈ L, (s.filter (p t)).card ≤ b) :
    (s.filter fun x => ∃ t ∈ L, p t x).card ≤ L.card * b := by
  refine le_trans (card_le_card ?_) (card_biUnion_le_card_mul L (fun t => s.filter (p t)) b h)
  intro x hx
  obtain ⟨h1, t, ht, h2⟩ := mem_filter.1 hx
  exact mem_biUnion.2 ⟨t, ht, mem_filter.2 ⟨h1, h2⟩⟩

namespace IOP
variable (I : IOP B K F σ α ι Λ)

omit [Algebra K F] [IsScalarTower B K F] [Fintype σ] in
theorem W_lane {dW dQ m} (H : I.Shape dW dQ m) (s : ι → ℕ → K) (l : Λ) (p : ℕ) (u : σ) :
    (I.W s p u).eval (I.h l) = I.bit (s (I.lane l) p) u := by
  rw [W, eval_finsetSum, sum_eq_single (I.lane l)]
  · simp [H.hone]
  · intro i _ hi; simp [H.hzero l i hi]
  · simp

omit [Algebra K F] [IsScalarTower B K F] [Fintype σ] in
theorem gate_lane {dW dQ m} (H : I.Shape dW dQ m) (s : ι → ℕ → K) (l : Λ) (p : Fin I.k0) :
    (I.gatePoly s p).eval (I.h l) =
      MvPolynomial.aeval (Sum.elim (fun v : Fin I.k0 × σ => I.bit (s (I.lane l) v.1) v.2)
        fun j => (I.pw j).eval (I.h l)) (I.Φ p) := by
  rw [gatePoly, eval_sub, eval_mul, H.hZ, zero_mul, sub_zero,
    ← coe_aeval_eq_eval, MvPolynomial.comp_aeval_apply]
  refine congrArg (fun f => MvPolynomial.aeval f (I.Φ p)) (funext fun i => ?_)
  rcases i with v | j <;> simp [coe_aeval_eq_eval, W_lane I H]

omit [Algebra K F] [IsScalarTower B K F] [Fintype σ] in
theorem W_deg {dW dQ m} (H : I.Shape dW dQ m) (s : ι → ℕ → K) (p u) : (I.W s p u).natDegree ≤ dW :=
  natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_C_mul_le _ _).trans (H.dLam i)

omit [Algebra K F] [IsScalarTower B K F] [Fintype σ] in
theorem gate_deg {dW dQ m} (H : I.Shape dW dQ m) (s : ι → ℕ → K) (p : Fin I.k0) :
    (I.gatePoly s p).natDegree ≤ max (2 * dW) (m + dQ) := by
  refine (natDegree_sub_le _ _).trans (max_le_max ?_ ?_)
  · exact MvPolynomial.aeval_natDegree_le _ (H.dΦ p) _ fun i => i.casesOn (fun _ => I.W_deg H s _ _) H.dPw
  · refine natDegree_mul_le.trans (add_le_add H.dZ ?_)
    exact natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_C_mul_le _ _).trans (H.dQc i)

omit [IsScalarTower B K F] [Fintype σ] in
/-- gate-quotient Schwartz-Zippel step -/
theorem gate_sz {dW dQ m} (H : I.Shape dW dQ m) (s : ι → ℕ → K) (Fo : Finset F) :
    (Fo.filter fun r => ¬ I.Gates s ∧ ∀ p, aeval r (I.gatePoly s p) = 0).card
      ≤ max (2 * dW) (m + dQ) := by
  by_cases hg : I.Gates s
  · simp [hg]
  · obtain ⟨l, p, hp⟩ : ∃ l p, MvPolynomial.aeval
        (Sum.elim (fun v : Fin I.k0 × σ => I.bit (s (I.lane l) v.1) v.2)
          fun j => (I.pw j).eval (I.h l)) (I.Φ p) ≠ 0 := by
      simpa [Gates] using hg
    have h0 : I.gatePoly s p ≠ 0 := by
      intro h; apply hp; rw [← I.gate_lane H, h, eval_zero]
    refine le_trans (card_le_card ?_) ((roots_le _ h0 Fo).trans (I.gate_deg H s p))
    intro r hr
    exact mem_filter.2 ⟨(mem_filter.1 hr).1, (mem_filter.1 hr).2.2 p⟩

omit [Algebra K F] [IsScalarTower B K F] [Fintype σ] in
/-- glue step: for EVERY fixed (c, cM), at most Ng values of theta -/
theorem glue_sz (T : (ι → K[X]) × E[X]) (c : ι → E) (cM : E) (Θ : Finset E) :
    (Θ.filter fun θ => ¬ I.Glue (I.sym T) ∧ (I.Psi T c cM).eval θ = 0).card ≤ I.Ng := by
  by_cases hg : I.Glue (I.sym T)
  · simp [hg]
  · obtain ⟨ρ, hρ, hp⟩ : ∃ ρ < I.Ng, ∑ i, ∑ p ∈ range I.P, I.Gm ρ i p * I.sym T i p ≠ I.xr ρ := by
      simpa [Glue] using hg
    have h0 : I.Psi T c cM ≠ 0 := by
      intro h
      have := congrArg (fun f => coeff f (ρ + 1)) h
      simp only [Psi, coeff_add, finsetSum_coeff, coeff_monomial, coeff_C, coeff_zero,
        Nat.add_right_cancel_iff, sum_ite_eq', mem_range, hρ, ite_true, Nat.succ_ne_zero, ite_false,
        add_zero, map_eq_zero] at this
      exact hp (sub_eq_zero.1 this)
    have hd : (I.Psi T c cM).natDegree ≤ I.Ng := by
      rw [Psi, natDegree_add_C]
      exact natDegree_sum_le_of_forall_le _ _ fun j hj =>
        (natDegree_monomial_le _).trans (mem_range.1 hj)
    refine le_trans (card_le_card ?_) ((roots_le _ h0 Θ).trans hd)
    intro r hr
    exact mem_filter.2 ⟨(mem_filter.1 hr).1, by simpa using (mem_filter.1 hr).2.2⟩

end IOP
end BinaryTwoChallenge
#print axioms BinaryTwoChallenge.IOP.gate_sz
#print axioms BinaryTwoChallenge.IOP.glue_sz
