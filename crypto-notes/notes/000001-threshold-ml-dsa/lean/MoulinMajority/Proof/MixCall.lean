import MoulinMajority.Proof.MixSlice
open Compressed
noncomputable section
open Classical Finset
namespace MoulinMajority.Mix
open Common.Walk
variable {C V B : Type} [Fintype C] [Fintype V] [Nonempty V] [Fintype B]

theorem call_weight (om : DB C V → DB C V → ℝ) (h0 : ∀ Rc D, 0 ≤ om Rc D) (Rc : DB C V) (j : C) (Ψ : St B C V)
    (hj : Rc j = none) (U : ℕ) (hA : Agrees Rc Ψ) (hT : Thin Rc U Ψ) (g Δ : ℝ) (hg : 0 ≤ g) (hΔ : 0 ≤ Δ)
    (hE : ∀ E : DB C V, E j = none → Rc.Within E → Loose Rc E U →
      (chance {u | om (Rc.put j u) (E.put j u) ≠ om Rc E} : ℝ) ≤ g ∧
      (∀ u, om (Rc.put j u) (E.put j u) = om Rc E → om Rc E ≤ om Rc (E.put j u)) ∧
      ∀ u, om (Rc.put j u) (E.put j u) ≠ om Rc E →
        om (Rc.put j u) (E.put j u) + 1 ≤ om Rc (E.put j u) ∧ |om (Rc.put j u) (E.put j u) - om Rc E| ≤ Δ) :
    ∑ v, pot (om (Rc.put j v)) (Rc.put j v) (cut j v Ψ) ≤ pot (om Rc) Rc Ψ + (Δ + Δ ^ 2) * g * nrm Ψ := by
  have hn : nrm Ψ = pot (fun _ => (1 : ℝ)) Rc Ψ := by
    simp only [pot, one_mul]; rw [sum_rho]
  have hk : 0 ≤ (Δ + Δ ^ 2) * g := by positivity
  rw [pot_after (fun v => om (Rc.put j v)) Rc j Ψ, pot_before (om Rc) Rc j Ψ, hn, pot_before (fun _ => (1 : ℝ)) Rc j Ψ, mul_sum,
    ← sum_add_distrib]
  refine sum_le_sum fun b _ => ?_
  rw [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun E _ => ?_
  split_ifs with hEj
  · simp only [one_mul]
    have r0 : 0 ≤ om Rc E * ‖comp (angle Rc) (Ψ b) E‖ ^ 2 +
        ∑ u, om Rc (E.put j u) * ‖comp (angle Rc) (Ψ b) (E.put j u)‖ ^ 2 :=
      add_nonneg (mul_nonneg (h0 _ _) (sq_nonneg _)) (sum_nonneg fun u _ => mul_nonneg (h0 _ _) (sq_nonneg _))
    have r1 : 0 ≤ (Δ + Δ ^ 2) * g * (‖comp (angle Rc) (Ψ b) E‖ ^ 2 +
        ∑ u, ‖comp (angle Rc) (Ψ b) (E.put j u)‖ ^ 2) := by positivity
    by_cases hz : ∀ u, turned Rc j Ψ b E u = 0
    · simp only [hz, norm_zero]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sum_const_zero]
      linarith
    · obtain ⟨u0, hu0⟩ := not_forall.mp hz
      obtain ⟨hW, hL⟩ := rest_ok Rc j hj U Ψ hA hT b E hEj u0 hu0
      obtain ⟨c1, c2, c3⟩ := hE E hEj hW hL
      have out : ∀ u, u ∉ {u | om (Rc.put j u) (E.put j u) ≠ om Rc E} →
          om (Rc.put j u) (E.put j u) = om Rc E ∧ om Rc E ≤ om Rc (E.put j u) := fun u hu => by
        have e : om (Rc.put j u) (E.put j u) = om Rc E := by
          by_contra h; exact hu h
        exact ⟨e, c2 u e⟩
      have k : ∑ u, om (Rc.put j u) (E.put j u) * ‖turned Rc j Ψ b E u‖ ^ 2 ≤
          om Rc E * ‖comp (angle Rc) (Ψ b) E‖ ^ 2 + ∑ u, om Rc (E.put j u) * ‖comp (angle Rc) (Ψ b) (E.put j u)‖ ^ 2 +
          (Δ + Δ ^ 2) * g * ‖comp (angle Rc) (Ψ b) E‖ ^ 2 :=
        slice_weight (turned Rc j Ψ b E) (comp (angle Rc) (Ψ b) E)
          (fun u => comp (angle Rc) (Ψ b) (E.put j u)) (om Rc E) (fun u => om Rc (E.put j u))
          (fun u => om (Rc.put j u) (E.put j u)) {u | om (Rc.put j u) (E.put j u) ≠ om Rc E} g Δ hΔ c1
          out (fun u hu => c3 u hu) (comp_empty Rc j hj Ψ b E hEj) (fun u => comp_held Rc j hj Ψ b E u)
      have x0 : 0 ≤ ∑ u, ‖comp (angle Rc) (Ψ b) (E.put j u)‖ ^ 2 := sum_nonneg fun u _ => sq_nonneg _
      have k2 : (Δ + Δ ^ 2) * g * ‖comp (angle Rc) (Ψ b) E‖ ^ 2 ≤ (Δ + Δ ^ 2) * g *
          (‖comp (angle Rc) (Ψ b) E‖ ^ 2 + ∑ u, ‖comp (angle Rc) (Ψ b) (E.put j u)‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_right x0) hk
      exact k.trans (add_le_add le_rfl k2)
  · simp
end MoulinMajority.Mix
