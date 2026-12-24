import Quantum.Proof.Compressed.LiftProgram

/-! # A quarter turn

A bound on how far the root of a potential moves when cells turn from the angle 0 to pi/2, and
facts on the number of unrecorded cells. -/

open Classical Finset
open scoped ComplexConjugate

namespace Compressed

variable {C V B B' W L : Type} [Fintype C] [Fintype V] [Fintype B] [Fintype B'] [Fintype W] {K : ℕ}

/-- The root of the potential moves by at most G times the root of the flat part, since sin t integrates to 1, plus a term in ρ k. -/
theorem quarter_turn [Nonempty V] (om : DB C V → ℝ) (Rc : DB C V) (s k : ℕ) (G ρ : ℝ)
    (h0 : ∀ D, 0 ≤ om D) (hG : 0 ≤ G) (hρ : 0 ≤ ρ) (hR : Rate om Rc s G ρ) (θ : C → ℝ)
    (T : B → Finset C) (hT : ∀ b, ∀ j ∈ T b, Rc j = none) (hk : ∀ b, (T b).card ≤ k)
    (Ψ : B → (C → V) → ℂ)
    (hs : ∀ t b D, comp (turn θ (T b) t) (Ψ b) D ≠ 0 → D.AtMost s) :
    |√(∑ b, ∑ D, om D * ‖comp (turn θ (T b) (Real.pi / 2)) (Ψ b) D‖ ^ 2) -
        √(∑ b, ∑ D, om D * ‖comp (turn θ (T b) 0) (Ψ b) D‖ ^ 2)| ≤
      G * √(∑ b, ∑ j ∈ T b, flat j (Ψ b)) + ρ * k * √(nrm Ψ) * (Real.pi / 2) := by
  have p0 : ∀ t b, 0 ≤ ∑ D, om D * ‖comp (turn θ (T b) t) (Ψ b) D‖ ^ 2 := fun t b =>
    sum_nonneg fun D _ => mul_nonneg (h0 D) (by positivity)
  have f0 : ∀ b, 0 ≤ ∑ j ∈ T b, flat j (Ψ b) := fun b =>
    sum_nonneg fun j _ => by unfold flat; positivity
  refine sqrt_turn (fun t => ∑ b, ∑ D, om D * ‖comp (turn θ (T b) t) (Ψ b) D‖ ^ 2)
    (fun t => ∑ b, form om (T b) (comp (turn θ (T b) t) (Ψ b))) _ _
    (fun t => HasDerivAt.fun_sum fun b _ => pot_hasDerivAt om θ (T b) (Ψ b) t)
    (fun t => sum_nonneg fun b _ => p0 t b) (by positivity) (by positivity) fun t ht => ?_
  have hs0 : 0 ≤ Real.sin t :=
    Real.sin_nonneg_of_nonneg_of_le_pi ht.1 (by linarith [ht.2, Real.pi_pos])
  have one : ∀ b, |form om (T b) (comp (turn θ (T b) t) (Ψ b))| ≤
      2 * G * Real.sin t * (√(∑ D, om D * ‖comp (turn θ (T b) t) (Ψ b) D‖ ^ 2) *
        √(∑ j ∈ T b, flat j (Ψ b))) +
      2 * ρ * k * (√(∑ D, om D * ‖comp (turn θ (T b) t) (Ψ b) D‖ ^ 2) * √(∑ h, ‖Ψ b h‖ ^ 2)) := by
    intro b
    have b1 : √(bot (T b) (comp (turn θ (T b) t) (Ψ b))) ≤
        Real.sin t * √(∑ j ∈ T b, flat j (Ψ b)) := by
      rw [← Real.sqrt_sq hs0, ← Real.sqrt_mul (sq_nonneg _)]
      refine Real.sqrt_le_sqrt ?_
      rw [bot, sum_comm, mul_sum]
      refine sum_le_sum fun j hj => (bot_le _ _ j).trans (le_of_eq ?_)
      simp [turn, hj]
    have b2 : ((T b).card : ℝ) ≤ k := by exact_mod_cast hk b
    refine (hR (T b) _ (hT b) (hs t b)).trans ?_
    rw [comp_iso]
    refine le_trans (b := 2 * √(∑ D, om D * ‖comp (turn θ (T b) t) (Ψ b) D‖ ^ 2) *
      (G * (Real.sin t * √(∑ j ∈ T b, flat j (Ψ b))) + ρ * k * √(∑ h, ‖Ψ b h‖ ^ 2)))
      (by gcongr) (le_of_eq (by ring))
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun b _ => one b).trans ?_)
  simp only [sum_add_distrib, ← mul_sum]
  have c1 := Real.sum_sqrt_mul_sqrt_le univ (p0 t) f0
  have c2 := Real.sum_sqrt_mul_sqrt_le univ (p0 t)
    (g := fun b => ∑ h, ‖Ψ b h‖ ^ 2) (fun b => by positivity)
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_left c1 (by positivity))
    (mul_le_mul_of_nonneg_left c2 (by positivity))) (le_of_eq ?_)
  unfold nrm
  ring

omit [Fintype C] [Fintype V] in
theorem loose_of_near {Rc D D' : DB C V} {T : Finset C} {U k : ℕ} (hD : Loose Rc D U)
    (hT : T.card ≤ k) (h : ∀ c ∉ T, D c = D' c) : Loose Rc D' (U + k) := by
  have : {c | D' c ≠ none ∧ Rc c = none} ⊆ {c | D c ≠ none ∧ Rc c = none} ∪ ↑T := by
    intro c hc
    by_cases hcT : c ∈ T
    · exact Or.inr hcT
    · exact Or.inl ⟨h c hcT ▸ hc.1, hc.2⟩
  refine (Set.encard_le_encard this).trans ((Set.encard_union_le _ _).trans ?_)
  rw [Set.encard_coe_eq_coe_finsetCard]
  push_cast
  exact add_le_add hD (by exact_mod_cast hT)

omit [Fintype C] [Fintype V] in
theorem atMost_of_loose {Rc D : DB C V} {i m s : ℕ} (hi : Rc.AtMost i) (hD : Loose Rc D m)
    (hs : i + m ≤ s) : D.AtMost s := by
  have : {c | D c ≠ none} ⊆ {c | Rc c ≠ none} ∪ {c | D c ≠ none ∧ Rc c = none} := by
    intro c hc
    by_cases h : Rc c = none
    · exact Or.inr ⟨hc, h⟩
    · exact Or.inl h
  refine (Set.encard_le_encard this).trans ((Set.encard_union_le _ _).trans
    ((add_le_add hi hD).trans ?_))
  exact_mod_cast hs

theorem Thin.at {Rc : DB C V} {U : ℕ} {Ψ : B → (C → V) → ℂ} (h : Thin Rc U Ψ) (b : B) (D : DB C V)
    (hD : comp (angle Rc) (Ψ b) D ≠ 0) : Loose Rc D U := by
  refine h D fun h0 => hD ?_
  have := (sum_eq_zero_iff_of_nonneg fun b _ => by positivity).mp h0 b (mem_univ b)
  simpa using this

end Compressed
