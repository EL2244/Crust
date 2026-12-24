import QuantumRewinding.DifferingSymbolsInstance
/-! The differing-symbols lemma: filled part, gap, search and game, for any circuit with the properties Circ.Hyp. -/
open Finset QuantumRewinding
noncomputable section
namespace KilianRewinding

/-- Φ = c.Φ c.T is the final state, w = Σ‖Z_p Φ‖², τ = ζ/16T², n = ⌈(2τ)^(−1/2)⌉.  The first stage hands over valid
openings (Valid, with the trivial digest), and w ≤ ζ + 8 · (unmeasured minus measured chance of 1). -/
theorem opening_weight_core {E P O S : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [Fintype P] [Fintype O] [Fintype S] (c : Circ E P O S) (h : c.Hyp) {ζ : ℝ} (ζ0 : 0 < ζ) (T0 : 0 < c.T) {n : ℕ}
    (hn : n = ⌈(√(2 * (ζ / (16 * c.T ^ 2))))⁻¹⌉₊) :
    Game.Valid (fun _ => ()) (c.game n) ∧ ∑ p, ‖c.Z p (c.Φ c.T)‖ ^ 2 ≤ ζ + 8 * Game.diff (c.game n) (c.Φ c.T) := by
  refine ⟨h.game_valid n, h.bound ζ0 T0 ?_⟩
  have p : 0 < 2 * (ζ / (16 * (c.T : ℝ) ^ 2)) := by positivity
  have a := pow_le_pow_left₀ (by positivity) (Nat.le_ceil (√(2 * (ζ / (16 * (c.T : ℝ) ^ 2))))⁻¹) 2
  rwa [← hn, inv_pow, Real.sq_sqrt p.le, inv_le_iff_one_le_mul₀ p] at a
/-- The hypotheses hold for a circuit of dimension 3 with w = 1. -/
theorem opening_weight_instance : toyCirc.Hyp ∧ ∑ p, ‖toyCirc.Z p (toyCirc.Φ toyCirc.T)‖ ^ 2 = 1 := ⟨toyCirc_hyp, toyCirc_w⟩
/-- The differing-symbols core averaged over a key, with the absolute advantage over the key. -/
theorem keyed_symbols_core {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {K P O S : Type} [Fintype K] [Fintype P] [Fintype O] [Fintype S] (w : K → ℝ) (w0 : ∀ κ, 0 ≤ w κ)
    (w1 : ∑ κ, w κ = 1) (c : K → Circ E P O S) (h : ∀ κ, (c κ).Hyp) {T n : ℕ} (hT : ∀ κ, (c κ).T = T) (T0 : 0 < T)
    {ζ : ℝ} (ζ0 : 0 < ζ) (hn : n = ⌈(√(2 * (ζ / (16 * T ^ 2))))⁻¹⌉₊) :
    ∑ κ, w κ * ∑ p, ‖(c κ).Z p ((c κ).Φ (c κ).T)‖ ^ 2
      ≤ ζ + 8 * |∑ κ, w κ * Game.diff ((c κ).game n) ((c κ).Φ (c κ).T)| := by
  have a := Finset.sum_le_sum fun κ (_ : κ ∈ univ) => mul_le_mul_of_nonneg_left
    (opening_weight_core (c κ) (h κ) ζ0 (by rw [hT]; exact T0) (n := n) (by rw [hT]; exact hn)).2 (w0 κ)
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, w1, mul_left_comm (w _) 8] at a
  rw [← Finset.mul_sum] at a
  linarith [le_abs_self (∑ κ, w κ * Game.diff ((c κ).game n) ((c κ).Φ (c κ).T))]
/-- On the toy circuit the advantage is forced positive. -/
theorem toy_advantage_positive : ∃ n, 1 / 16 ≤ Game.diff (toyCirc.game n) (toyCirc.Φ toyCirc.T) := by
  have a := (opening_weight_core toyCirc opening_weight_instance.1 (ζ := 1 / 2) (by norm_num) Nat.one_pos rfl).2
  rw [opening_weight_instance.2] at a
  exact ⟨⌈(√(2 * (1 / 2 / (16 * (toyCirc.T : ℝ) ^ 2))))⁻¹⌉₊, by linarith⟩

end KilianRewinding
