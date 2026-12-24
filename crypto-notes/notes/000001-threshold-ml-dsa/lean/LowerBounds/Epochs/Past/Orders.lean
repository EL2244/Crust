import LowerBounds.Epochs.Past.Statement
import LowerBounds.Epochs.Profiles.Proof.Bound
/-! # All relabellings side by side turn a mean square of errors into a bound on each error -/
noncomputable section
namespace LowerBounds.Epochs.Past
open Finset LowerBounds.Epochs.Profiles
open LowerBounds.Looks (Sets mem_smul smul_val exists_smul expect_orbit mean_square)
open scoped BigOperators

/-- The relabellings of the epochs, and of the parties in each epoch. -/
abbrev Gr (E N : ℕ) := Equiv.Perm (Fin E) × (Fin E → Equiv.Perm (Fin N))

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {E N T : ℕ}

/-- All relabellings of epochs and parties side by side. -/
def sym (X : Scheme H (fun _ : Fin E => N) fun _ => T) (c : ℝ) : Scheme (PiLp 2 fun _ : Gr E N => H) (fun _ : Fin E => N) fun _ => T :=
  ⟨WithLp.toLp 2 fun _ => c • X.key, fun e S i => WithLp.toLp 2 fun g =>
    c • (X.part : Fin E → Sets N T → Fin N → H) (g.1.symm e) (g.2 (g.1.symm e) • S) (g.2 (g.1.symm e) i)⟩

theorem comp_mem (X : Scheme H (fun _ : Fin E => N) fun _ => T) (c : ℝ) {s : Fin E → ℕ} (u : Reader (fun _ => N) s) (g : Gr E N)
    {w} (hw : w ∈ Submodule.span ℝ ((sym X c).seen u)) :
    ∃ v ∈ Submodule.span ℝ (X.seen (r := fun e => s (g.1 e)) fun e => g.2 e • u (g.1 e)), w g = c • v := by
  induction hw using Submodule.span_induction with
  | zero => exact ⟨0, zero_mem _, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha, ea⟩ := hx; obtain ⟨b, hb, eb⟩ := hy
    exact ⟨a + b, add_mem ha hb, by simp [ea, eb]⟩
  | smul t x _ hx =>
    obtain ⟨a, ha, ea⟩ := hx
    exact ⟨t • a, Submodule.smul_mem _ _ ha, by simp [ea, smul_comm t c]⟩
  | mem x hx =>
    obtain ⟨e, S, ⟨i, hi, rfl⟩ | rfl⟩ := hx <;> obtain ⟨e, rfl⟩ := g.1.surjective e
    · refine ⟨X.part e (g.2 e • S) (g.2 e i), Submodule.subset_span ⟨e, g.2 e • S, Or.inl ⟨g.2 e i, ?_, rfl⟩⟩, by simp [sym]⟩
      exact mem_inter.2 ⟨(mem_smul _ _ _).2 (mem_inter.1 hi).1, (mem_smul _ _ _).2 (mem_inter.1 hi).2⟩
    · refine ⟨_, Submodule.subset_span ⟨e, g.2 e • S, Or.inr rfl⟩, ?_⟩
      simp [sym, smul_sub, smul_sum, smul_val, WithLp.ofLp_sum]

theorem mean_readers {s : Fin E → ℕ} (U : Reader (fun _ => N) s) (f : Reader (fun _ => N) s → ℝ) :
    𝔼 γ : Fin E → Equiv.Perm (Fin N), f (fun e => γ e • U e) = 𝔼 v, f v :=
  expect_orbit (G := Fin E → Equiv.Perm (Fin N)) univ (mem_univ U) (fun _ _ _ => mem_univ _) (fun v _ => by
    choose γ h using fun e => exists_smul (J := U e) (J' := U e) (K := v e) (K' := v e) (by simp)
    exact ⟨γ, funext fun e => (h e).1⟩) f

/-- The weight of one relabelling. -/
def cc (E N : ℕ) : ℝ := √(Fintype.card (Gr E N) : ℝ)⁻¹

theorem c2 (f : Gr E N → ℝ) : ∑ g, cc E N ^ 2 * f g = 𝔼 ρ, 𝔼 γ, f (ρ, γ) := by
  rw [← mul_sum, cc, Real.sq_sqrt (by positivity), ← expect_product, univ_product_univ, Fintype.expect_eq_sum_div_card, div_eq_inv_mul]

theorem step (r : Fin E → ℕ) (X : Scheme H (fun _ : Fin E => N) fun _ => T) (π : Equiv.Perm (Fin E))
    (u : Reader (fun _ => N) fun e => r (π e)) :
    ∑ g : Gr E N, cc E N ^ 2 * X.error (r := fun e => r (π (g.1 e))) (fun e => g.2 e • u (g.1 e)) ^ 2 =
      𝔼 π : Equiv.Perm (Fin E), 𝔼 u : Reader (fun _ => N) (fun e => r (π e)), X.error u ^ 2 := by
  rw [c2]
  set F : Equiv.Perm (Fin E) → ℝ := fun π => 𝔼 u : Reader (fun _ => N) (fun e => r (π e)), X.error u ^ 2
  have a : ∀ ρ : Equiv.Perm (Fin E), 𝔼 γ : Fin E → Equiv.Perm (Fin N),
      X.error (r := fun e => r (π (ρ e))) (fun e => γ e • u (ρ e)) ^ 2 = F (π * ρ) := fun ρ =>
    mean_readers (s := fun e => r (π (ρ e))) (fun e => u (ρ e)) fun v => X.error v ^ 2
  exact (expect_congr rfl fun ρ _ => a ρ).trans (expect_equiv (Equiv.mulLeft π) (by simp) fun ρ _ => rfl)

theorem keeps_sym (r : Fin E → ℕ) (X : Scheme H (fun _ : Fin E => N) fun _ => T)
    (h : 1 ≤ 𝔼 π : Equiv.Perm (Fin E), 𝔼 u : Reader (fun _ => N) (fun e => r (π e)), X.error u ^ 2) : Keeps (sym X (cc E N)) r := fun π u => by
  refine (Metric.le_infDist ⟨0, Submodule.zero_mem _⟩).2 fun w hw => ?_
  rw [dist_eq_norm]
  refine (pow_le_pow_iff_left₀ zero_le_one (norm_nonneg _) two_ne_zero).1 ?_
  rw [one_pow, PiLp.norm_sq_eq_of_L2]
  refine h.trans ((step r X π u).ge.trans (sum_le_sum fun g _ => ?_))
  obtain ⟨v, hv, e⟩ := comp_mem X _ u g hw
  have : ((sym X (cc E N)).key - w) g = cc E N • (X.key - v) := by simp [sym, e, smul_sub]
  rw [this, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ Metric.infDist_nonneg ?_ 2) (sq_nonneg _)
  rw [← dist_eq_norm]
  exact Metric.infDist_le_dist_of_mem hv

theorem size_sym (X : Scheme H (fun _ : Fin E => N) fun _ => T) (e : Fin E) {p : Sets N T × Fin N} (hp : p ∈ pairs N T) :
    ‖(sym X (cc E N)).part e p.1 p.2‖ ^ 2 = 𝔼 e, X.size e := by
  have a : ∀ e', 𝔼 γ : Fin E → Equiv.Perm (Fin N), ‖X.part e' (γ e' • p.1) (γ e' p.2)‖ ^ 2 = X.size e' := fun e' =>
    (expect_one (A := fun _ => Equiv.Perm (Fin N)) e' fun σ => ‖X.part e' (σ • p.1) (σ p.2)‖ ^ 2).trans (mean_square (X.part e') (mem_pairs.1 hp))
  rw [PiLp.norm_sq_eq_of_L2]
  refine (sum_congr rfl (g := fun g : Gr E N => cc E N ^ 2 * ‖X.part (g.1.symm e) (g.2 (g.1.symm e) • p.1) (g.2 (g.1.symm e) p.2)‖ ^ 2)
    fun g _ => by simp [sym, norm_smul, mul_pow]).trans ?_
  rw [c2]
  refine (expect_congr rfl fun ρ _ => a (ρ.symm e)).trans ?_
  refine (expect_equiv (g := fun ρ : Equiv.Perm (Fin E) => X.size (ρ • e)) (Equiv.inv _) (by simp) fun ρ _ => rfl).trans
    (expect_orbit (G := Equiv.Perm (Fin E)) univ (mem_univ e) (fun _ _ _ => mem_univ _) (fun e' _ => ⟨Equiv.swap e e', by simp⟩) X.size)

/-- The bound for one profile, from the mean square of the errors over all orders and sets. -/
theorem rms (r : Fin E → ℕ) (X : Scheme H (fun _ : Fin E => N) fun _ => T) (hE : 1 ≤ E) (hr : ∀ e, r e < T) (hN : T ≤ N)
    (h : 1 ≤ 𝔼 π : Equiv.Perm (Fin E), 𝔼 u : Reader (fun _ => N) (fun e => r (π e)), X.error u ^ 2) :
    value N T (total N T r) ≤ 𝔼 e, X.size e := by
  have : Nonempty (Fin E) := ⟨⟨0, hE⟩⟩
  refine (one_holds _ E N T r (sym X (cc E N)) hE hr hN (keeps_sym r X h)).trans_eq ?_
  exact (expect_congr rfl fun e _ => (expect_congr rfl fun p hp => size_sym X e hp).trans
    (expect_const (pairs_nonempty (hr ⟨0, hE⟩) hN) _)).trans (expect_const univ_nonempty _)

theorem orders_holds : ClaimOrders := fun H _ _ E N T r X hE hr hN h => by
  let L : H →ₗᵢ[ℝ] SeparationQuotient H := ⟨(SeparationQuotient.mkCLM ℝ H).toLinearMap, fun _ => rfl⟩
  simpa only [Scheme.size_map] using rms r (X.map L) hE hr hN (by simpa only [Scheme.error_map] using h)

end LowerBounds.Epochs.Past
