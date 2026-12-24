import Common.OracleGames.Proof.Law
import Common.OracleGames.Proof.Mean
import Moulin.Proof.Oracle.Lifted.Base
/-! # Means over tables that agree with the answers drawn so far -/
open Shared.Games.Lifted
noncomputable section
namespace Common
open Classical Function Shared.Games MeasureTheory
open scoped ENNReal
variable {Z α β : Type} {V : Z → Type} [∀ z, MeasurableSpace (V z)] [∀ z, DiscreteMeasurableSpace (V z)] [∀ z, Countable (V z)]
  (ν : (z : Z) → PMF (V z))

theorem avg_map' (p : PMF β) (f : β → α) (φ : α → ℝ≥0∞) : avg (p.map f) φ = avg p (φ ∘ f) := by
  rw [PMF.map, avg_bind]; simp only [Function.comp, avg_pure]; rfl
theorem avg_bool (p : PMF Bool) (c : ℝ≥0∞) : avg p (fun b => c * if b then 1 else 0) = c * p true := by
  unfold avg; rw [tsum_fintype]; simp [mul_comm]

theorem lazyT_weighted (p : Prog Z V α) (c : α → ℝ≥0∞) (K : α → Prog Z V Bool) (T : Tab V) :
    ∑' r, lazyT ν p T r * (c r.1 * lazy ν (K r.1) r.2 true) =
      ∫⁻ g, ∑' a, fixed (cover T g) p a * (c a * fixed (cover T g) (K a) true) ∂whole ν := by
  have e1 : ∑' r, lazyT ν p T r * (c r.1 * lazy ν (K r.1) r.2 true) =
      avg (lazy ν (p >>= fun a => (fun b => (a, b)) <$> K a) T) fun ab => c ab.1 * if ab.2 then 1 else 0 := by
    rw [lazy_bind, avg_bind]
    refine tsum_congr fun r => ?_
    rw [lazy_map, avg_map']
    exact congrArg _ (avg_bool (lazy ν (K r.1) r.2) (c r.1)).symm
  rw [e1, lazy_eq_integral]
  refine lintegral_congr fun g => ?_
  rw [fixed_bind', avg_bind]
  refine tsum_congr fun a => ?_
  rw [fixed_map', avg_map']
  exact congrArg _ (avg_bool (fixed (cover T g) (K a)) (c a))

omit [∀ z, MeasurableSpace (V z)] [∀ z, DiscreteMeasurableSpace (V z)] [∀ z, Countable (V z)] in
theorem lazyT_support_all (p : Prog Z V α) : ∀ T, ∀ r ∈ (lazyT ν p T).support, ∀ g, Agrees r.2 g → r.1 ∈ (fixed g p).support := by
  induction p with
  | ret a => intro T r hr g _; cases (PMF.mem_support_pure_iff ..).1 hr; exact (PMF.mem_support_pure_iff ..).2 rfl
  | draw q k ih =>
    intro T r hr g hg
    obtain ⟨b, hb, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    exact (PMF.mem_support_bind_iff ..).2 ⟨b, hb, ih b T r hr g hg⟩
  | ask z k ih =>
    intro T r hr g hg
    obtain ⟨v, T₁, h₁, -, hv⟩ := path_ask hr
    rw [fixed, hg z v (grows _ _ r hv z v h₁)]
    exact ih v T₁ r hv g hg
end Common
