import Sylvanite.Proof.Math.Quantum.Hybrid
import Sylvanite.Proof.Math.Quantum.Dephase
import Sylvanite.Proof.Math.Quantum.Den
import Sylvanite.Proof.Math.Oracle.Eager
import Sylvanite.Proof.Math.Oracle.Hidden
/-! A uniform function that a Kraus program reads classically may be drawn as it is read. -/
open ENNReal
namespace Sylvanite.Quantum
variable {B X J N σ α : Type} {RX : X → Type} [Fintype B] [Fintype J] [DecidableEq J] [Fintype N]
  [Nonempty N]

/-- The mean over the functions that extend `ρ`. -/
noncomputable def meanOn (ρ : Log J fun _ => N) (f : (J → N) → ℝ≥0∞) : ℝ≥0∞ :=
  Ex (PMF.uniformOfFintype (J → N)) fun F => f (ρ.overlay F)

omit [Fintype B] in
theorem wp_ex' {β : Type} (m : KProg B α) (p : PMF β) (f : β → α → Vec B → ℝ≥0∞) (ψ) :
    wp m (fun a φ => Ex p fun b => f b a φ) ψ = Ex p fun b => wp m (f b) ψ := by
  induction m generalizing ψ with
  | pure a => rfl
  | query i k ih =>
    simp only [wp_query, ih]
    simp only [Ex, Finset.mul_sum]
    exact (Summable.tsum_finsetSum fun _ _ => ENNReal.summable).symm
  | sample q k ih => simp only [wp_sample, ih]; exact Hidden.ex_comm ..

theorem meanOn_ro (q : J) (ρ : Log J fun _ => N) (f : N → (J → N) → ℝ≥0∞) :
    meanOn ρ (fun F => f (F q) F) =
      Ex (ro (unif fun _ => N) q ρ) fun o => meanOn o.2 (f o.1) := by
  have := congrArg (Ex · fun o => f o.1 o.2) (ro_complete (unif fun _ : J => N) q ρ)
  have u : Privacy.piPMF (unif fun _ : J => N) = PMF.uniformOfFintype (J → N) :=
    Privacy.piPMF_uniform (α := fun _ : J => N)
  simpa only [ex_bind, ex_map, complete, u, meanOn] using this.symm

theorem meanOn_sim {k : (J → N) → ∀ x, σ → KProg B (RX x × σ)}
    {kl : ∀ x, σ × Log J (fun _ => N) → KProg B (RX x × (σ × Log J fun _ => N))}
    (step : ∀ x s ρ (f : (J → N) → RX x × σ → Vec B → ℝ≥0∞) ψ,
      meanOn ρ (fun F => wp (k F x s) (f F) ψ) =
        wp (kl x (s, ρ)) (fun o φ => meanOn o.2.2 fun F => f F (o.1, o.2.1) φ) ψ)
    (c : Comp X RX α) (s ρ) (f : (J → N) → α × σ → Vec B → ℝ≥0∞) (ψ) :
    meanOn ρ (fun F => wp (c.sim (k F) s) (f F) ψ) =
      wp (c.sim kl (s, ρ)) (fun o φ => meanOn o.2.2 fun F => f F (o.1, o.2.1) φ) ψ := by
  induction c generalizing s ρ ψ with
  | pure a => rfl
  | sample p c ih => simp only [wp_sim_sample, ← ih]; exact Hidden.ex_comm ..
  | query x c ih =>
    simp only [wp_sim_query]
    rw [step x s ρ fun F o φ => wp ((c o.1).sim (k F) o.2) (f F) φ]
    simp only [ih]

end Sylvanite.Quantum
