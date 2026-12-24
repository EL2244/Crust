import Graupel.Proof.Gauss.Core.Dom
import Shared.Gauss.Lemmas.GadgetFreshGraupel
open Common.Hop
noncomputable section
namespace Graupel.Proof.Signer.Bridge
open Classical Function MeasureTheory Graupel.Proof.Games Common Graupel.Proof.Hops Graupel.Proof.Hops.Core
open scoped ENNReal
variable {J V ι Ξ Q α σ τ W γ' : Type}

theorem avg_congr_on {p : PMF γ'} {f f' : γ' → ℝ≥0∞} (h : ∀ b ∈ p.support, f b = f' b) : avg p f = avg p f' :=
  le_antisymm (avg_mono_on fun b hb => (h b hb).le) (avg_mono_on fun b hb => (h b hb).ge)
theorem avg_ind (p : PMF Bool) : avg p indB = p true := by simp [avg, indB]
theorem exists_nat (q : PMF γ') : ∃ (q' : PMF ℕ) (e : ℕ → γ'), (∀ m, e m ∈ q.support) ∧
    ∀ φ, avg q' (fun m => φ (e m)) = avg q φ := by
  obtain ⟨e, he⟩ := q.support_countable.exists_eq_range q.support_nonempty
  refine ⟨q.map (invFun e), e, fun m => he ▸ Set.mem_range_self m, fun φ => ?_⟩
  rw [avg_map]
  exact avg_congr_on fun b hb => congrArg φ (invFun_eq (Set.mem_range.1 (he ▸ hb)))
theorem map_meas {O N N' : Type} [MeasurableSpace O] [Countable N] {κ : O → PMF N} (h : ∀ c, Measurable fun y => κ y c)
    (g : N → N') (c : N') : Measurable fun y => (κ y).map g c := by
  simp only [PMF.map_apply]
  exact Measurable.tsum fun a => by split_ifs; exacts [h a, measurable_const]

end Graupel.Proof.Signer.Bridge
