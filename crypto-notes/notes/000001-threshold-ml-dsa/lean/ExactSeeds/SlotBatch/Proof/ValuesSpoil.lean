import ExactSeeds.SlotBatch.Proof.ValuesPlain
import LowerBounds.Exact.Proof.Law
/-! # The residues of a batch, given what has opened and the values of the functionality -/
noncomputable section
namespace ExactSeeds.SlotBatch.Proof.Batch
open Classical Finset ExactSeeds.Lines ExactSeeds.SlotBatch.Batch
open Common hiding shown law
open LowerBounds.Exact (law law_bind law_pure law_sample)
open ExactSeeds.Proof
open scoped BigOperators ENNReal

variable {N : ℕ} {G : Program N}
theorem redraw_eq (hG : G.Sound) (s : Start G) (o : Opened) (v : Parts) :
    redraw G s o v = given (draw G s.r) fun ξ => (openedBy s ξ, partsBy s ξ) = (o, v) := by
  unfold redraw
  congr 1
  funext ξ
  refine propext ⟨fun ⟨T, h, a, b⟩ => ?_, fun e => ?_⟩
  · rw [← a, ← b, opened_eq hG h, parts_eq hG (h _) (h _)]
  · obtain ⟨T, h⟩ := exists_true hG s ξ
    exact ⟨T, h, (opened_eq hG h).trans (congrArg Prod.fst e), (parts_eq hG (h _) (h _)).trans (congrArg Prod.snd e)⟩
/-- The distribution of a batch, with no entries. -/
theorem mean_plain (law : BatchLaw) (hG : G.Sound) (s : Start G) (φ : Opened → Parts → ℝ≥0∞) :
    (mean (draw G s.r) fun ξ => φ (openedBy s ξ) (partsBy s ξ)) =
      mean (openings G s.r) fun o => mean (ideal G s.r) fun v => φ o (o.parts G s.r v.1 v.2.1 v.2.2.1) := by
  choose T hT using exists_true hG s
  have := congrArg (mean · fun r => φ r.1 r.2.1) (law N G s (fun ξ => pure (T ξ)) hG fun ξ T' h => by
    obtain rfl : T' = T ξ := (PMF.mem_support_pure_iff _ _).1 h
    exact hT ξ)
  simp only [mean_bind', mean_pure'] at this
  rw [← this]
  exact congrArg _ (funext fun ξ => by rw [opened_eq hG (hT ξ), parts_eq hG (hT ξ _) (hT ξ _)])
/-- The parts and the residues, given all openings. -/
def after (s : Start G) (o : Opened) : PMF (Parts × Residues) := do
  let v ← ideal G s.r
  let ξ ← redraw G s o (o.parts G s.r v.1 v.2.1 v.2.2.1)
  pure (o.parts G s.r v.1 v.2.1 v.2.2.1, { ξ with mask := v.2.2.2 })
theorem mean_after (law : BatchLaw) (hG : G.Sound) (s : Start G) (φ : Opened → Parts → Residues → ℝ≥0∞) :
    (mean (draw G s.r) fun ξ => φ (openedBy s ξ) (partsBy s ξ) ξ) =
      mean (openings G s.r) fun o => mean (after s o) fun y => φ o y.1 y.2 := by
  let ψ (b : Opened × Parts) (ξ : Residues) := mean (maskLaw G.toProgram s.r) fun ζ => φ b.1 b.2 { ξ with mask := ζ }
  have e := mean_given_fibre (draw G s.r) (fun ξ => (openedBy s ξ, partsBy s ξ)) ψ
  rw [mean_map, mean_plain law hG s fun o v => mean (given (draw G s.r) fun ξ => (openedBy s ξ, partsBy s ξ) = (o, v)) (ψ (o, v))] at e
  rw [mean_draw_mask]
  refine e.symm.trans (congrArg _ (funext fun o => ?_))
  simp only [after, mean_bind', mean_pure', redraw_eq hG]
  refine Eq.trans ?_ (mean_ideal_mask s.r _).symm
  exact congrArg _ (funext fun v => mean_comm ..)
/-- What is drawn after the openings fits them. -/
theorem after_fits (law : BatchLaw) (hG : G.Sound) (s : Start G) {o : Opened} (ho : o ∈ (openings G s.r).support)
    {y : Parts × Residues} (hy : y ∈ (after s o).support) : openedBy s y.2 = o ∧ partsBy s y.2 = y.1 := by
  have e := mean_after law hG s fun o v ξ => ind (¬ (openedBy s ξ = o ∧ partsBy s ξ = v))
  simp only [and_self, not_true, ind_neg not_false, mean_const] at e
  have z := e.symm
  rw [mean, ENNReal.tsum_eq_zero] at z
  exact not_not.1 ((mean_ind_eq_zero _ _).1 ((mul_eq_zero.1 (z o)).resolve_left ho) y hy)
end ExactSeeds.SlotBatch.Proof.Batch
