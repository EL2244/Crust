import ExactSeeds.Proof.BatchPlain
import LowerBounds.Exact.Proof.Law
/-! # The residues of a batch, given what has opened and the values of the functionality -/
noncomputable section
namespace ExactSeeds.Proof.Batch
open Classical Finset ExactSeeds.Lines ExactSeeds.Batch
open Common hiding shown law
open LowerBounds.Exact (law law_bind law_pure law_sample)
open scoped BigOperators ENNReal

/-- A draw may be made in two steps: first a function of it, and then the draw given this value. -/
theorem mean_given_fibre {α β : Type} (p : PMF α) (F : α → β) (φ : β → α → ℝ≥0∞) :
    (mean (p.map F) fun b => mean (given p (F · = b)) (φ b)) = mean p fun a => φ (F a) a := by
  have e (b : β) : p.map F b * mean (given p (F · = b)) (φ b) = mean p fun a => if F a = b then φ b a else 0 := by
    have := mul_mean_given p (F · = b) (φ b)
    rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
    exact this
  rw [mean]
  simp only [e]
  unfold mean
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun a => ?_
  rw [ENNReal.tsum_mul_left, tsum_eq_single (F a) fun b hb => if_neg (Ne.symm hb), if_pos rfl]

variable {N : ℕ} {G : Program N}
/-- The distribution of the masks. -/
def maskLaw (G : Program N) (r : BatchReq N) : PMF (ℕ → PerSlot Fp) := law (masks G.slots r)
/-- The masks may be drawn again. -/
theorem mean_draw_mask (r : BatchReq N) (φ : Residues → ℝ≥0∞) :
    mean (draw G r) φ = mean (draw G r) fun ξ => mean (maskLaw G r) fun ζ => φ { ξ with mask := ζ } := by
  simp only [draw, law_bind, law_pure, mean_bind, mean_pure, maskLaw, mean_const]
  refine congrArg _ (funext fun y => congrArg _ (funext fun x => congrArg _ (funext fun d => ?_)))
  rw [mean_comm]
  exact congrArg _ (funext fun μ => mean_comm ..)
theorem mean_ideal_mask (r : BatchReq N) (φ : (ℕ → Vec 3 ℤ) × (ℕ → Vec 2 ℤ) × (ℕ → Gate) × (ℕ → PerSlot Fp) → ℝ≥0∞) :
    mean (ideal G r) φ = mean (ideal G r) fun v => mean (maskLaw G r) fun ζ => φ (v.1, v.2.1, v.2.2.1, ζ) := by
  simp only [ideal, law_bind, law_pure, mean_bind, mean_pure, maskLaw, mean_const]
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
  let ψ (b : Opened × Parts) (ξ : Residues) := mean (maskLaw G s.r) fun ζ => φ b.1 b.2 { ξ with mask := ζ }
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
end ExactSeeds.Proof.Batch

namespace ExactSeeds.Proof
open Common ExactSeeds.Batch Batch
theorem spoil_of (law : BatchLaw) : Spoil := fun _ G s rule hG h => ext_mean fun φ => by
  have e := mean_after law hG s fun o v ξ => mean (rule ξ) fun T => φ (o, v, ξ, T)
  simp only [after, mean_bind', mean_pure'] at e ⊢
  rw [← e]
  exact congrArg _ (funext fun ξ => mean_congr _ fun T hT => by
    rw [opened_eq hG (h ξ T hT), parts_eq hG (h ξ T hT _) (h ξ T hT _)])
end ExactSeeds.Proof
