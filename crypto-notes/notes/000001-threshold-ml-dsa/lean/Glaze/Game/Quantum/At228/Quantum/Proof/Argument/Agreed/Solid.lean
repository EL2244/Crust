import Glaze.Game.Quantum.At228.Quantum.Proof.Argument.Agreed.Plan
import Glaze.Game.Quantum.At228.Proof.Argument.Sound
import Glaze.Game.Quantum.At228.Proof.Argument.Degree
/-! # The board rarely differs: one proof over given leaves is sound -/
namespace Glaze.Game.At228.Argument
export Glaze.Game.Argument (Able Single Takes anyOf_none anyOf_spec binds notes poly_degree_lt upTo)
end Glaze.Game.At228.Argument
noncomputable section
namespace Glaze.Game.At228.Quantum.Argument.Agree
open Common hiding Vec
open Common.Threshold Polynomial Function Classical _root_.Quantum
open _root_.Quantum.Extract (Call DB first Slot beside lift)
open Finset hiding image
open At228.Argument (Able binds upTo Takes notes IsChallenge tested HidesRow gaps agreeing colsOf Leads Single Runs)
open scoped ENNReal
namespace Luck
open At228.Argument (anyOf_none anyOf_spec degreeTest places points_law poly_degree_lt)
variable {t : At228.Test} {xs : Leaves'} {γ : Fin 22 → Rows}

theorem passes_some {p v} : passes t xs γ p = some v ↔
    xs p = some v ∧ ∀ j, (poly (t j)).eval (pointAt p) = v.2 j + ∑ k, ∑ r, γ j k r * v.1 k r := by
  simp only [passes, Option.filter_eq_some_iff, decide_eq_true_eq]
/-- If 91 positions pass and the challenge hides no row, the rows fit polynomials. -/
theorem rowsIn_some (luck : ¬ HidesRow {p | xs p ≠ none} (fun p => (xs p).getD 0) γ)
    (many : 91 ≤ #(univ.filter fun p => passes t xs γ p ≠ none)) : rowsIn t xs γ ≠ none := by
  have pass {p} (hp : p ∈ univ.filter fun p => passes t xs γ p ≠ none) : ∃ v, xs p = some v ∧
      ∀ j, (poly (t j)).eval (pointAt p) = v.2 j + ∑ k, ∑ r, γ j k r * v.1 k r :=
    (Option.ne_none_iff_exists'.1 (mem_filter.1 hp).2).imp fun _ => passes_some.1
  choose R d fit using (degreeTest _ _).2 γ luck (univ.filter fun p => passes t xs γ p ≠ none)
    (fun p hp => mem_filter.2 ⟨mem_univ _, by obtain ⟨v, e, -⟩ := pass hp; simp [e]⟩) fun j =>
      ⟨poly (t j), Order.lt_succ_iff.1 (poly_degree_lt _), fun p hp => by
        obtain ⟨v, e, h⟩ := pass hp; simpa only [e, Option.getD_some] using h j⟩
  refine fun z => anyOf_none.1 z R ⟨many, d, fun p v hv k r => ?_⟩
  simpa only [(passes_some.1 hv).1, Option.getD_some] using fit k r p (mem_filter.2 ⟨mem_univ _, by rw [hv]; simp⟩)

end Luck
open Luck
open At228.Argument (anyOf_spec places points_law)

theorem solid : Solid := by
  intro Γ lv γ t q v n w γ' e test G law ids all luck few
  have pass (p) (hp : p ∈ w.2) : ∃ top, passes test (lv t.1 t.2.2.2.2.1) γ' p = some (leafValues γ' test e v p top) :=
    (all p hp).imp fun top a => passes_some.2 ⟨a, fun j => (sub_add_cancel ..).symm⟩
  have many (sub : w.2 ⊆ G) : 91 ≤ #G := not_lt.1 fun lt => few ⟨by omega, sub⟩
  obtain no | ⟨R, hR⟩ := (rowsIn test (lv t.1 t.2.2.2.2.1) γ').eq_none_or_eq_some
  · have spots : G = univ.filter fun p => passes test (lv t.1 t.2.2.2.2.1) γ' p ≠ none := by
      unfold G spotsIn
      rw [no]; rfl
    rw [spots] at many
    exact (rowsIn_some (luck (tested t) (by simp)) (many fun p hp => mem_filter.2 ⟨mem_univ _, by
      obtain ⟨top, a⟩ := pass p hp; exact fun z => nomatch a.symm.trans z⟩) no).elim
  obtain ⟨-, deg, fit⟩ := anyOf_spec hR
  have spots : G = agreeing R e v := by
    unfold G spotsIn
    rw [hR]; rfl
  have law := points_law law
  rw [spots] at many
  have true := places.2.1 R e v deg (many fun p hp => by
    obtain ⟨top, a⟩ := pass p hp
    exact places.1 γ' test e v p top R law.1 law.2 fun k r => (fit p _ a k r).symm)
  refine ⟨R, hR, by_contra fun no => luck (.mix t) (by simp) ⟨R, hR, no, fun j =>
    ⟨q.1 j, q.2 j, by_contra fun ne => luck (.points t q) (by simp) ⟨R, hR, ⟨j, ne⟩, ?_⟩⟩⟩⟩
  rwa [show v.1 = _ from funext fun i => funext fun g => true i g] at ids

end Glaze.Game.At228.Quantum.Argument.Agree
