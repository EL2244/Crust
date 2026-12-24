import Ml87.Glaze.Centred.Game.Proof.Seeded.Cells
-- A copy of `Glaze.Centred.Game.Proof.Seeded.Deal` at the constants of ML-DSA-87.
/-! # The distribution of one deal with its table -/
noncomputable section
namespace Glaze.Game.Seeding
open Common hiding Vec
open Classical Function
open Finset hiding image
open scoped ENNReal
variable {ρ : Row}

/-- The table after the first call of a deal. -/
def first (m : B32) (x : Expanded ρ) : Tab (Ora₄.Ans (ρ := ρ)) | .stream a => if a = m then some x else none | _ => none
theorem mean_first (m : B32) (φ) : mean (lawWith (ro Ora₄.law) (ora₄ (ρ := ρ) (.stream m)) fun _ => none) φ =
    mean (Common.unif (Expanded ρ)) fun x => φ (x, first m x) := by
  refine (mean_new _ rfl φ).trans (congrArg _ (funext fun x => congrArg φ (Prod.ext rfl (funext fun z => ?_))))
  by_cases e : z = .stream m
  · subst e; simp [first]
  · simp only [update_of_ne e]
    cases z <;> first | rfl | exact (if_neg fun c => e (by rw [c])).symm
/-- **One deal**: the values come first, then uniform names, and the table holds the values at these names. -/
theorem mean_dealing (oneKey : Bool) (φ) : mean (lawWith (ro Ora₄.law) (dealing ρ oneKey) fun _ => none) φ =
    mean (deal ρ) fun d => mean (Common.unif (Rest ρ)) fun r => mean (Common.unif (Names ρ)) fun a =>
      φ ((d, a.2.1, a.2.2.1, r), table oneKey d r a) := by
  have start : mean (lawWith (ro Ora₄.law) (dealing ρ oneKey) fun _ => none) φ = mean (Common.unif B32) fun m =>
      mean (Common.unif (Expanded ρ)) fun x => mean (deal ρ) fun d => mean (Common.unif (Finset (Party ρ) → B32)) fun κ =>
        φ ((d, x), table oneKey d x.2.2 (m, x.1, x.2.1, κ)) := by
    simp only [dealing, mean_lawWith_sample_seq]
    refine congrArg _ (funext fun m => ?_)
    rw [mean_lawWith_seq, mean_first]
    refine congrArg _ (funext fun x => ?_)
    cases oneKey
    · simp only [Bool.false_eq_true, if_false, mean_lawWith_seq, mean_lawWith_pure, deal, mean_bind', mean_pure']
      refine (law_every piecePlace (piece_cell x.1) (first m x) (fun z a => ?_) _).trans (congrArg _ (funext fun s => ?_))
      · cases z <;> first | rfl | exact (a rfl).elim
      have cell := fun G => group_cell x (∑ U with Disjoint U.1 G, s U) G
      have := law_every groupPlace cell (fun z => (piecePlace z).elim (first m x z) fun U => pieceCell x.1 U (s U) z)
        (fun z a => by cases z <;> first | rfl | exact (a rfl).elim)
      refine (this _).trans ?_
      rw [mean_pairs]
      refine congrArg _ (funext fun e => congrArg _ (funext fun κ => congrArg φ (Prod.ext rfl (funext fun z => ?_))))
      cases z <;> simp [groupPlace, piecePlace, table, groupCell, pieceCell, first]
    · simp only [if_true, mean_lawWith_map]
      rw [mean_new _ rfl]
      refine congrArg _ (funext fun d => (mean_const (Common.unif _) _).symm.trans
        (congrArg _ (funext fun κ => congrArg φ (Prod.ext rfl (funext fun z => ?_)))))
      by_cases e : z = .whole x.2.1
      · subst e; simp [table]
      · refine (update_of_ne e ..).trans ?_
        cases z <;> simp [table, first]
        exact fun c => e (by rw [c])
  rw [start]
  refine ((congrArg _ (funext fun m => mean_comm _ (deal ρ) _)).trans (mean_comm _ (deal ρ) _)).trans (congrArg _ (funext fun d => ?_))
  let e : B32 × Expanded ρ × (Finset (Party ρ) → B32) ≃ Rest ρ × Names ρ :=
    ⟨fun y => (y.2.1.2.2, y.1, y.2.1.1, y.2.1.2.1, y.2.2), fun y => (y.2.1, (y.2.2.1, y.2.2.2.1, y.1), y.2.2.2.2), fun _ => rfl, fun _ => rfl⟩
  have := mean_unif_congr e fun y => φ ((d, y.2.2.1, y.2.2.2.1, y.1), table oneKey d y.1 y.2)
  rw [mean_unif_prod (α := Rest ρ), mean_unif_prod] at this
  exact .trans (congrArg _ (funext fun m => (mean_unif_prod fun y : Expanded ρ × _ =>
    φ ((d, y.1), table oneKey d y.1.2.2 (m, y.1.1, y.1.2.1, y.2))).symm)) this

end Glaze.Game.Seeding
