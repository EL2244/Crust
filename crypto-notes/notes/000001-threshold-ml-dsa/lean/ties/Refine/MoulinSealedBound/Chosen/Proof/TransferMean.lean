import Refine.MoulinSealedBound.Chosen.Proof.Plan
import Refine.MoulinSealedBound.Proof.TransferMean
/-! # From fixed tables to the mean -/
noncomputable section
namespace Refine.MoulinSealedBound.Chosen
open Rust hiding le
open Classical Finset Function Common Common.Threshold MoulinMajority Shared.Games Moulin.Proof Aeneas.Std moulin_majority
open MoulinMajority.Sealed.OnBytes (Feed Word block Setting Point Proc Want Steps Source faceOf printed)
open MoulinMajority.Sealed.OnBytes.Chosen MoulinMajority.Sealed.OnBytes.Chosen.Making
open MoulinMajority.Sealed.OnBytes.Chosen.RealKem (Purse decaps encaps)
open MoulinMajority.Sessions (types Shares)
open Refine.Moulin (Tables Rest upper slice Laid Formed part ShareIs)
open Moulin.Proof.Box (Ora)
open MeasureTheory
open scoped ENNReal
variable {G : Setup} {α : Type}

abbrev Spare (G : Setup) := Point G ⊕ More G
abbrev Spare.Ans (G : Setup) : Spare G → Type := Two Point.Ans More.Ans
/-- The oracles of the game on bytes, from a drawn table and the spare ones. -/
def tab (X : Tables) (e : (z : Spare G) → Spare.Ans G z) : (z : Making.Octet G) → Making.Octet.Ans G z
  | .inl (.inl z) => X.ora z | .inl (.inr (.inl f)) => X.fn f | .inl (.inr (.inr x)) => e (.inl x) | .inr x => e (.inr x)
def regroup : Making.Octet G → Refine.Moulin.Point ⊕ Spare G
  | .inl (.inl z) => .inl (.inl z) | .inl (.inr (.inl f)) => .inl (.inr f) | .inl (.inr (.inr x)) => .inr (.inl x) | .inr x => .inr (.inr x)
def ungroup : (z : Making.Octet G) → Two Refine.Moulin.Point.Ans (Spare.Ans G) (regroup z) → Making.Octet.Ans G z
  | .inl (.inl _), v => v | .inl (.inr (.inl _)), v => v | .inl (.inr (.inr _)), v => v | .inr _, v => v
theorem countable_spare : ∀ x : Spare G, Countable (Spare.Ans G x) := fun x => by
  rcases x with x | x
  · exact countable_point x
  · cases x <;> infer_instance
theorem fixed_regroup {β : Type} (K : MoulinMajority.Kem) (r : Rest) (d e) (p : Making.Octets G β) :
    fixed (bothOf d e) (p.via fun z => ungroup z <$> call (R := Two Refine.Moulin.Point.Ans (Spare.Ans G)) (regroup z)) = fixed (tab (tablesOf K r d) e) p := by
  induction p with
  | ret a => rfl
  | draw u k ih => exact congrArg u.bind (funext ih)
  | ask z k ih => rcases z with (z | z | z) | z <;> exact ih _
theorem upper_le (K : MoulinMajority.Kem) (r : Rest) (p : Making.Octets G Prop) (f : Refine.Moulin.Drawn → ℝ≥0∞)
    (h : ∀ d e, f d ≤ fixed (tab (tablesOf K r d) e) p True) : upper f ≤ (Env.random (Making.Octet.law G)).Pr p := by
  have := countable_spare (G := G); have := countable_drawn
  have _ : ∀ z : Refine.Moulin.Point, DiscreteMeasurableSpace z.Ans := fun _ => ⟨fun _ => trivial⟩
  let q := p.via fun z => ungroup z <$> call (R := Two Refine.Moulin.Point.Ans (Spare.Ans G)) (regroup z)
  have e₁ : lazy (laws Refine.Moulin.Point.dist (laws Point.law More.law)) q (fun _ => none) = lazy (Making.Octet.law G) p fun _ => none :=
    Hop.tables.1 _ _ _ _ _ _ _ regroup ungroup p (by rintro ((_ | _ | _) | _) ((_ | _ | _) | _) u <;> cases u <;> rfl)
      (by rintro ((_ | _ | _) | _) <;> exact PMF.map_id _)
  rw [Env.Pr, Common.Ladder.law_random, ← e₁, ← ExpandA.Swap.lazy_aside]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  rw [← avg_true, lazy_eq_integral]
  refine iInf_le_of_le (fun d => avg (fixed d (aside (laws Point.law More.law) q)) fun b => if b then 1 else 0)
    (iInf_le_of_le (measurable_fixed _ _) (iInf_le_of_le (fun d => ?_) le_rfl))
  exact (le_aside _ d q _ fun e => (h d e).trans_eq (congrArg (· True) (fixed_regroup K r d e p).symm)).trans_eq (avg_true _).symm
end Refine.MoulinSealedBound.Chosen
