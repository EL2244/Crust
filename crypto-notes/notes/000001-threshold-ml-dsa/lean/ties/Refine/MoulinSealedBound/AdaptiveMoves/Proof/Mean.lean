import Refine.MoulinSealedBound.AdaptiveMoves.Statement
import Refine.MoulinSealedBound.Proof.TransferMean
/-! # The mean over both kinds of tables -/
noncomputable section
namespace Refine.MoulinSealedBound.AdaptiveMoves
open Classical Finset Function Common Common.Threshold Shared.Games Moulin.Proof
open MoulinMajority.Adaptive.Sealed.OnBytes.Moves MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making
open MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Same (upBidden)
open MoulinMajority (Fun Vals fixedPoint collision)
open MoulinMajority.Adaptive (Setup Party KeyInfo lossFalls forgerFallsLate)
open MoulinMajority.Adaptive.Sessions (types)
open MoulinMajority.Adaptive.Sealed (oldTypes)
open Refine.Moulin (Tables Rest upper part)
open Moulin.Proof.Box (Ora)
open scoped ENNReal
open MeasureTheory
variable {G : Setup} {α β : Type}

theorem lazy_le_aside {Z Z' : Type} {W : Z → Type} {W' : Z' → Type} (ν : (z : Z') → PMF (W' z)) (d : (z : Z) → W z) [∀ z, Countable (W' z)]
    (p : Prog Z' W' Prop) (q : Prog (Z ⊕ Z') (Two W W') Prop) (h : ∀ e, fixed e p True ≤ fixed (bothOf d e) q True) :
    lazy ν p (fun _ => none) True ≤ fixed d (aside ν q) True := by
  let _ : ∀ z, MeasurableSpace (W' z) := fun _ => ⊤
  have _ : ∀ z, DiscreteMeasurableSpace (W' z) := fun _ => ⟨fun _ => trivial⟩
  rw [aside, fixed_keeps, ← avg_true, ← avg_true, lazy_eq_integral, lazy_eq_integral]
  refine lintegral_mono fun e => ?_
  rw [avg_true, avg_true, fixed_half]; exact h _
def regroup : Octet G → Refine.Moulin.Point ⊕ (Spot G ⊕ More G) | .inl z => .inl (.inl z) | .inr (.inl f) => .inl (.inr f) | .inr (.inr x) => .inr x
def ungroup : (z : Octet G) → Two Refine.Moulin.Point.Ans (Two Spot.Ans More.Ans) (regroup z) → Octet.Ans G z
  | .inl _, v => v | .inr (.inl _), v => v | .inr (.inr _), v => v
theorem countable_spare : ∀ x : Spot G ⊕ More G, Countable (Two Spot.Ans More.Ans x) := fun x => by
  rcases x with x | x
  · rcases x with _ | ⟨_, z⟩ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _
    · infer_instance
    · cases z <;> infer_instance
    all_goals infer_instance
  · cases x <;> infer_instance
theorem fixed_regroup (K : MoulinMajority.Kem) (r : Rest) (d e) (p : Octets G β) :
    fixed (bothOf d e) (p.via fun z => ungroup z <$> call (R := Two Refine.Moulin.Point.Ans (Two Spot.Ans More.Ans)) (regroup z)) = fixed (spared (tablesOf K r d) e) p := by
  induction p with
  | ret a => rfl
  | draw u k ih => exact congrArg u.bind (funext ih)
  | ask z k ih => rcases z with z | z | z <;> exact ih _
theorem upper_le (K : MoulinMajority.Kem) (r : Rest) (p : Octets G Prop) (f : Refine.Moulin.Drawn → Spare G Prop)
    (h : ∀ d e, fixed e (f d) True ≤ fixed (spared (tablesOf K r d) e) p True) :
    upper (fun d => lazy (laws Spot.law More.law) (f d) (fun _ => none) True) ≤ (Env.random (Octet.law G)).Pr p := by
  have := countable_spare (G := G); have := countable_drawn
  have _ : ∀ z : Refine.Moulin.Point, DiscreteMeasurableSpace z.Ans := fun _ => ⟨fun _ => trivial⟩
  let q := p.via fun z => ungroup z <$> call (R := Two Refine.Moulin.Point.Ans (Two Spot.Ans More.Ans)) (regroup z)
  have e₁ : lazy (laws Refine.Moulin.Point.dist (laws Spot.law More.law)) q (fun _ => none) = lazy (Octet.law G) p fun _ => none :=
    Hop.tables.1 _ _ _ _ _ _ _ regroup ungroup p (by rintro (_ | _ | _) (_ | _ | _) u <;> cases u <;> rfl)
      (by rintro (_ | _ | _) <;> exact PMF.map_id _)
  rw [Env.Pr, Common.Ladder.law_random, ← e₁, ← ExpandA.Swap.lazy_aside]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  rw [← avg_true, lazy_eq_integral]
  refine iInf_le_of_le (fun d => avg (fixed d (aside (laws Spot.law More.law) q)) fun b => if b then 1 else 0)
    (iInf_le_of_le (measurable_fixed _ _) (iInf_le_of_le (fun d => ?_) le_rfl))
  exact (lazy_le_aside _ d _ q fun e => (h d e).trans_eq (congrArg (· True) (fixed_regroup K r d e p).symm)).trans_eq (avg_true _).symm
end Refine.MoulinSealedBound.AdaptiveMoves
