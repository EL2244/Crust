import Refine.MoulinHelpedSealed.Proof.Plan
import Common.Hops.Main
import Common.Hops.Proof.ExpandA.Exact
import Common.OracleGames.Proof.Mean
import Common.Ladder.Proof.Law
/-! # From fixed tables to drawn ones -/
noncomputable section
namespace Refine.MoulinHelpedSealed
open Rust hiding le
open Classical Finset Function Common Common.Threshold MoulinMajority MoulinHelped MoulinHelped.Sealed.OnBytes Shared.Games Moulin.Proof Aeneas.Std moulin_majority
open MoulinHelped.Sessions (types holding Shares Room Memory)
open Refine.Helped (Tables Rest upper slice storedBytes Laid Formed part Here)
open Moulin.Proof.Box (Ora)
variable {G : Setup} {V α : Type}
open MeasureTheory
open scoped ENNReal

section
variable {Z Z' β : Type} {W : Z → Type} {W' : Z' → Type} (ν : (z : Z') → PMF (W' z)) (d : (z : Z) → W z)
def half : (c : Z ⊕ Z') → Prog Z' W' (Two W W' c) | .inl z => .ret (d z) | .inr z => .ask z .ret
def bothOf (e : (z : Z') → W' z) : (c : Z ⊕ Z') → Two W W' c | .inl z => d z | .inr z => e z
theorem fixed_keeps (q : Prog (Z ⊕ Z') (Two W W') β) (T) : fixed d (Prod.fst <$> q.serve (keeps ν) T) = lazy ν (q.via (half d)) T := by
  induction q generalizing T with
  | ret a => rfl
  | draw p k ih => exact congrArg p.bind (funext fun b => ih b T)
  | ask c k ih =>
    rcases c with z | z
    · exact ih _ T
    · show fixed d (Prod.fst <$> (keeps ν (.inr z) T).bind fun r => (k r.1).serve (keeps ν) r.2) = lazy ν (.ask z fun v => (k v).via (half d)) T
      rcases h : T z with _ | v
      · simp only [keeps, lazy, h]; exact congrArg (ν z).bind (funext fun v => ih v _)
      · simp only [keeps, lazy, h]; exact ih v T
theorem fixed_half (e : (z : Z') → W' z) (q : Prog (Z ⊕ Z') (Two W W') β) : fixed e (q.via (half d)) = fixed (bothOf d e) q := by
  induction q with
  | ret a => rfl
  | draw p k ih => exact congrArg p.bind (funext ih)
  | ask c k ih => rcases c with z | z <;> exact ih _
theorem avg_true (p : PMF Prop) : avg p (fun b => if b then 1 else 0) = p True := by
  rw [avg, tsum_eq_single True fun b u => by rw [if_neg fun v => u (eq_true v), mul_zero]]; simp
theorem le_aside [∀ z, Countable (W' z)] (q : Prog (Z ⊕ Z') (Two W W') Prop) (c : ℝ≥0∞) (h : ∀ e, c ≤ fixed (bothOf d e) q True) :
    c ≤ fixed d (aside ν q) True := by
  let _ : ∀ z, MeasurableSpace (W' z) := fun _ => ⊤
  have _ : ∀ z, DiscreteMeasurableSpace (W' z) := fun _ => ⟨fun _ => trivial⟩
  rw [aside, fixed_keeps, ← avg_true, lazy_eq_integral]
  refine le_trans (by simp) (lintegral_mono (f := fun _ => c) fun e => ?_)
  rw [avg_true, fixed_half]; exact h _
end

/-- The oracles of the game on bytes, from a drawn table and a spare one. -/
def tab (X : Tables) (e : (x : Point G) → x.Ans) : (z : Octet G) → Octet.Ans G z | .inl z => X.ora z | .inr (.inl f) => X.fn f | .inr (.inr x) => e x
def regroup : Octet G → Refine.Helped.Point ⊕ Point G | .inl z => .inl (.inl z) | .inr (.inl f) => .inl (.inr f) | .inr (.inr x) => .inr x
def ungroup : (z : Octet G) → Two Refine.Helped.Point.Ans Point.Ans (regroup z) → Octet.Ans G z
  | .inl _, v => v | .inr (.inl _), v => v | .inr (.inr _), v => v
theorem countable_point : ∀ x : Point G, Countable x.Ans := fun x => by
  rcases x with _ | ⟨_, z⟩ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _
  · infer_instance
  · cases z <;> infer_instance
  all_goals infer_instance
theorem countable_drawn : ∀ z : Refine.Helped.Point, Countable z.Ans := fun z => by rcases z with z | z <;> cases z <;> infer_instance
theorem fixed_regroup {β : Type} (K : Kem) (r : Rest) (d e) (p : Octets G β) :
    fixed (bothOf d e) (p.via fun z => ungroup z <$> call (R := Two Refine.Helped.Point.Ans Point.Ans) (regroup z)) = fixed (tab (tablesOf K r d) e) p := by
  induction p with
  | ret a => rfl
  | draw u k ih => exact congrArg u.bind (funext ih)
  | ask z k ih => rcases z with z | z | z <;> exact ih _
theorem upper_le (K : Kem) (r : Rest) (p : Octets G Prop) (f : Refine.Helped.Drawn → ℝ≥0∞)
    (h : ∀ d e, f d ≤ fixed (tab (tablesOf K r d) e) p True) : upper f ≤ (Env.random (Octet.law G)).Pr p := by
  have := countable_point (G := G); have := countable_drawn
  have _ : ∀ z : Refine.Helped.Point, DiscreteMeasurableSpace z.Ans := fun _ => ⟨fun _ => trivial⟩
  let q := p.via fun z => ungroup z <$> call (R := Two Refine.Helped.Point.Ans Point.Ans) (regroup z)
  have e₁ : lazy (laws Refine.Helped.Point.dist Point.law) q (fun _ => none) = lazy (Octet.law G) p fun _ => none :=
    Hop.tables.1 _ _ _ _ _ _ _ regroup ungroup p (by rintro (_ | _ | _) (_ | _ | _) u <;> cases u <;> rfl)
      (by rintro (_ | _ | _) <;> exact PMF.map_id _)
  rw [Env.Pr, Common.Ladder.law_random, ← e₁, ← ExpandA.Swap.lazy_aside]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  rw [← avg_true, lazy_eq_integral]
  refine iInf_le_of_le (fun d => avg (fixed d (aside Point.law q)) fun b => if b then 1 else 0)
    (iInf_le_of_le (measurable_fixed _ _) (iInf_le_of_le (fun d => ?_) le_rfl))
  exact (le_aside _ d q _ fun e => (h d e).trans_eq (congrArg (· True) (fixed_regroup K r d e p).symm)).trans_eq (avg_true _).symm
end Refine.MoulinHelpedSealed
