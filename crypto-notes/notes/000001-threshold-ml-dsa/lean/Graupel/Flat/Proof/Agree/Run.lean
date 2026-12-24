import Graupel.Flat.Proof.Agree.Ends
/-! # Flat Graupel, from pads to sums: a whole run -/
noncomputable section
namespace Graupel.Flat.Agree.Ground
open Classical Finset Function Common Common.Hop
open Graupel.Proof Graupel.Proof.Games Graupel.Proof.Hops.Tool
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_map val_sample val_pure)
open Graupel.Proof.Sign (Yields)
open Graupel.Proof.Up (val_call avg_under host_on law_side yields_side val_route val_yields)
open scoped ENNReal
open Graupel.Proof.Up (val_lost compare' fix_comp)
variable {E : Evaluator}

theorem run_le (G : Ground E) (step : ∀ w x, G.Inv w → G.Allows w x → G.Sim w x ∧ G.Kept w x)
    (p : Prog (Op E) Op.Reply Signer.Output) : ∀ w, G.Inv w → Follows G.F G.T G.N G.C G.top G.table p w.log →
      Hop.val G.HL (leftBox G.F G.T G.C G.g).fin p (G.left w) ≤ Hop.val G.HR (rightBox G.F G.T G.C G.g).fin p (G.right w) := by
  induction p with
  | ret a => exact fun w z _ => (val_ret ..).trans_le ((G.fin_le z.boxed a).trans_eq (val_ret G.HR ..).symm)
  | draw q k ih => exact fun w z u => (val_draw ..).trans_le ((avg_le_avg fun b _ => ih b w z (u b)).trans_eq (val_draw ..).symm)
  | ask x k ih =>
    intro w z u
    obtain ⟨s, -, kept⟩ := step w x z u.1
    refine (val_ask ..).trans_le (le_of_le_of_eq (s _ _ fun r w' e => ?_) (val_ask ..).symm)
    by_cases a : G.Alive w'
    · exact ih r w' (kept r w' e a) (e.exact.2 ▸ u.2 r e.exact.1)
    · refine (val_lost G.Dead G.stay G.lost _ _ ?_).trans_le zero_le
      by_contra n
      exact a ⟨not_not.1 fun c => n (.inl c), fun c => n (.inr c)⟩
theorem cells_countable : ∀ z : Cells, Countable z.Ans := by
  rintro (⟨_, ⟨_, _, m, _⟩ | ⟨_, _, _ | _, _⟩⟩ | ((((_ | _) | _) | (_ | _ | _)) | (_ | _ | _ | _ | _)) | (_ | _))
  all_goals infer_instance
variable (F : Primitives E) (T : ℕ) (C : Finset Party)
def leftPart : Up.Part ((middle F T C).comp (Up.Pad.ideal (pads C)))
    (laws (fun c : PrfCall => c.2.dist) (laws Top.dist (Commit.Own.dist seals))) :=
  ⟨Sum.elim id Empty.elim, fun | .inl _ => id | .inr e => e.elim, by
    rintro (a | a) (b | b) h; exacts [congrArg _ h, b.elim, a.elim, a.elim], fun | .inl _ => PMF.map_id _ | .inr e => e.elim⟩
def rightPart : Up.Part ((toSums F C).comp ((holders F T C).comp (once (V := PrfCall.Ans) (fun c => c.2.dist) false)))
    (laws (fun c : PrfCall => c.2.dist) (laws Top.dist (Commit.Own.dist seals))) :=
  ⟨Sum.elim (.inr ∘ .inr) (Sum.elim (.inr ∘ .inl) .inl), fun | .inl _ => id | .inr (.inl _) => id | .inr (.inr _) => id, by
    rintro (a | a | a) (b | b | b) h <;> cases h <;> rfl,
    fun | .inl _ => PMF.map_id _ | .inr (.inl _) => PMF.map_id _ | .inr (.inr _) => PMF.map_id _⟩
theorem agrees_with (start : ∀ E (G : Ground E), G.Inv Ground.start)
    (step : ∀ E (G : Ground E) w x, G.Inv w → G.Allows w x → G.Sim w x ∧ G.Kept w x) : Agrees := fun E F T N C B _ obeys => by
  have := cells_countable
  rw [← chance_comp, ← chance_comp, ← chance_comp]
  refine compare' (leftPart F T C) (rightPart F T C) B B fun g => ?_
  have none {W : Empty → Type} (f : (e : Empty) → W e) : f = fun e => e.elim := funext fun e => e.elim
  have key : (leftBox F T C g).worth B ≤ (rightBox F T C g).worth B := by
    by_cases h : Nonempty Dealt
    · let G : Ground E := ⟨F, T, N, C, g, h.some⟩
      refine (G.left_first _).trans_le (le_of_le_of_eq ?_ (G.right_first _).symm)
      exact avg_le_avg fun d _ => run_le { G with d := d } (step E _) _ _ (start E _) (obeys _ (d.table, d.z))
    · obtain ⟨y, -⟩ := (leftBox F T C g).first.support_nonempty
      exact (h ⟨y.2.1.1⟩).elim
  convert key using 2
  · exact (fix_comp ..).trans (congrArg (Up.Fix.under · _ _) (congrArg _ (none _)))
  · exact (fix_comp ..).trans (congrArg (Up.Fix.under · _ _) (fix_comp ..))
end Graupel.Flat.Agree.Ground
