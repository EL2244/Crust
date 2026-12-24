import Graupel.Proof.Release.Outer
import Graupel.Turns.Crew.Proof.Keyed
/-! # At a true release, Graupel's game with the keys of the PRF's game gives no more than the real game -/
noncomputable section
namespace Graupel.Release.Up
open Classical Function Common Common.Threshold Common.Hop Graupel.Out Graupel.Proof.Hops.Tool
open Graupel.Proof.Text (map_then then_map then_assoc lazy_of_fixed fixed_sample)
open scoped ENNReal
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party)

theorem le_forge (A : Adversary F T N) :
    (lazy Oracle.dist (real F T N C A) (fun _ => none) true).toReal ≤ forge F T N C A := by
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  rw [law_random]
  have one (p : PMF Prop) : p.map (fun b => decide b) true ≤ p True :=
    ((PMF.map_apply ..).trans ((tsum_eq_single True fun b ne =>
      if_neg fun e => ne (eq_true (of_decide_eq_true e.symm))).trans (if_pos (by simp)))).le
  refine le_trans ?_ (one _)
  rw [← lazy_map]
  have e : (fun b => decide b) <$> (Release.play F T N C A >>= fun r => goal F T N r.2.2 r.1 r.2.1) =
      Hop.play ((fun y => (y.1, y.2, [])) <$> opening F T N C call) (answer F T N)
        (fun f s => judge F T N call f ((s.1, ()), s.2)) A := by
    simp only [Release.play, Hop.play, opening, judge, scheme, via_self, then_map, map_then, then_assoc]
  rw [e, real]
  erw [← play_kept F T N C call (direct F) () (judge F T N call)]
  refine lazy_of_fixed _ fun g => play_le g (fun t s => t = ((s.1, ()), s.2)) (fun G G' le => ?_) (fun x t s G G' e le => ?_)
    (fun a t s e => ?_) A
  · exact ((congrArg (avg · G) (fixed_map ..)).trans (Hop.avg_map ..)).trans_le (le_of_le_of_eq (by exact avg_le_avg fun y _ => le _ _ _ rfl)
      ((congrArg (avg · G') (fixed_map ..)).trans (Hop.avg_map ..)).symm)
  · cases e
    rw [keeping, answer, fixed_map, fixed_map, answer_eq, Hop.avg_map, Hop.avg_map, Hop.avg_map]
    exact avg_le_avg fun y _ => le _ _ _ rfl
  · cases e; rfl
theorem alike_back (K : Party × Party → Key) (g) (x : Move (scheme F T N)) (t s) (G G' : _ → ℝ≥0∞) (h : Alike F T N C K s t)
    (le : ∀ r t' s', Alike F T N C K s' t' → G (r, t') ≤ G' (r, s')) : avg (fixed g (keeping F T N call (fun p x (u : Unit) =>
        (·, u) <$> route F C call (fun c => pure (F.prf (K c.1) c.2)) p x) x t)) G ≤
      avg (fixed g (keeping F T N call (direct F) x s)) G' := by
  rw [keeping, keeping, fixed_map, fixed_map, Hop.avg_map, Hop.avg_map]
  refine (avg_le_avg fun y m => (if_pos fun j b => (leaves_fixed g (hosting_keeps F T N _ _ x t.1.1 t.1.2) y m j).2
    (h.1.1 ▸ h.1.2.1 j b)).ge).trans ((Turns.Crew.keyed_back F T N C K g x t.1 s.1
      (fun y => if ∀ j ∈ C, y.2.1.state j = t.1.1.state j then _ else 0)
      (fun y => if ∀ j ∈ C, y.2.1.state j = s.1.1.state j then _ else ⊤) h.1 fun r t' s' k => ?_).trans (avg_le_avg fun y m =>
        (if_pos fun j b => (leaves_fixed g (hosting_keeps F T N _ _ x s.1.1 s.1.2) y m j).2 (h.1.2.1 j b)).le))
  dsimp only
  split_ifs with a b
  exacts [le _ _ _ ⟨k, fun j m => (b j m).trans ((h.2.1 j m).trans (a j m).symm), by rw [h.entries, h.2.2]⟩,
    le_top, zero_le, zero_le]
theorem keyed_le (A : Adversary F T N) : (prf F true).chance (fun _ => (toPrf F T N C).run A ()) ≤ forge F T N C A := by
  refine le_trans ?_ (le_forge F T N C A)
  rw [prf_true, toPrf_run]
  simp only [fixed_side, routed_via, via_call, settle]
  have e {β : Type} (q : PMF β) (f : β → Prog Oracle Oracle.Ans Bool) : avg q (fun b => lazy Oracle.dist (f b) (fun _ => none) true) =
      lazy Oracle.dist (sample q >>= f) (fun _ => none) true := (bind_true ..).symm
  rw [e]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (lazy_of_fixed _ fun g => ?_)
  obtain ⟨X, pre, table, own, id, deal⟩ := deal_eq F T N
  simp only [real, routed, kept, opening, deal, via_self, map_then, then_assoc, fixed_bind, fixed_sample, bind_true]
  refine le_of_eq_of_le (Hyb.avg_comm _ _ _) (avg_le_avg fun x _ => ?_)
  refine le_of_le_of_eq ?_ (avg_mix (fun c : Party × Party => c.1 ∈ C ∨ c.2 ∈ C) _)
  refine avg_le_avg fun K _ => avg_le_avg fun K₀ _ => ?_
  have pair (i j : Party) : min i j ∈ C ∨ max i j ∈ C ↔ i ∈ C ∨ j ∈ C := by
    rcases le_total i j with h | h <;> simp [h, or_comm]
  rw [avg_serve, avg_serve]
  have key {p p'} (e : p = p') (s t) (h : Alike F T N C K s t) := (val_le_rel (fun t s => Alike F T N C K s t)
    (fun a t s h => (congrArg (fixed g · true) (show judge F T N call a s = judge F T N call a t by
      simp only [judge, goal, Model.forged, h.1.1, h.2.2])).ge) (alike_back F T N C K g) p t s h).trans_eq
    (congrArg (val _ _ · s) e)
  refine key (congrArg (fun f => A (table x, f)) (funext fun i => ?_)) _ _
    ⟨⟨rfl, fun i h => List.mem_map.2 ⟨i, Finset.mem_toList.2 h, rfl⟩, fun i h => ⟨_, _, _, _, rfl, rfl, fun y => ?_⟩⟩,
      fun i h => ?_, rfl⟩
  · by_cases h : i ∈ C
    · simp only [pair, h, true_or, if_true]; rfl
    · simp only [h, if_false]; rfl
  · rcases y with _ | _ | ⟨j, y⟩ <;> try rfl
    simp only [primitives, route, keyed, pair, id, h, false_or]
    split_ifs <;> rfl
  · simp only [pair, h, true_or, if_true]; rfl
end Graupel.Release.Up
