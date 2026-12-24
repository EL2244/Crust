import Graupel.Proof.OneMore.Plan
import Graupel.Proof.Top.OutMu
open Common Common.Hop Graupel.Proof Graupel.Proof.Hops
/-! # Graupel: two messages with one μ, for the packed list -/
noncomputable section
namespace Graupel.OneMore.Up
open Classical Finset Function Common Common.Threshold Graupel.Proof.Hops.Tool Graupel.Out.Mu
open Common (Game Gains Sends onSide)
open Common.Hop (logger Seen)
open Common (avg Tab)
open scoped ENNReal
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party)
def last0 (strict : Bool) (f : Forgery types) (g : Out.Conf F T N × Graupel.Seen E) : Prog Cell Cell.Ans Bool :=
  closing F T N strict (decide (More F T N g.1.log f)) f g
theorem chance_split (A : Given E → Prog (Move (scheme F T N)) (Moves F T N) (Forgery types)) :
    (ideal F T N C false).chance A ≤ (ideal F T N C true).chance A +
      ((ideal F T N C false).logged Move.isOracle watch fun _ _ l => ¬ Hop.Apart marks l).chance A := by
  have e (b : Bool) := chance_on Cell.dist (first0 F T N C) (host0 F T N C) (last0 F T N b) A
  have e' := logged_chance Cell.dist (first0 F T N C) (host0 F T N C) (last0 F T N false) Move.isOracle watch
    (fun _ _ l => ¬ Hop.Apart marks l) A
  refine (e false).trans_le (le_of_le_of_eq ?_ (congrArg₂ (· + ·) (e true) e').symm)
  rw [← play_logged (first0 F T N C) (host0 F T N C) (last0 F T N false)
    Move.isOracle watch, ← play_logged (first0 F T N C) (host0 F T N C) (last0 F T N true) Move.isOracle watch,
    ← ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩) ?_
  refine (lazy_le Cell.dist _ _ _ 1 0 fun G => ?_).trans_eq (by rw [one_mul, add_zero])
  rw [(fixes _ _ _ _ _ _ _ Cell.dist _ _ _ _).1 G, (fixes _ _ _ _ _ _ _ Cell.dist _ _ _ _).1 G,
    (fixes _ _ _ _ _ _ _ Cell.dist _ _ _ _).1 G, one_mul, add_zero, ← Tool.Hyb.avg_add]
  refine avg_le_avg fun y _ => ?_
  unfold Hop.val
  rw [← Tool.Hyb.avg_add]
  exact avg_le_avg fun r _ => closing_split F T N G _ r.1 r.2.1 r.2.2 fun _ => Classical.propDecidable _
theorem calls_last (strict : Bool) (f : Forgery types) (s : Out.Conf F T N × Graupel.Seen E) :
    Law.Calls watch (last0 F T N strict f s) (2 * s.1.log.events.length + 6) :=
  calls_le (calls_mu ..) (fun _ => calls_add (m := 0) (calls_mapM ..) fun _ => calls_pure _)
    (by have := others_length F T N f s.1; omega)
theorem budget (M : ℕ) : (ideal F T N C false).Budget Move.isOracle (onSide watch)
    (fun s m => 1800 * m + 2 * s.1.log.events.length + 6) M (2 ^ 14 * (M + 2)) where
  first _ := spends_more (k := 0) (calls_lower (first_calls F T N C)) (Text.leaves_via (first_leaves F T N C) _)
    (Nat.zero_le _) fun y r h e => by have : 2 ^ 14 * (M + 2) = 16384 * M + 32768 := (by ring); omega
  host x s m hx := spends_more (calls_lower (host_calls F T N C x s (by simpa using hx)).1)
    (Text.leaves_via (host_calls F T N C x s (by simpa using hx)).2 _) (by omega) fun y r h e => by omega
  last a s m := Law.calls_mono (calls_lower (calls_last F T N false a s)) (by omega)
theorem profile : (ideal F T N C false).Profile Move.isOracle (fun _ => false) (fun _ => 1) := by
  rintro (z | _ | _ | _) s hx <;> try cases hx
  exact ⟨call (Sum.inr (Sum.inl z)), rfl, fun _ => weigh_side _ le_rfl⟩
theorem spread : Spread (ideal F T N C false) watch marks (1 / 2 ^ 512) := fun z z' y' h _ _ => by
  rcases z with ((y | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _) <;> try cases h
  have law : (unif Out).map head = unif (Fin 64 → Fin 256) :=
    (Text.map_first' (n := 64) (by decide)).trans Text.unif_pi.symm
  show (unif Out).toOuterMeasure (head ⁻¹' {marks z' y'}) ≤ _
  rw [← PMF.toOuterMeasure_map_apply, law, PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFintype_apply, one_div,
    ENNReal.ofReal_inv_of_pos (pow_pos two_pos _), ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  rw [show ((256 : ℕ) : ℝ≥0∞) = 2 ^ 8 by norm_num, ← pow_mul]
end Graupel.OneMore.Up
namespace Graupel.OneMore
open Common.Threshold Graupel.Proof.Hops.Tool
theorem mus : Mus := fun _ F T N C A _ _ _ v M gains sends => by
  have own : (ideal F T N C false).Own Move.isOracle (onSide Out.Mu.watch) A (2 ^ 14 * (M + 2)) :=
    (tools.owns _ _ _ _ _ _ _ _ (ideal F T N C false) Move.isOracle (onSide Out.Mu.watch) A M sends).2.1
      _ _ (Up.budget F T N C M)
  refine le_trans (Up.chance_split F T N C A) (add_le_add le_rfl ?_)
  exact ((((tools.collides _ _ _ _ (ideal F T N C false) Move.isOracle Out.Mu.watch A).2 v 1 (2 ^ 14 * (M + 2))
      (Up.profile F T N C) gains).1 (Fin 64 → Fin 256) Out.Mu.marks (1 / 2 ^ 512) (by positivity)
      (Up.spread F T N C)).1 own)
end Graupel.OneMore
