import Graupel.Turns.Whole.Proof.OutMu
import Graupel.Turns.Whole.Proof.Pass.Plan
/-! # Graupel with tokens: two messages with one μ, for the count at a pass -/
open Common Common.Hop Graupel.Proof Graupel.Proof.Hops
noncomputable section
namespace Graupel.Turns.Whole.Pass.Twice
open Classical Finset Function Common Common.Threshold Graupel.Proof.Hops.Tool Graupel.Turns.Whole.Mu
open Graupel.Out.Mu (play_logged logged_chance spends_more)
open scoped ENNReal
variable {E : Evaluator} (F : Primitives E) (Z : Sizes) (C : Finset Party)

/-- The parts of the game ideal. -/
def first1 : Prog Cell Cell.Ans (Given E × (Conf F Z × Whole.Seen E) × List Entry) :=
  (fun y => (y.1, (y.2, []), [])) <$> opening F Z C fun z => cell (.inl z)
def host1 (x : Move (scheme F Z)) (s : (Conf F Z × Whole.Seen E) × List Entry) :
    Prog Cell Cell.Ans (x.Reply × (Conf F Z × Whole.Seen E) × List Entry) :=
  (fun r => (r.1, r.2, entries F Z s.1.1 x r.1 ++ s.2)) <$> host0 F Z C x s.1
def last1 (strict : Bool) (f : Forgery types) (g : (Conf F Z × Whole.Seen E) × List Entry) : Prog Cell Cell.Ans Bool :=
  last0 F Z (clean F Z g.2) strict f g.1
def parts1 (b : Bool) : Game (Given E) (Moves F Z) (Forgery types) := .on Cell.dist (first1 F Z C) (host1 F Z C) (last1 F Z b)
theorem ideal_eq (b : Bool) : ideal F Z C b = parts1 F Z C b := by
  unfold ideal parts1 first1 host1 host0 listed last1 last0 verdict closing others mu cell
  rfl
theorem split1 (G : (z : Cell) → z.Ans) (f s) (lg : Hop.Seen Cell.Ans) (inst : ∀ l, Decidable (¬ Hop.Apart marks l)) :
    fixed G (last1 F Z false f s) true ≤ fixed G (last1 F Z true f s) true +
      fixed G ((fun r => @decide _ (inst r.2)) <$> (last1 F Z false f s).serve (logger watch) lg) true := by
  unfold last1
  exact last_split F Z (clean F Z s.2) G f s.1 lg inst
theorem chance_split (A : Given E → Prog (Move (scheme F Z)) (Moves F Z) (Forgery types)) :
    (parts1 F Z C false).chance A ≤ (parts1 F Z C true).chance A +
      ((parts1 F Z C false).logged Move.isOracle watch fun _ _ l => ¬ Hop.Apart marks l).chance A := by
  have e (b : Bool) := chance_on Cell.dist (first1 F Z C) (host1 F Z C) (last1 F Z b) A
  have e' := logged_chance Cell.dist (first1 F Z C) (host1 F Z C) (last1 F Z false) Move.isOracle watch
    (fun _ _ l => ¬ Hop.Apart marks l) A
  refine (e false).trans_le (le_of_le_of_eq ?_ (congrArg₂ (· + ·) (e true) e').symm)
  rw [← play_logged (first1 F Z C) (host1 F Z C) (last1 F Z false) Move.isOracle watch,
    ← play_logged (first1 F Z C) (host1 F Z C) (last1 F Z true) Move.isOracle watch,
    ← ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩) ?_
  refine (lazy_le Cell.dist _ _ _ 1 0 fun G => ?_).trans_eq (by rw [one_mul, add_zero])
  rw [(fixes _ _ _ _ _ _ _ Cell.dist _ _ _ _).1 G, (fixes _ _ _ _ _ _ _ Cell.dist _ _ _ _).1 G,
    (fixes _ _ _ _ _ _ _ Cell.dist _ _ _ _).1 G, one_mul, add_zero, ← Tool.Hyb.avg_add]
  refine avg_le_avg fun y _ => ?_
  unfold Hop.val
  rw [← Tool.Hyb.avg_add]
  exact avg_le_avg fun r _ => split1 F Z G r.1 r.2.1 r.2.2 fun _ => Classical.propDecidable _
/-- The goal clean makes at most 4 calls of the hash, and 2 for each event of the log. -/
theorem brief (l : List Entry) : Brief F Z (clean F Z l) := fun f g => by
  rw [clean, seq_eq_bind_map]
  exact calls_add (Law.calls_map.2 (calls_forged ..)) fun _ => Law.calls_map.2 (calls_barred ..)
theorem budget (M : ℕ) : (parts1 F Z C false).Budget Move.isOracle (onSide watch)
    (fun s m => 1800 * m + 4 * s.1.1.log.events.length + 6) M (2 ^ 14 * (M + 2)) where
  first _ := spends_more (k := 0) (P := fun y => y.2.1.1.log.events.length ≤ 128)
    (calls_lower (Law.calls_map.2 (Law.calls_map.1 (first_calls F Z C))))
    (Text.leaves_via (Text.leaves_then (P := fun y => y.2.log.events.length ≤ 128) (leaves_map _ fun _ => by
      simp only [List.length_map, Finset.length_toList]; exact (card_le_univ C).trans (by simp)) fun _ => id) _)
    (Nat.zero_le _) fun y r h e => by have : 2 ^ 14 * (M + 2) = 16384 * M + 32768 := (by ring); omega
  host x s m hx := have u := host_calls F Z C x s.1 (by simpa using hx)
    spends_more (P := fun y => y.2.1.1.log.events.length ≤ s.1.1.log.events.length + 1) (calls_lower (Law.calls_map.2 u.1))
      (Text.leaves_via (Text.leaves_then u.2 fun _ => id) _) (by omega) fun y r h e => by omega
  last a s m := Law.calls_mono (calls_lower (calls_last F Z _ (brief F Z s.2) false a s.1)) (by omega)
theorem profile : (parts1 F Z C false).Profile Move.isOracle (fun _ => false) (fun _ => 1) := by
  rintro (z | _ | _ | _) s hx <;> try cases hx
  exact ⟨call (Sum.inr (Sum.inl z)), rfl, fun _ => weigh_side _ le_rfl⟩
end Graupel.Turns.Whole.Pass.Twice
namespace Graupel.Turns.Whole.Pass
open Common.Threshold Graupel.Proof.Hops.Tool
theorem mus_holds : Mus := fun _ F Z C A _ _ v M gains sends => by
  have own : (Twice.parts1 F Z C false).Own Move.isOracle (onSide Mu.watch) A (2 ^ 14 * (M + 2)) :=
    (tools.owns _ _ _ _ _ _ _ _ (Twice.parts1 F Z C false) Move.isOracle (onSide Mu.watch) A M sends).2.1 _ _ (Twice.budget F Z C M)
  rw [Twice.ideal_eq, Twice.ideal_eq]
  refine le_trans (Twice.chance_split F Z C A) (add_le_add le_rfl ?_)
  exact ((((tools.collides _ _ _ _ (Twice.parts1 F Z C false) Move.isOracle Mu.watch A).2 v 1 (2 ^ 14 * (M + 2))
      (Twice.profile F Z C) gains).1 (Fin 64 → Fin 256) Mu.marks (1 / 2 ^ 512) (by positivity)
      fun z z' y' h h' n => Mu.spread F Z C (barred F Z) z z' y' h h' n).1 own)
end Graupel.Turns.Whole.Pass
