import Graupel.Proof.Strong.Release.Picks
open Common Common.Hop Graupel.Proof Graupel.Proof.Hops
/-! # Graupel: two messages with one μ, for the packed list at a true release -/
noncomputable section
namespace Graupel.Release.Marks.Up
open Classical Finset Function Common Common.Threshold Graupel.Proof.Hops.Tool Graupel.Out Graupel.Out.Mu
open Common (Game Gains Sends onSide)
open Common.Hop (logger)
open Common (avg Tab)
open Graupel.Marked.Up (steps hosting_grows opening_empty)
open scoped ENNReal
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party)

/-- The parts of the game ideal. -/
def first1 : Prog Cell Cell.Ans (Given E × (Out.Conf F T N × Graupel.Seen E) × List Mark) :=
  (fun y => (y.1, (y.2, []), [])) <$> opening F T N C ora'
def host1 (x : Move (scheme F T N)) (s : (Out.Conf F T N × Graupel.Seen E) × List Mark) :
    Prog Cell Cell.Ans (x.Reply × (Out.Conf F T N × Graupel.Seen E) × List Mark) :=
  (fun r => (r.1, r.2, marked F T N s.1.1 (entries F T N s.1.1 x r.1) ++ s.2)) <$> host0 F T N C x s.1
def last1 (strict : Bool) (f : Forgery types) (g : (Out.Conf F T N × Graupel.Seen E) × List Mark) : Prog Cell Cell.Ans Bool :=
  (beyondGoal F T N g.2 f g.1.1).via ora' >>= fun ok => closing F T N strict (decide ok) f g.1
theorem last_split (G : (z : Cell) → z.Ans) (f s) (lg : Hop.Seen Cell.Ans) (inst : ∀ l, Decidable (¬ Hop.Apart Mu.marks l)) :
    fixed G (last1 F T N false f s) true ≤ fixed G (last1 F T N true f s) true +
      fixed G ((fun r => @decide _ (inst r.2)) <$> (last1 F T N false f s).serve (logger watch) lg) true := by
  have proj : (fixed G (((beyondGoal F T N s.2 f s.1.1).via ora').serve (logger watch) lg)).map Prod.fst =
      fixed G ((beyondGoal F T N s.2 f s.1.1).via ora') := by rw [← fixed_map, fst_logger]
  rw [last1, last1, fixed_bind, fixed_bind, ← proj, PMF.bind_map, PMF.bind_map, Text.serve_then, fixed_map, fixed_bind,
    PMF.map_bind, bind_true, bind_true, bind_true, ← Tool.Hyb.avg_add]
  refine avg_le_avg fun r _ => ?_
  simp only [Function.comp_apply, ← fixed_map]
  exact closing_split F T N G _ f s.1 r.2 inst
theorem chance_split (A : Given E → Prog (Move (scheme F T N)) (Moves F T N) (Forgery types)) :
    (ideal F T N C false).chance A ≤ (ideal F T N C true).chance A +
      ((ideal F T N C false).logged Move.isOracle watch fun _ _ l => ¬ Hop.Apart Mu.marks l).chance A := by
  have e (b : Bool) := chance_on Cell.dist (first1 F T N C) (host1 F T N C) (last1 F T N b) A
  have e' := logged_chance Cell.dist (first1 F T N C) (host1 F T N C) (last1 F T N false) Move.isOracle watch
    (fun _ _ l => ¬ Hop.Apart Mu.marks l) A
  refine (e false).trans_le (le_of_le_of_eq ?_ (congrArg₂ (· + ·) (e true) e').symm)
  rw [← play_logged (first1 F T N C) (host1 F T N C) (last1 F T N false)
    Move.isOracle watch, ← play_logged (first1 F T N C) (host1 F T N C) (last1 F T N true) Move.isOracle watch,
    ← ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩) ?_
  refine (lazy_le Cell.dist _ _ _ 1 0 fun G => ?_).trans_eq (by rw [one_mul, add_zero])
  rw [(fixes _ _ _ _ _ _ _ Cell.dist _ _ _ _).1 G, (fixes _ _ _ _ _ _ _ Cell.dist _ _ _ _).1 G,
    (fixes _ _ _ _ _ _ _ Cell.dist _ _ _ _).1 G, one_mul, add_zero, ← Tool.Hyb.avg_add]
  refine avg_le_avg fun y _ => ?_
  unfold Hop.val
  rw [← Tool.Hyb.avg_add]
  exact avg_le_avg fun r _ => last_split F T N G r.1 r.2.1 r.2.2 fun _ => Classical.propDecidable _
theorem calls_last (strict : Bool) (f s) :
    Law.Calls watch (last1 F T N strict f s) (1792 * steps F T N s.1.1.log + 2 * s.1.1.log.events.length + 6) :=
  calls_le (calls_ora (calls_beyond F T N (j := 0) (fun _ _ _ _ => le_rfl) s.2 f s.1.1)) (fun _ => calls_add (calls_mu ..) fun _ =>
    calls_add (m := 0) (calls_mapM ..) fun _ => calls_pure _) (by have := others_length F T N f s.1.1; omega)
theorem budget (M : ℕ) : (ideal F T N C false).Budget Move.isOracle (onSide watch)
    (fun s m => 3600 * m + 1792 * steps F T N s.1.1.log + 2 * s.1.1.log.events.length + 6) M (2 ^ 14 * (M + 2)) where
  first _ := spends_more (k := 0) (P := fun y => steps F T N y.2.1.1.log = 0 ∧ y.2.1.1.log.events.length ≤ 128)
    (calls_lower (Law.calls_map.2 (Law.calls_map.1 (first_calls F T N C))))
    (Text.leaves_via (Text.leaves_then (opening_empty F T N C _) fun _ => id) _) (Nat.zero_le _) fun y r h e => by
      obtain ⟨a, b⟩ := h; omega
  host x s m hx := spends_more (P := fun y => steps F T N y.2.1.1.log ≤ steps F T N s.1.1.log + 1 ∧
      y.2.1.1.log.events.length ≤ s.1.1.log.events.length + 1)
    (calls_lower (Law.calls_map.2 (host_calls F T N C x s.1 (by simpa using hx)).1))
    (Text.leaves_via (Text.leaves_then (hosting_grows F T N _ _ x s.1) fun _ => id) _) (by omega) fun y r h e => by
      obtain ⟨a, b⟩ := h; omega
  last a s m := Law.calls_mono (calls_lower (calls_last F T N false a s)) (by omega)
theorem profile : (ideal F T N C false).Profile Move.isOracle (fun _ => false) (fun _ => 1) := by
  rintro (z | _ | _ | _) s hx <;> try cases hx
  exact ⟨call (Sum.inr (Sum.inl z)), rfl, fun _ => weigh_side _ le_rfl⟩
theorem spread : Spread (ideal F T N C false) watch Mu.marks (1 / 2 ^ 512) := fun z z' y' h h' n =>
  Out.Mu.spread F T N .answered C z z' y' h h' n
end Graupel.Release.Marks.Up
namespace Graupel.Release.Marks
open Common.Threshold Graupel.Proof.Hops.Tool
theorem mus : Mus := fun _ F T N C A _ _ _ v M gains sends => by
  have own : (ideal F T N C false).Own Move.isOracle (onSide Out.Mu.watch) A (2 ^ 14 * (M + 2)) :=
    (tools.owns _ _ _ _ _ _ _ _ (ideal F T N C false) Move.isOracle (onSide Out.Mu.watch) A M sends).2.1
      _ _ (Up.budget F T N C M)
  refine le_trans (Up.chance_split F T N C A) (add_le_add le_rfl ?_)
  exact ((((tools.collides _ _ _ _ (ideal F T N C false) Move.isOracle Out.Mu.watch A).2 v 1 (2 ^ 14 * (M + 2))
      (Up.profile F T N C) gains).1 (Fin 64 → Fin 256) Out.Mu.marks (1 / 2 ^ 512) (by positivity)
      (Up.spread F T N C)).1 own)
end Graupel.Release.Marks
