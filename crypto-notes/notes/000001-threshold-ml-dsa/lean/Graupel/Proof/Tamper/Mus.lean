import Graupel.Proof.Tamper.Outer
import Graupel.Proof.Top.OutMu
open Common Common.Hop Graupel.Proof Graupel.Proof.Hops
/-! # Graupel after a tampered key generation: two messages with one μ -/
noncomputable section
namespace Graupel.Tamper.Top
open Classical Finset Function Common Common.Threshold Graupel.Proof.Hops.Tool Graupel.Out.Mu
open Common (Game Gains Sends onSide avg Tab)
open Common.Hop (logger)
open scoped ENNReal
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party) (mo : Moment)
attribute [local irreducible] Short

theorem ideal_on (strict) : ideal F T N C mo strict = Game.on Cell.dist (begun F T N C ora' [])
    (hosted F T N C (host0 F T N C)) (ended F T N (last0 F T N mo strict) false) :=
  (ideal_eq ..).trans (congrArg (fun l => Game.on Cell.dist (begun F T N C ora' []) (hosted F T N C (host0 F T N C))
    (ended F T N l false)) (funext fun _ => funext fun _ => raise_lower _))
theorem ended_split (G : (z : Cell) → z.Ans) (f) (s : Late F T N (Seen E)) (lg : Hop.Seen Cell.Ans)
    (inst : ∀ l, Decidable (¬ Hop.Apart marks l)) : fixed G (ended F T N (last0 F T N mo false) false f s) true ≤
      fixed G (ended F T N (last0 F T N mo true) false f s) true +
      fixed G ((fun r => @decide _ (inst r.2)) <$> (ended F T N (last0 F T N mo false) false f s).serve (logger watch) lg) true := by
  obtain ⟨_ | _ | _, s⟩ := s
  · exact le_self_add
  · exact (ended_lost ..).trans_le zero_le
  have e (b) : ended F T N (last0 F T N mo b) false f (some true, s) = last0 F T N mo b f s.2 := id_map _
  rw [e, e]
  exact last_split F T N mo G f s.2 lg inst
theorem chance_split (A : Adversary F T N) : (ideal F T N C mo false).chance A ≤ (ideal F T N C mo true).chance A +
    Game.chance ((Game.on Cell.dist (begun F T N C ora' []) (hosted F T N C (host0 F T N C))
      (ended F T N (last0 F T N mo false) false)).logged (isOracle F T N) watch fun _ _ l => ¬ Hop.Apart marks l) A := by
  refine le_of_le_of_eq ?_ (congrArg (_ + ·) (logged_chance Cell.dist (begun F T N C ora' []) (hosted F T N C (host0 F T N C))
    (ended F T N (last0 F T N mo false) false) (isOracle F T N) watch (fun _ _ l => ¬ Hop.Apart marks l) A).symm)
  rw [ideal_on, ideal_on, chance_on, chance_on, ← play_logged _ _ _ (isOracle F T N) watch,
    ← play_logged _ _ (ended F T N (last0 F T N mo true) false) (isOracle F T N) watch,
    ← ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩) ?_
  refine (lazy_le Cell.dist _ _ _ 1 0 fun G => ?_).trans_eq (by rw [one_mul, add_zero])
  rw [(fixes _ _ _ _ _ _ _ Cell.dist _ _ _ _).1 G, (fixes _ _ _ _ _ _ _ Cell.dist _ _ _ _).1 G,
    (fixes _ _ _ _ _ _ _ Cell.dist _ _ _ _).1 G, one_mul, add_zero, ← Tool.Hyb.avg_add]
  refine avg_le_avg fun y _ => ?_
  unfold Hop.val
  rw [← Tool.Hyb.avg_add]
  exact avg_le_avg fun r _ => ended_split F T N mo G r.1 r.2.1 r.2.2 fun _ => Classical.propDecidable _
theorem hosted_calls (x) (s : Late F T N (Seen E)) (hx : ¬ isOracle F T N x) :
    Law.Calls watch (hosted F T N C (host0 F T N C) x s) 1792 ∧
      Leaves (fun y => y.2.2.2.1.log.events.length ≤ s.2.2.1.log.events.length + 1) (hosted F T N C (host0 F T N C) x s) := by
  rcases x with x | d <;> simp only [hosted] <;> split_ifs
  · exact ⟨Law.calls_map.2 (host_calls F T N C x s.2.2 hx).1, leaves_bind (host_calls F T N C x s.2.2 hx).2 fun _ h => h⟩
  all_goals exact ⟨calls_pure _, Nat.le_succ _⟩
theorem calls_opening : Law.Calls isHO (opening F T N C) 0 := by
  refine Law.calls_map.2 ?_
  unfold dealer keyGen
  repeat' (first | exact calls_pure _ | exact calls_sample _ | exact calls_call _ le_rfl |
    refine calls_add (n := 0) (m := 0) ?_ fun _ => ?_)
theorem begun_leaves : Leaves (fun y => y.2.2.2.1.log.events.length ≤ 128) (begun F T N C ora' ([] : Seen E)) := by
  unfold begun opening
  rw [Hop.via_map, Text.map_twice]
  refine leaves_map _ fun d => ?_
  simp only [List.length_map, Finset.length_toList]
  exact (Finset.card_le_univ C).trans (by simp)
theorem budget (M : ℕ) : (Game.on Cell.dist (begun F T N C ora' []) (hosted F T N C (host0 F T N C))
    (ended F T N (last0 F T N mo false) false)).Budget (isOracle F T N) (onSide watch)
    (fun s m => 1800 * m + 2 * s.2.2.1.log.events.length + 6) M (2 ^ 14 * (M + 2)) where
  first _ := spends_more (k := 0) (calls_lower (Law.calls_map.2 (calls_ora (calls_opening F T N C))))
    (Text.leaves_via (begun_leaves F T N C) _) (Nat.zero_le _) fun y r h e => by
      have : 2 ^ 14 * (M + 2) = 16384 * M + 32768 := (by ring); omega
  host x s m hx := spends_more (calls_lower (hosted_calls F T N C x s hx).1)
    (Text.leaves_via (hosted_calls F T N C x s hx).2 _) (by omega) fun y r h e => by omega
  last a s m := by
    obtain ⟨_ | b, s⟩ := s
    exacts [trivial, Law.calls_mono (calls_lower (Law.calls_map.2 (calls_last F T N mo false a s.2))) (by dsimp only; omega)]
theorem profile : (Game.on Cell.dist (begun F T N C ora' []) (hosted F T N C (host0 F T N C))
    (ended F T N (last0 F T N mo false) false)).Profile (isOracle F T N) (fun _ => false) (fun _ => 1) := by
  rintro ((z | _ | _ | _) | _) s hx <;> try cases hx
  exact ⟨call (Sum.inr (Sum.inl z)), congrArg lower (if_pos (.inr rfl)), fun _ => weigh_side _ le_rfl⟩
end Graupel.Tamper.Top
namespace Graupel.Tamper
open Common.Threshold Graupel.Proof.Hops.Tool
theorem mus (mo : Moment) : Mus mo := fun _ F T N C A _ _ _ v M gains sends => by
  have own := (tools.owns _ _ _ _ _ _ _ _ _ _ _ A M sends).2.1 _ _ (Top.budget F T N C mo M)
  refine le_trans (Top.chance_split F T N C mo A) (add_le_add le_rfl ?_)
  exact ((((tools.collides _ _ _ _ _ _ Out.Mu.watch A).2 v 1 (2 ^ 14 * (M + 2)) (Top.profile F T N C mo) gains).1
    (Fin 64 → Fin 256) Out.Mu.marks (1 / 2 ^ 512) (by positivity) (Out.Mu.spread F T N mo C)).1 own)
end Graupel.Tamper
