import Graupel.Proof.IdealKeygen.Opened.Outer
import Graupel.Proof.Tamper.Mus
open Common Common.Hop Graupel.Proof Graupel.Proof.Hops
/-! # Graupel after the ideal key generation, first online round: two messages with one μ -/
noncomputable section
namespace Graupel.IdealKeygen.Opened.Top
open Classical Finset Function Common Common.Threshold Graupel.Proof.Hops.Tool Graupel.Out.Mu
open Common (Game Gains Sends onSide avg Tab)
open Common.Hop (logger)
open Graupel.Tamper.Top (Late ended ended_split hosted_calls begun_leaves)
open Graupel.IdealKeygen.Top (choosing)
open scoped ENNReal
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party)

abbrev parts (strict : Bool) := Game.on Cell.dist (shown F T N C ora' []) (picked F T N C (host0 F T N C))
  fun a s => ended F T N (last0 F T N .opened strict) false a s.2
theorem ideal_on (strict) : ideal F T N C strict = parts F T N C strict :=
  (ideal_eq ..).trans (congrArg (fun l => Game.on Cell.dist (shown F T N C ora' []) (picked F T N C (host0 F T N C))
    fun a s => ended F T N l false a s.2) (funext fun _ => funext fun _ => raise_lower _))
theorem chance_split (A : Adversary F T N) : (ideal F T N C false).chance A ≤ (ideal F T N C true).chance A +
    Game.chance ((parts F T N C false).logged (isOracle F T N) watch fun _ _ l => ¬ Hop.Apart marks l) A := by
  refine le_of_le_of_eq ?_ (congrArg (_ + ·) (logged_chance Cell.dist (shown F T N C ora' []) (picked F T N C (host0 F T N C))
    (fun a s => ended F T N (last0 F T N .opened false) false a s.2) (isOracle F T N) watch (fun _ _ l => ¬ Hop.Apart marks l) A).symm)
  rw [ideal_on, ideal_on, chance_on, chance_on, ← play_logged _ _ _ (isOracle F T N) watch,
    ← play_logged _ _ (fun a (s : Option Unit × Late F T N (Seen E)) => ended F T N (last0 F T N .opened true) false a s.2)
      (isOracle F T N) watch, ← ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩) ?_
  refine (lazy_le Cell.dist _ _ _ 1 0 fun G => ?_).trans_eq (by rw [one_mul, add_zero])
  rw [(fixes _ _ _ _ _ _ _ Cell.dist _ _ _ _).1 G, (fixes _ _ _ _ _ _ _ Cell.dist _ _ _ _).1 G,
    (fixes _ _ _ _ _ _ _ Cell.dist _ _ _ _).1 G, one_mul, add_zero, ← Tool.Hyb.avg_add]
  refine avg_le_avg fun y _ => ?_
  unfold Hop.val
  rw [← Tool.Hyb.avg_add]
  exact avg_le_avg fun r _ => ended_split F T N .opened G r.1 r.2.1.2 r.2.2 fun _ => Classical.propDecidable _
theorem picked_calls (x) (s : Option Unit × Late F T N (Seen E)) (hx : ¬ isOracle F T N x) :
    Law.Calls watch (picked F T N C (host0 F T N C) x s) 1792 ∧
      Leaves (fun y => y.2.2.2.2.1.log.events.length ≤ s.2.2.2.1.log.events.length + 1) (picked F T N C (host0 F T N C) x s) := by
  rcases x with x | c
  · simp only [choosing]; split_ifs
    · exact ⟨Law.calls_map.2 (hosted_calls F T N C x s.2 hx).1, leaves_bind (hosted_calls F T N C x s.2 hx).2 fun _ h => h⟩
    · exact ⟨calls_pure _, Nat.le_succ _⟩
  · obtain ⟨_ | _, s⟩ := s
    exacts [⟨calls_pure _, Nat.le_succ _⟩, ⟨fun _ _ => trivial, fun _ => Nat.le_succ _⟩]
theorem budget (M : ℕ) : (parts F T N C false).Budget (isOracle F T N) (onSide watch)
    (fun s m => 1800 * m + 2 * s.2.2.2.1.log.events.length + 6) M (2 ^ 14 * (M + 2)) where
  first _ := spends_more (k := 0) (P := fun y => y.2.2.2.2.1.log.events.length ≤ 128)
    (calls_lower (Law.calls_map.2 (Law.calls_map.2 (calls_ora (Tamper.Top.calls_opening F T N C)))))
    (Text.leaves_via (Text.leaves_then (begun_leaves F T N C) fun _ => id) _) (Nat.zero_le _) fun y r h e => by
      have : 2 ^ 14 * (M + 2) = 16384 * M + 32768 := (by ring); omega
  host x s m hx := spends_more (calls_lower (picked_calls F T N C x s hx).1)
    (Text.leaves_via (picked_calls F T N C x s hx).2 _) (by omega) fun y r h e => by omega
  last a s m := (Tamper.Top.budget F T N C .opened M).last a s.2 m
theorem profile : (parts F T N C false).Profile (isOracle F T N) (fun _ => false) (fun _ => 1) := by
  rintro (((z | _ | _ | _) | _) | _) s hx <;> try cases hx
  exact ⟨call (Sum.inr (Sum.inl z)), congrArg lower ((if_pos (.inr rfl)).trans (congrArg _ (if_pos (.inr rfl)))),
    fun _ => weigh_side _ le_rfl⟩
theorem spread : Spread (parts F T N C false) watch marks (1 / 2 ^ 512) := fun (z z' : Cell) (y' : z'.Ans) h h' (n : z ≠ z') =>
  have a : (Cell.dist z).toOuterMeasure {y | marks z y = marks z' y'} ≤ .ofReal (1 / 2 ^ 512) :=
    Out.Mu.spread F T N .opened C z z' y' h h' n
  a
end Graupel.IdealKeygen.Opened.Top
namespace Graupel.IdealKeygen.Opened
open Common.Threshold Graupel.Proof.Hops.Tool
theorem mus {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party) (A : Adversary F T N) (v : Gains) (M : ℕ)
    (gains : v.Bounds (isOracle F T N) A) (sends : Sends (isOracle F T N) A M) :
    (ideal F T N C false).chance A ≤ (ideal F T N C true).chance A + v.collide 1 (2 ^ 14 * (M + 2)) (1 / 2 ^ 512) := by
  have own := (tools.owns _ _ _ _ _ _ _ _ (Top.parts F T N C false) (isOracle F T N) _ A M sends).2.1 _ _ (Top.budget F T N C M)
  refine le_trans (Top.chance_split F T N C A) (add_le_add le_rfl ?_)
  exact ((((tools.collides _ _ _ _ (Top.parts F T N C false) (isOracle F T N) Out.Mu.watch A).2 v 1 (2 ^ 14 * (M + 2)) (Top.profile F T N C) gains).1
    (Fin 64 → Fin 256) Out.Mu.marks (1 / 2 ^ 512) (by positivity) (Top.spread F T N C)).1 own)
end Graupel.IdealKeygen.Opened
