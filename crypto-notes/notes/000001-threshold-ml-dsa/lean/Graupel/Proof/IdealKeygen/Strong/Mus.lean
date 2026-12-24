import Graupel.Proof.IdealKeygen.Mus
import Graupel.Proof.IdealKeygen.Strong.Outer
open Common Common.Hop Graupel.Proof Graupel.Proof.Hops
/-! # Graupel after the ideal key generation: two messages with one μ, for the packed list -/
noncomputable section
namespace Graupel.IdealKeygen.Strong.Top
open Classical Finset Function Common Common.Threshold Graupel.Proof.Hops.Tool Graupel.Out.Mu
open Common (Game Gains Sends onSide avg Tab)
open Common.Hop (logger)
open Graupel.Tamper.Release.Top (Noted hosted ended begun ended_lost)
open Graupel.Tamper.Strong.Top (last1)
open Graupel.IdealKeygen.Top (choosing picked picked_calls)
open Graupel.Marked.Up (steps hosting_grows)
open scoped ENNReal
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party)

abbrev parts (strict : Bool) := Game.on Cell.dist (IdealKeygen.Top.shown F T N C ora' []) (picked F T N C (host0 F T N C))
  fun a s => ended F T N (last1 F T N strict) false a s.2
theorem ideal_on (strict) : ideal F T N C strict = parts F T N C strict := ideal_eq ..
theorem ended_split (G : (z : Cell) → z.Ans) (f) (s : Noted F T N (Seen E)) (lg : Hop.Seen Cell.Ans)
    (inst : ∀ l, Decidable (¬ Hop.Apart Out.Mu.marks l)) : fixed G (ended F T N (last1 F T N false) false f s) true ≤
      fixed G (ended F T N (last1 F T N true) false f s) true +
      fixed G ((fun r => @decide _ (inst r.2)) <$> (ended F T N (last1 F T N false) false f s).serve (logger watch) lg) true := by
  obtain ⟨_ | _ | _, s⟩ := s
  · exact le_self_add
  · exact (ended_lost ..).trans_le zero_le
  have e (b) : ended F T N (last1 F T N b) false f (some true, s) = last1 F T N b f (s.1.2, s.2) := id_map _
  rw [e, e]
  exact Graupel.Release.Marks.Up.last_split F T N G f (s.1.2, Tamper.Strong.blank s.2) lg inst
theorem chance_split (A : Adversary F T N) : (ideal F T N C false).chance A ≤ (ideal F T N C true).chance A +
    Game.chance ((parts F T N C false).logged (isOracle F T N) watch fun _ _ l => ¬ Hop.Apart Out.Mu.marks l) A := by
  refine le_of_le_of_eq ?_ (congrArg (_ + ·) (logged_chance Cell.dist (IdealKeygen.Top.shown F T N C ora' [])
    (picked F T N C (host0 F T N C)) (fun a s => ended F T N (last1 F T N false) false a s.2) (isOracle F T N) watch
    (fun _ _ l => ¬ Hop.Apart Out.Mu.marks l) A).symm)
  rw [ideal_on, ideal_on, chance_on, chance_on, ← play_logged _ _ _ (isOracle F T N) watch,
    ← play_logged _ _ (fun a (s : Option Unit × Noted F T N (Seen E)) => ended F T N (last1 F T N true) false a s.2) (isOracle F T N) watch,
    ← ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩) ?_
  refine (lazy_le Cell.dist _ _ _ 1 0 fun G => ?_).trans_eq (by rw [one_mul, add_zero])
  rw [(fixes _ _ _ _ _ _ _ Cell.dist _ _ _ _).1 G, (fixes _ _ _ _ _ _ _ Cell.dist _ _ _ _).1 G,
    (fixes _ _ _ _ _ _ _ Cell.dist _ _ _ _).1 G, one_mul, add_zero, ← Tool.Hyb.avg_add]
  refine avg_le_avg fun y _ => ?_
  unfold Hop.val
  rw [← Tool.Hyb.avg_add]
  exact avg_le_avg fun r _ => ended_split F T N G r.1 r.2.1.2 r.2.2 fun _ => Classical.propDecidable _
section
variable {Z σ : Type} {V : Z → Type} (ora : (z : Oracle) → Prog Z V z.Ans)
/-- The log of the first state holds no step. -/
theorem begun_empty (u : σ) : Leaves (fun y => steps F T N y.2.2.1.2.1.log = 0 ∧ y.2.2.1.2.1.log.events.length ≤ 128)
    (begun F T N C ora u) := by
  unfold begun Tamper.opening
  rw [Hop.via_map, Text.map_twice]
  refine leaves_map _ fun d => ⟨List.countP_eq_zero.2 fun e m => ?_, ?_⟩
  · obtain ⟨_, -, rfl⟩ := List.mem_map.1 m; exact Bool.false_ne_true
  · simp only [List.length_map, Finset.length_toList]
    exact (Finset.card_le_univ C).trans (by simp)
/-- Each call adds at most one event to the log. -/
theorem picked_grows (ans : Secrets → (x : Graupel.Call E) → σ → Prog Z V (x.Ans × σ)) (x) (s : Option Unit × Noted F T N σ) :
    Leaves (fun y => steps F T N y.2.2.2.1.2.1.log ≤ steps F T N s.2.2.1.2.1.log + 1 ∧
      y.2.2.2.1.2.1.log.events.length ≤ s.2.2.1.2.1.log.events.length + 1) (picked F T N C (Graupel.hosting F T N ora ans) x s) := by
  rcases x with (x | d) | c
  · simp only [choosing, hosted]; split_ifs
    · exact Text.leaves_then (Text.leaves_then (hosting_grows F T N ora ans x s.2.2.1.2) fun _ => id) fun _ => id
    all_goals exact ⟨Nat.le_succ _, Nat.le_succ _⟩
  · simp only [choosing, hosted]; split_ifs
    all_goals exact ⟨Nat.le_succ _, Nat.le_succ _⟩
  · obtain ⟨_ | _, s⟩ := s
    exacts [⟨Nat.le_succ _, Nat.le_succ _⟩, fun _ => ⟨Nat.le_succ _, Nat.le_succ _⟩]
end
theorem budget (M : ℕ) : (parts F T N C false).Budget (isOracle F T N) (onSide watch)
    (fun s m => 3600 * m + 1792 * steps F T N s.2.2.1.2.1.log + 2 * s.2.2.1.2.1.log.events.length + 6) M (2 ^ 14 * (M + 2)) where
  first _ := spends_more (k := 0) (P := fun y => steps F T N y.2.2.2.1.2.1.log = 0 ∧ y.2.2.2.1.2.1.log.events.length ≤ 128)
    (calls_lower (Law.calls_map.2 (Law.calls_map.2 (calls_ora (Tamper.Top.calls_opening F T N C)))))
    (Text.leaves_via (Text.leaves_then (begun_empty F T N C _ _) fun _ => id) _) (Nat.zero_le _) fun y r h e => by
      obtain ⟨a, b⟩ := h; omega
  host x s m hx := spends_more (calls_lower (picked_calls F T N C x s hx).1)
    (Text.leaves_via (picked_grows F T N C _ _ x s) _) (by omega) fun y r h e => by obtain ⟨a, b⟩ := h; omega
  last a s m := by
    obtain ⟨_, _ | b, s⟩ := s
    exacts [trivial, Law.calls_mono (calls_lower (Law.calls_map.2
      (Graupel.Release.Marks.Up.calls_last F T N false a (s.1.2, Tamper.Strong.blank s.2)))) (by dsimp only; omega)]
theorem profile : (parts F T N C false).Profile (isOracle F T N) (fun _ => false) (fun _ => 1) := by
  rintro (((z | _ | _ | _) | _) | _) s hx <;> try cases hx
  exact ⟨call (Sum.inr (Sum.inl z)), congrArg lower ((if_pos (.inr rfl)).trans (congrArg _ (if_pos (.inr rfl)))),
    fun _ => weigh_side _ le_rfl⟩
theorem spread : Spread (parts F T N C false) watch Out.Mu.marks (1 / 2 ^ 512) := fun (z z' : Cell) (y' : z'.Ans) h h' (n : z ≠ z') =>
  have a : (Cell.dist z).toOuterMeasure {y | Out.Mu.marks z y = Out.Mu.marks z' y'} ≤ .ofReal (1 / 2 ^ 512) :=
    Out.Mu.spread F T N .opened C z z' y' h h' n
  a
end Graupel.IdealKeygen.Strong.Top
namespace Graupel.IdealKeygen.Strong
open Common.Threshold Graupel.Proof.Hops.Tool
theorem mus : Mus := fun _ F T N C A _ _ _ v M gains sends => by
  have own := (tools.owns _ _ _ _ _ _ _ _ (Top.parts F T N C false) (isOracle F T N) _ A M sends).2.1 _ _ (Top.budget F T N C M)
  refine le_trans (Top.chance_split F T N C A) (add_le_add le_rfl ?_)
  exact ((((tools.collides _ _ _ _ (Top.parts F T N C false) (isOracle F T N) Out.Mu.watch A).2 v 1 (2 ^ 14 * (M + 2))
    (Top.profile F T N C) gains).1 (Fin 64 → Fin 256) Out.Mu.marks (1 / 2 ^ 512) (by positivity) (Top.spread F T N C)).1 own)
end Graupel.IdealKeygen.Strong
