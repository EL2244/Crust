import Graupel.Turns.Whole.Proof.CostsLifted
import Graupel.Turns.Whole.Proof.Opening.NumGains
import Graupel.Turns.Whole.Statement.Opening.Costs
/-! # Graupel with tokens, the count at the opening: the counts of the reductions -/
open Common.Hop Graupel.Proof Graupel.Reductions
noncomputable section
namespace Graupel.Turns.Whole.Opening
open Classical Function Common Common.Threshold
open Graupel.Proof.Hops.Tool Graupel.Proof.Two Graupel.Proof.Two.Whole.Wide
open Graupel.Proof.Solver (own_messages)
open Graupel.Proof.Sign.Tokens (flag)
open Graupel.Solver (shaped_profile Counted)
attribute [local irreducible] Law.Calls in
theorem costs : Costs := fun E F Z C A qH M b => by
  refine ⟨Sign.Tokens.Listed.opening_asks _, Sign.Tokens.Listed.circular_asks _, asks_blocks F Z C A, asks_lock F Z C A, fun x => ?_⟩
  have one := under (counts_toWide (C := C)) (by decide) ⟨fun i => (b i).1, fun i => (b i).2⟩
  exact Law.calls_mono (under_shaped forger_shaped (by decide) (fresh_limits none one) x) (by omega)
namespace Solver
open Whole.Solver (run_carried run_tableless run_fresh Fit counted_carried told_carried counted_tableless counted_fresh profile_fresh
  counted_pairs counted_collision)
variable {E : Evaluator} (F : Primitives E) (Z : Sizes) (C : Finset Party) (A : Adversary F Z (Forgery types))
theorem carried_eq (r) : (Whole.Solver.carried (toWide F Z C) r).run A = carried F Z C A r := run_carried ..
theorem tableless_eq (r) : (Whole.Solver.tableless (toWide F Z C) r).run A = tableless F Z C A r :=
  (run_tableless ..).trans (congrArg _ (carried_eq F Z C A r))
theorem fresh_eq (r) : (Whole.Solver.freshBlocks (toWide F Z C) r).run A = freshBlocks F Z C A r :=
  (run_fresh ..).trans (congrArg _ (tableless_eq F Z C A r))
theorem run_opening : (opening F Z C).run A = Sign.Tokens.Listed.toOpening.run (carried F Z C A flag) :=
  (composes ..).trans (congrArg _ (carried_eq F Z C A flag))
theorem run_circular : (circular F Z C).run A = Sign.Tokens.Listed.toCircular.run (carried F Z C A flag) :=
  (composes ..).trans (congrArg _ (carried_eq F Z C A flag))
theorem run_generator : (generator F Z C).run A = (Sign.Tokens.Listed.toBlocks caps engine).run (tableless F Z C A flag) :=
  (composes ..).trans (congrArg _ (tableless_eq F Z C A flag))
theorem run_lock (m) : (lock F Z C m).run A = (Lock.reduction (Sign.setup caps engine) m).run
    ((Sign.Tokens.Listed.toLock caps engine).run (freshBlocks F Z C A flag)) :=
  (composes ..).trans (congrArg _ ((composes ..).trans (congrArg _ (fresh_eq F Z C A flag))))
theorem run_forger : (forger F Z C).run A = (toForger caps engine).run (freshBlocks F Z C A none) :=
  (composes ..).trans (congrArg _ (fresh_eq F Z C A none))
theorem named : Named := fun _ F Z C A => by
  simp only [run_opening, run_circular, run_generator, run_lock, run_forger]
  exact ⟨rfl, rfl⟩
theorem calls_goal (f) (g : Conf F Z) : Law.Calls (fun _ => true) (goal F Z f g) (4 + 2 * g.log.events.length) :=
  Law.calls_mono (n := 4) (Law.calls_map.2 ⟨by simp, fun _ => ⟨by simp, fun _ => ⟨by simp, fun _ => ⟨by simp, fun _ => trivial⟩⟩⟩⟩)
    (by omega)
variable {F Z C} in
theorem fit_toWide : Fit (toWide F Z C) := by
  have p := pays_toWide (F := F) (Z := Z) (C := C) (d := 2) (g := 84928) (e := 1)
  have low : ∀ y : Below (E := E) Z C ⊕ Cell, Proof.Whole.sided (Proof.Whole.byMark Tokens.Call.isOra 2 84928) 1 y ≤
      Proof.Whole.sided (rateAbove 2 84928) 1 y := by
    rintro (y | y)
    · cases y <;> simp [Proof.Whole.byMark, rateAbove, Tokens.Call.isOra]
    · exact le_rfl
  exact ⟨counts_toWide, fun i => (p.first i).weaken low (by omega), fun x s => (p.host x s).weaken low le_rfl,
    fun y s => (p.last y s).weaken low (by omega)⟩
attribute [local irreducible] Law.Calls
theorem lifted : Lifted := fun E F Z C B q d h M caps' sends => by
  obtain ⟨-, -, -, -, -, ⟨-, -, arms⟩, -⟩ := Sign.profiles caps engine
  have pLock := Sign.Tokens.Listed.lock_shaped caps engine
  have pGen := (Sign.Tokens.Listed.blocks_shaped caps engine).1
  have pForger := forger_shaped
  obtain ⟨lane, -⟩ := Lock.profiles Hops.tools
  have fit := fit_toWide (F := F) (Z := Z) (C := C)
  have one := counted_carried flag fit sends
  have told := told_carried flag fit sends
  obtain ⟨two, told2⟩ := counted_tableless flag fit sends
  obtain ⟨three, told3⟩ := counted_fresh flag fit sends
  have four := three.comp told3 (shaped_profile pLock.1) rfl pLock.1.2
  have told4 := own_messages (shaped_profile pLock.1) pLock.2 told3
  have a : Counted (opening F Z C) _ _ _ _ _ := one.comp told (shaped_profile Sign.Tokens.Listed.opening_shaped.1) rfl Sign.Tokens.Listed.opening_shaped.1.2
  have b : Counted (circular F Z C) _ _ _ _ _ := one.comp told (shaped_profile Sign.Tokens.Listed.circular_shaped.1) rfl Sign.Tokens.Listed.circular_shaped.1.2
  have g : Counted (generator F Z C) _ _ _ _ _ := two.comp told2 (shaped_profile pGen) rfl pGen.2
  have e (m) : Counted (lock F Z C m) _ _ _ _ _ := four.comp told4
    (fun x s hx => ⟨_, (lane _ m).1.host s x hx, fun k => (lane _ m).1.weigh _ x k hx⟩) rfl ((lane _ m).2.1 16 arms)
  have f : Counted (forger F Z C) _ _ _ _ _ := (counted_fresh none fit sends).1.comp (counted_fresh none fit sends).2
    (shaped_profile pForger) rfl pForger.2
  have p : (forger F Z C).Profile Move.isOracle (fun _ => true) (max · 2) :=
    profile_mono (Pass.profile_comp (profile_fresh none fit) (shaped_profile pForger)) fun k => by omega
  refine ⟨(counted_pairs F Z C sends (calls_goal F Z)).row caps' (by omega) fun _ => ?_,
    (counted_collision F Z C sends).row caps' (by omega) fun _ => Graupel.Solver.calls_closed _,
    a.row caps' (by omega) ?_, b.row caps' (by omega) ?_, g.row caps' (by omega) ?_, fun m => (e m).row caps' (by omega) ?_,
    f.row caps' (by omega) fun _ => _root_.Common.calls_none _, fun a n m => ?_⟩
  · exact Priced.asks_pairs _ sends
  · rw [run_opening F Z C B.shadow]; exact fun _ => Sign.Tokens.Listed.opening_asks _
  · rw [run_circular F Z C B.shadow]; exact fun _ => Sign.Tokens.Listed.circular_asks _
  · rw [run_generator F Z C B.shadow]; exact fun _ => Opening.asks_blocks F Z C _
  · rw [run_lock F Z C B.shadow]; exact fun _ => Opening.asks_lock F Z C _ m
  · simpa only [one_mul] using Proof.Solver.parted _ _ _ _ _ _ _ _ _ _ _ _ B 1 q d h 2 1 n m a p caps' (by decide)
end Solver
end Graupel.Turns.Whole.Opening
