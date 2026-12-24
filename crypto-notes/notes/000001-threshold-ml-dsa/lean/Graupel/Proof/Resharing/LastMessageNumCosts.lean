import Graupel.Proof.LastMessage.NumSolvers
import Graupel.Proof.Resharing.LastMessageNum
import Graupel.Statement.Resharing.LastMessageCosts
open Common.Hop Graupel.LastMessage Graupel.Proof Graupel.Solver
/-! # Graupel across resharing: the counts of the reductions for the count at the last message -/
noncomputable section
namespace Graupel.Reshare.LastMessage.Solver
open Classical Finset Function Common Common.Threshold
open Common (Layer Sends onBelow)
open Graupel.Proof.Hops.Tool Graupel.Proof.Two
open Graupel.Proof.Whole (Pays byMark)
open Graupel.Proof.Solver (oracles messages own_oracles own_messages)
open Graupel.Solver (Counted shaped_profile)
attribute [local irreducible] rings
variable {E : Evaluator} {L : Line} {kem : Kem} (F : Prims E L kem.CT) (C : Finset (Seat L)) (A : Adversary F)
theorem run_central : (central F C).run A = LastMessage.central F C A :=
  (composes ..).trans (congrArg _ ((composes ..).trans (congrArg _ ((composes ..).trans (congrArg _ ((composes ..).trans
    (congrArg _ (composes ..))))))))
theorem run_tableless : (tableless F C).run A = LastMessage.tableless F C A := (composes ..).trans (congrArg _ (run_central F C A))
theorem run_fresh : (freshBlocks F C).run A = LastMessage.freshBlocks F C A := (composes ..).trans (congrArg _ (run_tableless F C A))
theorem run_opening : (opening F C).run A = LastMessage.toOpening.run (LastMessage.central F C A) :=
  (composes ..).trans (congrArg _ (run_central F C A))
theorem run_circular : (circular F C).run A = LastMessage.toCircular.run (LastMessage.central F C A) :=
  (composes ..).trans (congrArg _ (run_central F C A))
theorem run_generator : (generator F C).run A = (Sign.Blind.toBlocks caps engine).run (LastMessage.tableless F C A) :=
  (composes ..).trans (congrArg _ (run_tableless F C A))
theorem run_lock (m) : (lock F C m).run A = (Lock.reduction (Sign.setup caps engine) m).run
    ((Sign.Blind.toLock caps engine).run (LastMessage.freshBlocks F C A)) :=
  (composes ..).trans (congrArg _ ((composes ..).trans (congrArg _ (run_fresh F C A))))
theorem run_forger : (forger F C).run A = (LastMessage.toForger caps engine).run (LastMessage.freshBlocks F C A) :=
  (composes ..).trans (congrArg _ (run_fresh F C A))
theorem named : Named := fun _ _ _ F C A => by
  simp only [run_opening, run_circular, run_generator, run_lock, run_forger]
  exact ⟨rfl, rfl⟩
theorem pays_central : Pays (central F C) (byMark Sign.Call.isOra 1 1) 1
    (fun x => if x.isOracle then max 2 1 else 8960 * 2 + 112 * (50752 + 2 * 2) + 46928 * 1)
    (134 + (265 + (396 + (50752 + (0 + (3 * 2 + (50752 + 2 * 2))))))) (0 + 2 * 2 + 50752 + 396 + 265 + 134) := by
  obtain ⟨a, b, e, f⟩ := layered caps engine (setup E C) (rosters E C) (links F C) (2 ^ 32) Sign.Output Sign.Output
    fun a _ _ => a
  have w := pays_watched F C (d := 2) (g := 50752) (e := 1)
  rw [show rateBelow (E := E) (T := L.t 0) (N := L.n 0) (C := bad C 0) 2 50752 = byMark Whole.Wide.Call.isOra 2 50752 from rfl] at w
  exact (((w.comp (a.pays (d := 2) (d' := 2) (g := 396) (k := 50752) le_rfl le_rfl (by norm_num))).comp
    (b.pays (d := 1) (d' := 2) (g := 265) (k := 396) le_rfl le_rfl (by norm_num))).comp
    (e.pays (d := 1) (d' := 1) (g := 134) (k := 265) le_rfl le_rfl (by norm_num))).comp
    (f.pays (d := 1) (d' := 1) (g := 1) (k := 134) le_rfl le_rfl (by norm_num))
theorem profile_central : (central F C).Profile Move.isOracle Sign.Call.isOra fun k => max (max k 2) 1 := by
  obtain ⟨a, b, e, f⟩ := layered caps engine (setup E C) (rosters E C) (links F C) (2 ^ 32) Sign.Output Sign.Output
    fun a _ _ => a
  exact Pass.profile_comp (Pass.profile_comp (Pass.profile_comp (Pass.profile_comp (profile_watched F C) a.1) b.1) e.1) f.1
theorem profile_forger : (forger F C).Profile Move.isOracle (fun _ => true) (max · 2) :=
  let ⟨core, mid, _⟩ := Sign.profiles caps engine
  profile_mono (Pass.profile_comp (Pass.profile_comp (Pass.profile_comp (profile_central F C) (shaped_profile core.1))
    (shaped_profile mid.1)) (shaped_profile (LastMessage.forger_shaped caps engine))) fun k => by omega
variable {A} {M : ℕ} (sends : Sends Move.isOracle A M)
include sends
theorem counted_central : Solver.Counted (central F C) Move.isOracle Sign.Call.isOra A 2 (6000000 * (M + 2)) :=
  ⟨⟨_, profile_central F C, rfl⟩, (pays_central F C).own sends (k := 6000000) (fun x hx => by simp [hx])
    (by rintro (y | y); exacts [(Bool.toNat_le _).trans (ite_self 1).ge, le_rfl]) (by omega)⟩
theorem told_central : (central F C).Own Move.isOracle (messages Sign.Call.isOra) A (14336 * (M + 2) + 262) := by
  obtain ⟨a, b, e, f⟩ := layered caps engine (setup E C) (rosters E C) (links F C) (2 ^ 32) Sign.Output Sign.Output
    fun a _ _ => a
  have := own_messages f.1 f.2.2.1 (own_messages e.1 e.2.2.1 (own_messages b.1 b.2.2.1 (own_messages a.1 a.2.2.1
    ((Pass.owns _ _ _ _ _ _ _ _ _ _ _ A M sends).1 _ _ (counts_watched F C).sends))))
  exact (Pass.owns _ _ _ _ _ _ _ _ _ _ _ A M sends).2.2 _ _ (by omega) this
theorem counted_fresh : Solver.Counted (freshBlocks F C) Move.isOracle Sign.Call.isOra A 2 (6000000 * (M + 2)) ∧
    (freshBlocks F C).Own Move.isOracle (messages Sign.Call.isOra) A (14336 * (M + 2) + 266) := by
  obtain ⟨core, mid, -⟩ := Sign.profiles caps engine
  have told := told_central F C sends
  have told2 := own_messages (shaped_profile core.1) core.2 told
  have three := ((counted_central F C sends).comp told (shaped_profile core.1) rfl core.1.2).comp told2
    (shaped_profile mid.1) rfl mid.1.2
  have told3 := own_messages (shaped_profile mid.1) mid.2 told2
  simp only [zero_mul, add_zero, one_mul] at three told3
  exact ⟨three, told3⟩
theorem counted_forger :
    Solver.Counted (forger F C) Move.isOracle (fun _ => true) A 2 (6000000 * (M + 2) + 34 * (14336 * (M + 2) + 266 + 2)) :=
  (counted_fresh F C sends).1.comp (counted_fresh F C sends).2 (shaped_profile (LastMessage.forger_shaped caps engine)) rfl
    (LastMessage.forger_shaped caps engine).2
omit sends
attribute [local irreducible] Law.Calls
variable (A)
theorem asks_below : Asks ((opening F C).run A ()) 1 ∧ Asks ((circular F C).run A ()) 1 ∧
    Asks ((generator F C).run A ()) (2 ^ 64) ∧ ∀ m, Asks ((lock F C m).run A ()) (2 ^ 60 * 768 * 64) := by
  simp only [run_opening, run_circular, run_generator, run_lock]
  exact ⟨LastMessage.opening_asks _, LastMessage.circular_asks _, asks_blocks F C A, fun m => lock_asks _ m _⟩
theorem costs : Costs := fun _ _ _ F C A qH M b => by
  obtain ⟨u, v, w, y⟩ := asks_below F C A
  refine ⟨u, v, w, y, fun x => ?_⟩
  exact Law.calls_mono (calls_layer (k := 2) (profile_forger F C) (by decide) (Solver.own_weaker
    (by rintro (_ | _) _ <;> rfl) (counted_forger F C fun x => (b x).2).2) (fun x => (b x).1) x) (by omega)
theorem lifted : Lifted := fun E L kem F C B q d h M caps' sends => by
  obtain ⟨pCore, -, -, -, -, ⟨-, -, arms⟩, -⟩ := Sign.profiles caps engine
  have pGen := Sign.Blind.labelled_shaped caps engine (R := fun _ : Unit => Streams × PlainBlock) _ fun _ => calls_one ()
  have pLock := lock_shaped caps engine
  obtain ⟨lane, -⟩ := Lock.profiles Hops.tools
  have one := counted_central F C sends
  have told := told_central F C sends
  have two : Solver.Counted (tableless F C) _ _ _ _ _ := one.comp told (shaped_profile pCore.1) rfl pCore.1.2
  have told2 : (tableless F C).Own _ _ _ _ := own_messages (shaped_profile pCore.1) pCore.2 told
  obtain ⟨three, told3⟩ := counted_fresh F C sends
  have four := three.comp told3 (shaped_profile pLock.1) rfl pLock.1.2
  have told4 := own_messages (shaped_profile pLock.1) pLock.2 told3
  have a : Solver.Counted (opening F C) _ _ _ _ _ := one.comp told (shaped_profile LastMessage.opening_shaped.1) rfl LastMessage.opening_shaped.1.2
  have b : Solver.Counted (circular F C) _ _ _ _ _ := one.comp told (shaped_profile LastMessage.circular_shaped.1) rfl LastMessage.circular_shaped.1.2
  have g : Solver.Counted (generator F C) _ _ _ _ _ := two.comp told2 (shaped_profile pGen.1) rfl pGen.1.2
  have e (m) : Solver.Counted (lock F C m) _ _ _ _ _ := four.comp told4
    (fun x s hx => ⟨_, (lane _ m).1.host s x hx, fun k => (lane _ m).1.weigh _ x k hx⟩) rfl ((lane _ m).2.1 16 arms)
  obtain ⟨a', b', g', e'⟩ := asks_below F C B.shadow
  exact ⟨a.row caps' (by omega) fun _ => a', b.row caps' (by omega) fun _ => b', g.row caps' (by omega) fun _ => g',
    fun m => (e m).row caps' (by omega) fun _ => e' m, (counted_forger F C sends).row caps' (by omega) fun _ => calls_none _, fun a n m => by
      simpa only [one_mul] using Solver.parted _ _ _ _ _ _ _ _ _ _ _ _ B 1 q d h 2 1 n m a (profile_forger F C) caps' (by decide)⟩
end Graupel.Reshare.LastMessage.Solver
