import Graupel.Adaptive.Keys.Proof.RowsDealt
import Graupel.Adaptive.Keys.Proof.RowsIdeal
import Graupel.Adaptive.Keys.Proof.SignChain
import Graupel.Adaptive.Keys.Proof.Standard
import Graupel.Moves.Proof.CountPlay
import Graupel.Moves.Proof.NumCapsules
import Graupel.Moves.Proof.NumJoin
import Graupel.Moves.Statement.Corollaries
/-! # Across resharing under adaptive corruption: the named solvers, their calls, and standard problems in the bounds -/
noncomputable section
namespace Graupel.Reshare.Moves
open Classical Finset Function Common Common.Threshold Graupel.Falls Graupel.Proof
open Graupel.Adaptive.After (Drift Signing toStatic)
set_option exponentiation.threshold 600
variable {S : Source} {E : Evaluator} {L : Line} {kem : Kem} (F : Prims E L kem.CT) (A : Adversary F S) (D : Drift S) (rel : Bool)

namespace Solver
open Common.Hop
theorem run_capsule (s j) : (capsule S F s j).run A = (toCca F s j).run (caller F S A) := composes ..
theorem run_central : (central S F).run A = Moves.central F A := (composes ..).trans (congrArg _ (composes ..))
theorem run_tableless : (tableless D F).run A = Adaptive.After.tableless D (Moves.central F A) :=
  (composes ..).trans (congrArg _ (run_central F A))
theorem run_fresh : (freshBlocks D F).run A = Adaptive.After.freshBlocks D (Moves.central F A) :=
  (composes ..).trans (congrArg _ (run_tableless F A D))
theorem run_generator : (generator D F rel).run A = (Adaptive.After.toBlocks rel D).run (Adaptive.After.tableless D (Moves.central F A)) :=
  (composes ..).trans (congrArg _ (run_tableless F A D))
theorem run_lock (m) : (lock D F rel m).run A = (Adaptive.Centre.reduction (Sign.setup caps engine) m).run
    ((Adaptive.After.toLock rel D).run (Adaptive.After.freshBlocks D (Moves.central F A))) :=
  (composes ..).trans (congrArg _ ((composes ..).trans (congrArg _ (run_fresh F A D))))
theorem run_forger : (forger D F rel).run A =
    (Adaptive.After.toForger rel D).run ((toStatic D).run (Adaptive.After.freshBlocks D (Moves.central F A))) :=
  (composes ..).trans (congrArg _ ((composes ..).trans (congrArg _ (run_fresh F A D))))
theorem run_table {Q : Type} {R : Q → Type} (P : Common.Layer _ (Signing S) _ Unit R Bool) :
    ((central S F).comp P).run A = P.run (Moves.central F A) := (composes ..).trans (congrArg _ (run_central F A))
theorem names : Names := fun _ _ _ F rel => by
  refine ⟨fun S D A => ⟨fun δ γ n => ?_, ?_, ?_, ?_⟩, fun A => ?_, fun A => ?_⟩
  · simp only [run_capsule]; rfl
  · rw [run_generator]; rfl
  · exact sum_congr rfl fun m _ => by rw [run_lock]
  · rw [run_forger, Adaptive.After.advForgery]
  · rw [Dealt.opening, Dealt.circular, run_table, run_table]; rfl
  · rw [Ideal.opening, Ideal.circular, run_table, run_table]; rfl
end Solver

attribute [local irreducible] Law.Calls Whole.Costs in
open _root_.Graupel.Reshare.Moves.Solver in
theorem costs_of (h1 : Fronted) (h2 : Imitated) (h3 : Sums.Paid) : Costs := fun E L kem F rel => by
  refine ⟨fun A => ?_, fun A => ?_, fun S D A q M n z b => ⟨fun s j x => ?_, ?_, fun m => ?_, fun x => ?_⟩⟩
  · rw [Solver.Dealt.opening, Solver.Dealt.circular, run_table, run_table]; exact Adaptive.After.asks_dealt rel _
  · rw [Solver.Ideal.opening, Solver.Ideal.circular, run_table, run_table]; exact Adaptive.After.asks_ideal rel _
  · rw [run_capsule]; exact Capsules.asks_cca F (fun i => (Count.counted_players _ _ _ _ b i).2.2.1) s j x
  · rw [run_generator]; exact Adaptive.After.asks_blocks rel D _
  · rw [run_lock]; exact Adaptive.After.asks_lock D rel _ m
  · rw [run_forger]
    exact Law.calls_mono (Adaptive.After.asks_forger D rel _ (central_costs h1 h2 h3 z b 1 0 35) x) (by rw [Nat.max_zero]; omega)

section
attribute [local irreducible] Law.Calls
variable {x : Generator.Blocks.Teller → ℝ} {y : Ladder.KeyOnly .rom → ℝ} (u : x ∈ generatorTerms) (f : ∀ B, World.rom.nma65 true B ≤ y B)
include u f in
theorem boundsWith (costs : Costs) {D : Drift S} {table Correct} (pos : ∀ rel B, 0 ≤ table rel B) (h : Bounds D table Correct) :
    BoundsWith x y D table Correct := fun E L kem F A ε δ γ qH M n z e ok a s b => by
  intro limit
  have rises (rel : Bool) {ε : ℝ} (e : 0 ≤ ε) : Moves.limit F A D table rel ε δ γ qH M n ≤ limit rel ε := by
    obtain ⟨-, m, -, k⟩ := (Solver.names E L kem F rel).1 S D A
    have c : (0 : ℝ) ≤ if rel then 2 ^ (1.21 : ℝ) else 1 := by split_ifs <;> positivity
    unfold Moves.limit
    dsimp only
    rw [m, k]
    exact (Graupel.Sizes.claims.2.1 _ _ _ _ _ _ _ _ _ _ (by unfold Adaptive.calls; positivity) e
      (add_nonneg (add_nonneg (pos ..) (abs_nonneg _)) (sum_nonneg fun _ _ => abs_nonneg _))
      (mul_nonneg c ENNReal.toReal_nonneg) le_rfl le_rfl le_rfl
      (add_le_add (add_le_add le_rfl (Top.generator_term u _ ((costs E L kem F rel).2.2 S D A qH M n z b).2.1)) le_rfl)
      (mul_le_mul_of_nonneg_left (f _) c)).1
  obtain ⟨a1, a2, a3, a4, a5⟩ := h E L kem F A ε δ γ qH M n z e ok a s b
  exact ⟨a1.trans (rises false e), a2.trans (rises true e), a3.trans (rises true e), a4.trans (rises true e),
    a5.trans (rises true (by positivity))⟩
attribute [local irreducible] Adaptive.After.Dealt.table Adaptive.After.Ideal.table in
theorem fromStandard (costs : Costs) (a : Altered) (b : AfterIdeal) : FromStandard := fun x u => by
  unfold Altered at a; unfold AfterIdeal at b
  have all {y} (f : ∀ B, World.rom.nma65 true B ≤ y B) : BothWith x y := by
    have a' := boundsWith u f costs Adaptive.After.dealt_nonneg a
    have b' := boundsWith u f costs Adaptive.After.ideal_nonneg b
    unfold BothWith
    exact ⟨a', b'⟩
  exact ⟨fun _ v => all (Top.key_term v), fun passes pre S low high => all fun B => Graupel.Ending.toStock B passes pre S low high⟩
theorem standardSolvers (costs : Costs) : StandardSolvers := fun S D E L kem F A qH M n rel z b =>
  have c := (costs E L kem F rel).2.2 S D A qH M n z b
  Adaptive.few c.2.2.2 c.2.1
end
end Graupel.Reshare.Moves
