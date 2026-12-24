import Graupel.Proof.Strong.Release.Agrees
import Graupel.Proof.Strong.Release.Clear
import Graupel.Proof.Strong.Release.EndAll
import Graupel.Proof.Strong.Release.Join
import Graupel.Proof.Strong.Release.Known
import Graupel.Proof.Strong.Release.Mirror
import Graupel.Proof.Strong.Release.Mus
import Graupel.Proof.Strong.Release.Outer
import Graupel.Proof.Strong.Release.SignLabel
import Graupel.Proof.Strong.Release.SignLock
import Graupel.Proof.Strong.Release.SignRows
import Graupel.Proof.Strong.Release.SignSet
import Graupel.Proof.Strong.Release.Solvers
import Graupel.Proof.Strong.Release.Waits
/-! # Graupel: the strong and one-more forms at a true release, and standard problems in their bounds -/
noncomputable section
namespace Graupel.Release.Marks
open Classical Finset Function Common Common.Threshold
open Graupel.Top (calls_nonneg)
theorem hops : Hops := ⟨outer, mus, mirrors, upward, waits, agrees, known, rows, hop12, hop7, hop8, hop9, hop10, hop13, hop14,
  hop15, ends⟩
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party) {α : Type}
  (P : Layer (Given E) (Moves F T N) α (Given E) (Moves F T N) (Forgery types)) (A : Threshold.Adversary (scheme F T N) α)
  {x : Generator.Blocks.Teller → ℝ} {y : Ladder.KeyOnly .rom → ℝ}
theorem rises (u : x ∈ generatorTerms) (f : ∀ B, World.rom.nma65 true B ≤ y B) {n ε : ℝ} (n0 : 0 ≤ n) (e : 0 ≤ ε) {A'}
    (run : P.run A = A') : let o := advPrf F T N C A' + advCollision F T N C A'; let c := 2 ^ (1.21 : ℝ) * advForgery F T N C A'
    bound n ε o (machinery F T N C A') c ≤ replaced F T N C x y (bound n ε) P A A' ∧
      quantumBound n ε o (machinery F T N C A') c ≤ replaced F T N C x y (quantumBound n ε) P A A' :=
  let ⟨_, _, _, _, g, _, k⟩ := run ▸ Solver.names F T N C P A
  Top.rises n0 e (add_nonneg (add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _))
    (sum_nonneg fun _ _ => abs_nonneg _)) ENNReal.toReal_nonneg (g.trans_le (Top.generator_term u _ (Solver.generator_asks F T N C P A)))
    (k.trans_le (f _))
theorem unforgeableWith (u : x ∈ generatorTerms) (f : ∀ B, World.rom.nma65 true B ≤ y B) : UnforgeableWith x y :=
  fun E F T N C ε qH M tn most c e ok =>
  ⟨fun A n b => ((more_of hops).1 E F T N C ε A qH M n tn most c e ok b).trans
    (add_le_add le_rfl (rises F T N C _ A u f (calls_nonneg _ M) e rfl).1),
  fun A b => ((strong_of hops).1 E F T N C ε A qH M tn most c e ok b).trans
    (add_le_add le_rfl (rises F T N C _ A u f (calls_nonneg _ M) e (Solver.run_alone F T N A)).1),
  fun A n b => ((points_of hops).1 E F T N C ε A qH M n tn most c e ok b).trans
    (add_le_add le_rfl (rises F T N C _ A u f (calls_nonneg _ M) e (Solver.run_sorted F T N n A)).1)⟩
theorem quantumUnforgeableWith (u : x ∈ generatorTerms) (f : ∀ B, World.rom.nma65 true B ≤ y B) : QuantumUnforgeableWith x y :=
  fun E F T N C ε q d h M tn most c e ok =>
  ⟨fun B n caps b => ((more_of hops).2 E F T N C ε B q d h M n tn most c e ok caps b).trans
    (add_le_add le_rfl (rises F T N C _ B.shadow u f (add_nonneg (by positivity) (calls_nonneg _ M)) e rfl).2),
  fun B caps b => ((strong_of hops).2 E F T N C ε B q d h M tn most c e ok caps b).trans (add_le_add le_rfl
    (rises F T N C _ B.shadow u f (add_nonneg (by positivity) (calls_nonneg _ M)) e (Solver.run_alone F T N B.shadow)).2),
  fun B n caps b => ((points_of hops).2 E F T N C ε B q d h M n tn most c e ok caps b).trans (add_le_add le_rfl
    (rises F T N C _ B.shadow u f (add_nonneg (by positivity) (calls_nonneg _ M)) e (Solver.run_sorted F T N n B.shadow)).2)⟩
theorem fromStandard : FromStandard := fun _ u =>
  ⟨fun _ v => ⟨unforgeableWith u (Top.key_term v), quantumUnforgeableWith u (Top.key_term v)⟩,
    fun passes pre S low high => unforgeableWith u fun B => Graupel.Ending.toStock B passes pre S low high⟩
theorem clearBounds : ClearBounds := fun E F T N C ε M tn most c e ok => by
  have near {α} (win) (A : Threshold.Adversary (scheme F T N) α) : successClear F T N win C A ≤ success F T N win C A + ε :=
    sub_le_iff_le_add'.1 (abs_le.1 ((inClear E F T N C α win A).2 ε (by omega) e ok)).2
  have one (n o m c : ℝ) : bound n ε o m c + ε ≤ bound n (2 * ε) o m c := by unfold bound; linarith
  have two (d q k : ℕ) (o m c : ℝ) := quantum_step (d * q + calls k M) ε o m c (by unfold calls; positivity) e
  have join {x y a b b' : ℝ} (u : x ≤ y + ε) (v : y ≤ a + b) (w : b + ε ≤ b') : x ≤ a + b' := by linarith
  exact ⟨fun A qH n b => join (near _ A) ((more_of hops).1 E F T N C ε A qH M n tn most c e ok b) (one ..),
    fun B q d h n caps b => join (near _ _) ((more_of hops).2 E F T N C ε B q d h M n tn most c e ok caps b) (two ..),
    fun A qH b => join (near _ A) ((strong_of hops).1 E F T N C ε A qH M tn most c e ok b) (one ..),
    fun B q d h caps b => join (near _ _) ((strong_of hops).2 E F T N C ε B q d h M tn most c e ok caps b) (two ..),
    fun A qH n b => join (near _ A) ((points_of hops).1 E F T N C ε A qH M n tn most c e ok b) (one ..),
    fun B q d h n caps b => join (near _ _) ((points_of hops).2 E F T N C ε B q d h M n tn most c e ok caps b) (two ..)⟩
end Graupel.Release.Marks
