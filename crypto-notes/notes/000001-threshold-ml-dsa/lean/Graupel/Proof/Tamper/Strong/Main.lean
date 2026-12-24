import Graupel.Proof.Tamper.Strong.Agrees
import Graupel.Proof.Tamper.Strong.Clear
import Graupel.Proof.Tamper.Strong.Known
import Graupel.Proof.Tamper.Strong.LowCore
import Graupel.Proof.Tamper.Strong.LowEnding
import Graupel.Proof.Tamper.Strong.LowLabel
import Graupel.Proof.Tamper.Strong.LowLock
import Graupel.Proof.Tamper.Strong.LowSet
import Graupel.Proof.Tamper.Strong.Mirrors
import Graupel.Proof.Tamper.Strong.Mus
import Graupel.Proof.Tamper.Strong.Rows
import Graupel.Proof.Tamper.Strong.Solvers
import Graupel.Proof.Tamper.Strong.Sounds
import Graupel.Proof.Tamper.Strong.Split
import Graupel.Proof.Tamper.Strong.Turn
/-! # Graupel after a tampered key generation: the strong form by points, proved -/
noncomputable section
namespace Graupel.Tamper.Strong
open Common
theorem low : Low := ⟨hop12, hop7, hop8, hop9, hop10, hop13, hop14, hop15, ending⟩
theorem hops : Hops := ⟨split, outer_le, mus, mirrors, waits, agrees, freshly, avoids, relays, hop5, sounds, known, rows, turn, low⟩
theorem unforgeable : Unforgeable := ⟨classical_of hops, quantum_of hops⟩
theorem unforgeableAnswered : UnforgeableAnswered :=
  ⟨fun E F T N C ε A qH M n tn most few pos right b => (wider F T N C (fun _ _ _ _ _ _ => trivial) A).trans
      (unforgeable.1 E F T N C ε A qH M n tn most few pos right b),
    fun E F T N C ε B q d k M n tn most few pos right cap b => (wider F T N C (fun _ _ _ _ _ _ => trivial) _).trans
      (unforgeable.2 E F T N C ε B q d k M n tn most few pos right cap b)⟩
theorem unforgeableInClear : UnforgeableInClear := by
  refine ⟨fun E F T N C ε A qH M n tn most few pos right b => ?_, fun E F T N C ε B q d k M n tn most few pos right cap b => ?_⟩
  · have a := unforgeable.1 E F T N C ε A qH M n tn most few pos right b
    have c := (abs_le.1 (inClear F T N C (Graupel.Release.Marks.pointGoal F T N) A pos right)).2
    unfold terms bound at a ⊢
    unfold forge at a ⊢
    push_cast at a ⊢
    linarith
  · have a := unforgeable.2 E F T N C ε B q d k M n tn most few pos right cap b
    have c := (abs_le.1 (inClear F T N C (Graupel.Release.Marks.pointGoal F T N) B.shadow pos right)).2
    rw [Nat.cast_one, one_mul] at a
    exact (sub_le_iff_le_add'.1 c).trans ((add_le_add a le_rfl).trans ((add_assoc ..).trans_le (add_le_add_right
      (Graupel.Release.quantum_step _ _ _ _ _ (by unfold calls; positivity) pos) _)))
end Graupel.Tamper.Strong
