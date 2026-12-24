import Graupel.Proof.Tamper.Agrees
import Graupel.Proof.Tamper.Avoids
import Graupel.Proof.Tamper.Drift
import Graupel.Proof.Tamper.Early
import Graupel.Proof.Tamper.Ending
import Graupel.Proof.Tamper.Five
import Graupel.Proof.Tamper.Fresh
import Graupel.Proof.Tamper.Gate
import Graupel.Proof.Tamper.Join
import Graupel.Proof.Tamper.Known
import Graupel.Proof.Tamper.Label
import Graupel.Proof.Tamper.Lock
import Graupel.Proof.Tamper.Mirrors
import Graupel.Proof.Tamper.Mus
import Graupel.Proof.Tamper.Ranged
import Graupel.Proof.Tamper.Relayed
import Graupel.Proof.Tamper.Rows
import Graupel.Proof.Tamper.Set
import Graupel.Proof.Tamper.Solvers
import Graupel.Proof.Tamper.Waits
/-! # Graupel after a tampered key generation: the claims from the hops -/
namespace Graupel.Tamper
theorem hops : Hops := ⟨outer_le _, mus _, mirrors, waits, agrees, fresh, avoids, relayed, ranged, hop5, known, rows, hop12, hop7, hop8,
  hop9, hop10, hop13, hop14, hop15, ending⟩
end Graupel.Tamper
