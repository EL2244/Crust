import Graupel.Proof.Tamper.Release.Agrees
import Graupel.Proof.Tamper.Release.Avoids
import Graupel.Proof.Tamper.Release.Core
import Graupel.Proof.Tamper.Release.Ending
import Graupel.Proof.Tamper.Release.Five
import Graupel.Proof.Tamper.Release.Fresh
import Graupel.Proof.Tamper.Release.Join
import Graupel.Proof.Tamper.Release.Known
import Graupel.Proof.Tamper.Release.Label
import Graupel.Proof.Tamper.Release.Lock
import Graupel.Proof.Tamper.Release.Mirrors
import Graupel.Proof.Tamper.Release.Mus
import Graupel.Proof.Tamper.Release.Relayed
import Graupel.Proof.Tamper.Release.Rows
import Graupel.Proof.Tamper.Release.Set
import Graupel.Proof.Tamper.Release.Waits
/-! # Graupel after a tampered key generation: the claims at a true release from the hops -/
namespace Graupel.Tamper.Release
theorem hops : Hops := ⟨outer_le, mus, mirrors, waits, agrees, fresh, avoids, relayed, hop5, known, rows, hop12, hop7, hop8, hop9,
  hop10, hop13, hop14, hop15, ending⟩
end Graupel.Tamper.Release
