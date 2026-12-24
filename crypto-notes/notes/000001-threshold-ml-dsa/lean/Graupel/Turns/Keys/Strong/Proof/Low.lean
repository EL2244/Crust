import Graupel.Turns.Keys.Strong.Proof.Core
import Graupel.Turns.Keys.Strong.Proof.Ending
import Graupel.Turns.Keys.Strong.Proof.Label
import Graupel.Turns.Keys.Strong.Proof.Lock
import Graupel.Turns.Keys.Strong.Proof.Rows
/-! # After key generation, the strong forms: all hops at the ideal signer -/
namespace Graupel.Turns.Keys.Strong
theorem lowHops : LowHops := ⟨rows, hop12, hop7, hop8, hop9, hop13, hop14, hop15, ends⟩
end Graupel.Turns.Keys.Strong
