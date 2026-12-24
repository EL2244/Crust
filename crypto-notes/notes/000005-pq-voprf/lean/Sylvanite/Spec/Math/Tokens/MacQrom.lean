import Meta.Num
import Sylvanite.Spec.Math.Tokens.MacRom
import Sylvanite.Spec.Lemmas.Math.Quantum.Equiv
import Sylvanite.Spec.Math.Nizk.RomZkDefs
import Sylvanite.Spec.Lemmas.Math.Nizk.Prob
import Sylvanite.Spec.Lemmas.Math.Quantum.ClosureMore
import Sylvanite.Spec.Lemmas.Math.Final.AverageRom
import Sylvanite.Spec.Lemmas.Math.Final.Basic
import Sylvanite.Spec.Reductions
/-! The loss `qErr` for the MAC in the quantum random-oracle model, for `T` hash queries and `n` calls of the holder. -/
open ENNReal PMF
namespace Sylvanite.Tok.MacRom
open Final Final.Model Privacy Sylvanite.Comp Quantum
/-- The loss for `T` hash queries and `n` calls of the holder. -/
noncomputable def qErr (T n : ℕ) : ℝ≥0∞ := 16 * (T ^ 2 + n ^ 2 * (T + 1)) / 2 ^ 256 + n / 2 ^ num(digestBits)

end Sylvanite.Tok.MacRom
