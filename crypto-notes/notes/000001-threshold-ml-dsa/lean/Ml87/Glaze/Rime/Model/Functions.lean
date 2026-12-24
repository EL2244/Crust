import Ml87.Glaze.Common.Tools.Norm
import Rime.Model.Sampler
-- A copy of `Rime.Model.Functions`, cut to what is used here, with no constant changed.
/-! # Blocks of bytes

The two types of bytes that the sampler in `Rime/Mldsa87/Model/Functions` reads. -/
namespace Rime

abbrev B (n : ℕ) := Fin n → Fin 256
/-- A block of 136 bytes. -/
abbrev Block := B 136
end Rime
