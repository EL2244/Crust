import Gyre.Async.ReadsOn.Quantum.Proof
import Gyre.Async.Quantum.Seeded
namespace Gyre.Async.ReadsOn.Quantum.Main
open Common
theorem quantum {L : Type} [Field L] [Algebra Fq L] [Fintype L] : Whole L := whole_of (Gyre.Async.Quantum.Seeded.whole L)
end Gyre.Async.ReadsOn.Quantum.Main
