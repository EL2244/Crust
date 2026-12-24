import Aggregate.Outer.Proof.Decoder.KoetterRun
import Aggregate.Outer.Proof.Decoder.Top

open Finset Polynomial
open scoped Classical

namespace Aggregate.Iop.Decoder

theorem koetter_solves : Koetter.KoetterStmt := Koetter.koetter_of interp

end Aggregate.Iop.Decoder
