import Graupel.Statement.Plain
namespace Graupel.Proof.Hops
open Finset
open Common (q Fq Vec Mat Pair Bytes Sig scale centred size high useHint modpm part)

abbrev Dig := ByteString 64
abbrev Seed := ByteString 48
abbrev Block := ByteString 136

abbrev Strings := Fin 320 → Block

end Graupel.Proof.Hops
