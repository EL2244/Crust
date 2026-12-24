import Orc.OctetsDef
/-! The sizes of the entries of the tables. -/
namespace MlDsa.Signer.Lazy
open Skel

/-- An input of SampleInBall, and its stream. -/
abbrev Name := Fin 48 → Fin 256
abbrev Stream := Fin 256 → Fin 256
/-- The strings for one ρ in which the entries of the matrix are planted. -/
def strings : Dist (List Bytes) := iid (Orc.octets 1024) 30
/-- The messages that the signer refuses. -/
abbrev Refused (ext : Bool) (msg : Bytes) : Prop := ext ∧ msg.length ≠ 64
end MlDsa.Signer.Lazy
