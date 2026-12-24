import Refine.MoulinMajorityFull.Proof.AbsTables
/-! # SHAKE128 at the tables

The game draws whole matrices, and the code expands them from SHAKE128. At an input of ExpandA, the first 1,344 bytes
are therefore a stream of the table ux whose first 256 values below q are set to the transform of the game's matrix
entry. All other bytes come from the table x128. Each stream of ux holds at least 256 values below q, so at the tables
ExpandA never reads past these bytes. The layer Common.ExpandA.narrow answers a call of SHAKE128 in the same way, and
only the claims on uniform streams in the folder Stock apply it. In the other bounds the attacker on code has no call of
SHAKE128. They take ExpandA as an oracle on whole matrices and hold for each fixed ux. -/
open Common Common.ExpandA
noncomputable section
namespace Refine.MoulinMajorityFull.Tables
open Classical Shared.Games
open Common.ExpandA (fill ntt)

/-- The input of SHAKE128 for an entry of A: ρ, then the column and the row as one byte each. -/
def entryBytes (p : Spot) : Bytes := List.ofFn p.1 ++ [.ofNat 256 p.2.2, .ofNat 256 p.2.1]
/-- The first 1,344 bytes at that input. -/
def entryStream (X : Tables) (p : Spot) : ExpandA.Stream := ExpandA.fill (ntt (X.ora (.a p.1) p.2.1 p.2.2)) (X.ux p).1
/-- Byte i of SHAKE128 on y: that of entryStream among the first 1,344 bytes at an input of ExpandA, and else that of
x128. -/
def shake128 (X : Tables) (y : Bytes) (i : ℕ) : Fin 256 :=
  if h : (∃ p, y = entryBytes p) ∧ i < 1344 then X.entryStream h.1.choose ⟨i, h.2⟩ else X.x128 y i
end Refine.MoulinMajorityFull.Tables
