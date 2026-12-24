import Moulin.Proof.Signer.Whole.Plus
noncomputable section
namespace Moulin.Proof.Up
open Classical Finset Function Shared.Games Common
open Shared.Gauss (Chal Key)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable (O : Table)

def Table.mu (pk : PK) (m : Bytes) : Bytes := take 64 (O (.h (take 64 (O (.h pk.encode)) ++ m)))
def Table.pick (row : Row) (A : Mat) (mu : Bytes) (wt : Digits) : Option Pick :=
  let ct (j : Fin 16) := take 48 (O (.h (points row A mu wt j))); let c (j : Fin 16) := sampleInBall (O (.h (ct j)))
  (first c).map fun j => ⟨least row A wt j, ct j, c j⟩

end Moulin.Proof.Up
