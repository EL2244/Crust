import Game.Oracles
namespace MlDsa.Orc
open Skel
open Problems (Y unifNat)
/-- n uniform bytes. -/
def octets (n : Nat) : Dist Bytes := iid (unifNat 256) n
/-- Chunk i of a string. -/
def chunk (b : Bytes) (i : Nat) : Y := fun j => Fin.ofNat 256 (b.getD (64 * i + j) 0)
end MlDsa.Orc
