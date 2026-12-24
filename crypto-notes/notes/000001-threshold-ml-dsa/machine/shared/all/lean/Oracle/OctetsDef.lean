import Calls.Base
namespace Threshold.Orc
open Skel
open E2E (Y unifNat)
/-- n uniform bytes. -/
def octets (n : Nat) : Dist Bytes := iid (unifNat 256) n
/-- Chunk i of a string. -/
def chunk (b : Bytes) (i : Nat) : Y := fun j => Fin.ofNat 256 (b.getD (64 * i + j) 0)
end Threshold.Orc
