import Calls.Pack
import Calls.Num
import Oracle.EnvDef
import Calls.Answers
/-! A key read from the bytes of a public key. -/
namespace Threshold.Orc
open Skel Classical Threshold.Spec Threshold.LazyTools
open E2E (Y Env Key bytesOf tab verifyProg)

/-- A key with the public key pk, if pk is well formed. -/
def keyFrom (pk : Bytes) : Key :=
  ⟨Fin.ofNat _ ((pk.take 32).foldr (fun b a => b + 256 * a) 0), tab 1536 fun n => MM.nat (8192 * unpack 10 pk 32 n)⟩
end Threshold.Orc
