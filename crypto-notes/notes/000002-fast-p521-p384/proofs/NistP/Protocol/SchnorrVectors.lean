import NistP.Protocol.SchnorrExec

/-!
# Test vectors for the Schnorr signature

Values of our Python model of the example scheme, `model.py`; these are tests, run by the compiler's evaluator.
-/
namespace NistP.Exec.Schnorr
open Hash

private def seed (len : Nat) : Bytes := (List.range len).map UInt8.ofNat
private def pk66 : Bytes := hex
  "0301eb6407086cf2b777fdb778a59e95cf41c59cffaf993f7b3ac8e457c1ef518df7badf51fe185e6f9f5df78ab1666c1253960fcf8552b6125e2c4dc940a3c4c1586c"
private def sig66 : Bytes := hex
  "02007ad5fa90c0429c1772e1b40b16384f641493030c42d48ec034cc1c8d176be1b0a416309d9f34f47771b9cf5a6df5d55f0e9c808d56382a2866caa64187d98a6d79012bfb2724161597e2bbe9bf75dfeff2969cd5d359f6a5f5aceac08e0de6d97e677a47fcb4c9cff2eff0c231e68e9a1621a9dd609865e708894945183da387d84b7a"

#guard publicKey params521 suite521 (seed 66) = pk66
#guard sign params521 suite521 (seed 66) pk66 [] [] = hex
  "02000f44aa97a973e6134f9145e93d66140855c52693808c8d323db3ba15b708d4832b5dcc491effbb7e164eb12a070fe224b6961f378bc8369ff7256ab8b55d90f06a01c564fd8c081e93f9ef601e3e5ed7a81950a274be17b51322acbd0e834aad2a7d8061a833376377b527dd2bfce30f41e0f6351527a918f3695bb0a62c407679c902"
#guard sign params521 suite521 (seed 66) pk66 (ascii "context") (ascii "message") = sig66
#guard verify params521 suite521 pk66 (ascii "context") (ascii "message") sig66
#guard !verify params521 suite521 pk66 (ascii "context") (ascii "messagf") sig66
#guard !verify params521 suite521 pk66 [] (ascii "message") sig66
#guard verifyDecoded params521 suite521 pk66 (ascii "context") (ascii "message") sig66
#guard verifyBatch params521 suite521 (zeros 32) (ascii "context")
  [⟨pk66, ascii "message", sig66⟩, ⟨pk66, ascii "message", sig66⟩]
#guard !verifyBatch params521 suite521 (zeros 32) (ascii "context")
  [⟨pk66, ascii "message", sig66⟩, ⟨pk66, ascii "messagf", sig66⟩]

end NistP.Exec.Schnorr
