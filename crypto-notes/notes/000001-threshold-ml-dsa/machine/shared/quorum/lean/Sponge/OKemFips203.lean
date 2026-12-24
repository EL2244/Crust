import Sponge.KemDef
import Lang.Trace
/-! ML-KEM under an oracle function. -/
namespace Threshold.Kem.Ora
variable (O : Lang.Oracle)

/-- The oracle and the point for the sponge with this rate and suffix. -/
def spot (rate d : Nat) (M : Bytes) : Dom × Bytes :=
  if rate = 168 then (.shake128, M) else if d = 31 then (.shake256, M) else (.shake128, .replicate 168 0 ++ (if rate = 72 then 1 else 0) :: M)
def sha (rate d n : Nat) (M : Bytes) : Bytes := Lang.stream O (spot rate d M).1 (spot rate d M).2 n
def hashes : Hashes Id := ⟨sha O 136 0x06 32, sha O 72 0x06 64, fun x n => sha O 168 0x1F n x, fun x n => sha O 136 0x1F n x⟩
attribute [local instance] kem
def keyGen : Bytes → Bytes × Bytes := On.keyGen (hashes O)
def encaps : Bytes → Bytes → Bytes × Bytes := On.encaps (hashes O)
def decaps : Bytes → Bytes → Bytes := On.decaps (hashes O)
end Threshold.Kem.Ora
