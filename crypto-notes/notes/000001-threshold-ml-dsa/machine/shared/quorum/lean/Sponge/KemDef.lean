import Kem.Fips203
import Calls.Base
/-! ML-KEM over oracles. SHAKE128 and SHAKE256 are the oracles of the games. H and G (SHA3-256, SHA3-512) are two more oracles: they
stand at points of SHAKE128 with 169 bytes in front, which no other call uses. -/
namespace Threshold.KemO
open Kem

def H (x : Bytes) : Orc Bytes := hash .shake128 (.replicate 168 0 ++ 0 :: x) 32
def G (x : Bytes) : Orc Bytes := hash .shake128 (.replicate 168 0 ++ 1 :: x) 64
def oracles : Hashes Orc := ⟨H, G, hash .shake128, hash .shake256⟩
attribute [local instance] kem
def keyGen : Bytes → Orc (Bytes × Bytes) := On.keyGen oracles
def encaps : Bytes → Bytes → Orc (Bytes × Bytes) := On.encaps oracles
def decaps : Bytes → Bytes → Orc Bytes := On.decaps oracles
end Threshold.KemO
