import Sponge.OKemFips203
import Kem.Facts
/-! ML-KEM under an oracle function, on arrays. -/
namespace Threshold.Kem.Ora
open KemArrays
open Sig.Encode (simpleBitPack simpleBitUnpack)
attribute [local instance] kem
variable (O : Lang.Oracle)

def H : Bytes → Bytes := sha O 136 0x06 32
def G : Bytes → Bytes := sha O 72 0x06 64
def J : Bytes → Bytes := sha O 136 0x1F 32
def PRF (s : Bytes) (b : Nat) : Bytes := sha O 136 0x1F 128 (s ++ [b])
def XOF : Bytes → Bytes := sha O 168 0x1F 840
def sampleNTT (seed : Bytes) : Poly :=
  poly ((((List.range 560).map (simpleBitUnpack 12 (XOF O seed))).filter (· < q)).getD · 0)
def noise (s : Bytes) (b : Nat) : Poly := poly fun j =>
  let x := simpleBitUnpack 4 (PRF O s b) j
  x % 2 + x / 2 % 2 + (q - 1) * (x / 4 % 2 + x / 8)
def matrix (ρ : Bytes) (i j : Nat) : Poly := sampleNTT O (ρ ++ [j, i])
def encrypt (ek m r : Bytes) : Bytes :=
  let y := fun i => ntt (noise O r i)
  cat (fun i => compress 11 (add (nttInv (dot (matrix O (ek.drop 1536) · i) y)) (noise O r (4 + i)))) ++
    compress 5 (add (add (nttInv (dot (fun i => decode (ek.drop (384 * i))) y)) (noise O r 8)) (decompress 1 m))

theorem samples : Samples (hashes O) (sampleNTT O) (noise O) where
  sample x := sample_eq _ x rfl (Lang.length_stream ..) (Lang.stream_lt _ _ _ _)
  noise _ _ := cbd_eq _
theorem encrypt_eq (ek m r : Bytes) : On.encrypt (hashes O) ek m r = encrypt O ek m r := KemArrays.encrypt_eq arrays_fit (samples O) ek m r
theorem keyGen_eq (seed : Bytes) : keyGen O seed =
    let g := G O (seed.take 32 ++ [4])
    let s := fun i => ntt (noise O (g.drop 32) i)
    let ek := cat (fun i => encode (add (dot (matrix O (g.take 32) i) s) (ntt (noise O (g.drop 32) (4 + i))))) ++ g.take 32
    (ek, cat (fun i => encode (s i)) ++ ek ++ H O ek ++ seed.drop 32) := KemArrays.keyGen_eq arrays_fit (samples O) rfl rfl seed
theorem encaps_eq (ek m : Bytes) : encaps O ek m =
    let g := G O (m ++ H O ek)
    (g.take 32, encrypt O ek m (g.drop 32)) := by
  simp only [encaps, On.encaps, bind, pure, encrypt_eq]; rfl
theorem decaps_parts (dk c : Bytes) : decaps O dk c =
    let m := decrypt dk c
    let g := G O (m ++ (dk.drop 3104).take 32)
    if encrypt O ((dk.drop 1536).take 1568) m (g.drop 32) = c then g.take 32 else J O (dk.drop 3136 ++ c) := by
  simp only [decaps, On.decaps, bind, pure, encrypt_eq]; rfl
end Threshold.Kem.Ora
