import Model.RO.Kem
import Kem.Fips203
import Oracle.OctetsDef
/-! ML-KEM-1024 as the KEM of the model, its advantage for many keys and ciphertexts, and the largest chance of one of its ciphertexts. -/
namespace Threshold.Moulin
open Skel E2E E2E.RO Classical

def key32 (x : Bytes) : Fin 32 → Fin 256 := fun i => Fin.ofNat 256 (x.getD i 0)
def encI (ek : Bytes) (m : Fin 32 → Fin 256) : Bytes × (Fin 32 → Fin 256) :=
  ((Kem.encaps ek (bytesOf m)).2, key32 (Kem.encaps ek (bytesOf m)).1)
noncomputable abbrev mlkem : Kem1 where
  EK := Bytes
  DK := Bytes
  CT := Bytes
  gen := (Orc.octets 64).map Kem.keyGen
  ok := Kem.checkKey
  enc ek := (unifT (Fin 32 → Fin 256)).map (encI ek)
  dec dk c := key32 (Kem.decaps dk c)
  encI := encI
  enc_eq _ := rfl
abbrev KemAdv := Prog (KemQ mlkem.toKem) (KemA mlkem.toKem) Bool
/-- k keys and r ciphertexts for each: true keys, against uniform keys that the receiver reads back. -/
noncomputable def advKem (k r : Nat) (D : KemAdv) : Rat :=
  (D.out (kemSys mlkem.toKem k r true)).Pr id - (D.out (kemSys mlkem.toKem k r false)).Pr id
/-- Under a generated key no ciphertext has a chance above γ. -/
def Spread (γ : Rat) : Prop := ∀ x, mlkem.gen.Supp x → ∀ c, (mlkem.enc x.1).Pr (fun r => decide (r.1 = c)) ≤ γ
end Threshold.Moulin
