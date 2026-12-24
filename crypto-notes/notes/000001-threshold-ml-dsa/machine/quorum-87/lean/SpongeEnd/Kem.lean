import Sponge.OKemFips203
import Moulin.Kem
import Model.AK.KemA
/-! ML-KEM-1024 with its hash functions as random tables. The adversary holds the tables. -/
namespace Threshold.Moulin.Perm
open Skel E2E E2E.RO Classical
open E2E.AK (OQ OA advOpen)
open Lang (Oracle)

def encAt (O : Oracle) (ek : Bytes) (m : Fin 32 → Fin 256) : Bytes × (Fin 32 → Fin 256) :=
  ((Kem.Ora.encaps O ek (bytesOf m)).2, key32 (Kem.Ora.encaps O ek (bytesOf m)).1)
/-- As mlkem, with the hash functions read from O. -/
noncomputable abbrev mlkemAt (O : Oracle) : Kem1 where
  EK := Bytes
  DK := Bytes
  CT := Bytes
  gen := (Orc.octets 64).map (Kem.Ora.keyGen O)
  ok := Kem.checkKey
  enc ek := (unifT (Fin 32 → Fin 256)).map (encAt O ek)
  dec dk c := key32 (Kem.Ora.decaps O dk c)
  encI := encAt O
  enc_eq _ := rfl
def strings : Nat → List Bytes | 0 => [[]] | n + 1 => (List.range 256).flatMap fun b => (strings n).map (b :: ·)
/-- The first 16 chunks of SHAKE128 and SHAKE256 on strings of fewer than 1,800 bytes, and independent uniform values for them. -/
def points : List XQ :=
  [Dom.shake128, .shake256].flatMap fun d => (List.range 1800).flatMap fun n => (strings n).flatMap fun x => (List.range 16).map (d, x, ·)
noncomputable def tables : Dist Oracle := prodF (fun _ => unifT Y) (fun _ _ => 0) points
abbrev KemAt := (O : Oracle) → Prog (KemQ (mlkemAt O).toKem) (KemA (mlkemAt O).toKem) Bool
abbrev OpenAt := (O : Oracle) → Prog (OQ (mlkemAt O)) (OA (mlkemAt O)) Unit
/-- The means of advKem and advOpen over the tables. -/
noncomputable def advKemAt (k r : Nat) (D : KemAt) : Rat :=
  tables.E fun O => ((D O).out (kemSys (mlkemAt O).toKem k r true)).Pr id - ((D O).out (kemSys (mlkemAt O).toKem k r false)).Pr id
noncomputable def advOpenAt (k r : Nat) (D : OpenAt) : Rat := tables.E fun O => advOpen (mlkemAt O) k r (D O)
/-- But for tables of chance ε, no ciphertext has a chance above γ under a generated key. -/
def SpreadAt (γ ε : Rat) : Prop := 0 ≤ γ ∧
  tables.Pr (fun O => ∃ x c, (mlkemAt O).gen.Supp x ∧ γ < ((mlkemAt O).enc x.1).Pr fun r => decide (r.1 = c)) ≤ ε
end Threshold.Moulin.Perm
