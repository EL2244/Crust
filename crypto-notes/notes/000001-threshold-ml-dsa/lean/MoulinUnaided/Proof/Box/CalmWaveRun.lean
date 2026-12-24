import MoulinUnaided.Proof.Box.CalmWaveStep
import MoulinUnaided.Proof.Box.WitWave
open Moulin Moulin.Proof
noncomputable section
namespace MoulinUnaided.Box.Calm
open Classical Finset Function Shared.Games Common MoulinUnaided.Box.Wit
open Shared.Gauss (Chal)
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {O : Table} {h : Party G} {P : Finset (Party G)}
  {d : Auth Fp} {dw : Tn → Fin 768 → Fp}

structure Summed (P : Finset (Party G)) (row : Proof.Row) (d : KeyVec Fp) (dw : Fin 768 → Fp) (t : Party G → Ready)
    (ks : Party G → Vec 5 Fq) (pick : (Fin 256 → F) → Option Chal) (W : Fin 256 → F) (gv : F) (z : Vec 5 Fp) : Prop where
  two : ∀ g, W g = ∑ j ∈ P, (digitLine ((t j).rows.digit g) dw g).sent (Least P j)
  three : ∀ ch, pick W = some ch → gv = ∑ j ∈ P, (testLine (t j).rows.test row ch d).sent (Least P j)
  five : ∀ ch, pick W = some ch → z = ∑ j ∈ P, (answered (t j).y1 (ks j) ch +
    coverOn (fun g => ((t j).rows.cover g).unmasked) (∑ l ∈ P, fourth row (gating row d dw W (t l) ch) gv))
def pickOn (O : Table) (row : Proof.Row) (A : Mat) (mu : Bytes) (tie : TestMask → Fp) (W : Fin 256 → F) : Option Chal :=
  (O.pick row A mu (wTilde row A tie W)).map (·.c)
end MoulinUnaided.Box.Calm
