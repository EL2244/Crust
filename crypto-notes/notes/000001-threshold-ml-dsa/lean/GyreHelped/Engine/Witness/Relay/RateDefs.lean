import GyreHelped.Engine.Witness.Relay.Defs
import GyreHelped.Witness.Rate.Defs
/-! # The rate of an attempt on a lane of the engine

On uniform tapes, batch 1 of key generation is void or gives a fresh key, and a lane of a signing batch is void or gives an opened
value `D` with fresh hidden values. So an attempt on a lane of the engine passes as often as the key batch is not void (`keyLive`)
times the chance that the lane is live and one attempt of `GyreHelped.attempt` passes after the lane's `D` (`laneRate`). -/
noncomputable section
namespace GyreHelped.Engine.Witness
open Classical Common
open Finset hiding image
open GyreHelped.Witness.Rate (passRate overKeys muAt)
open scoped BigOperators

/-- The tape of one group, in the clear. -/
abbrev GroupTape (κ : ℕ) := Fin (Circuit.size κ) → Fin κ → Fq
/-- The outputs of the circuit of one group on its tape, in the clear, under the matrix `A`. -/
def GroupTape.out {κ : ℕ} (τ : GroupTape κ) (A : Mat) : Circuit.Out κ (Fin κ → Fq) :=
  (Circuit.groups LinearMap.id 1 A fun i => if h : i < Circuit.size κ then τ ⟨i, h⟩ else 0).run.2 0
/-- The chance that batch 1 of key generation is not void, on a uniform tape. -/
def keyLive : ℝ := 𝔼 τ : Key.Tape, if (Key.circuit LinearMap.id (Key.clear τ)).run.2 ≠ none then 1 else 0
/-- The chance that lane `l` of a group of `κ` lanes is live under the matrix `A`, on a uniform tape. -/
def laneLive (κ : ℕ) (A : Mat) (l : Fin κ) : ℝ := 𝔼 τ : GroupTape κ, if (τ.out A).void l = false then 1 else 0
/-- The chance, under a fresh key and on a uniform tape of one group, that lane `l` is live and that one attempt on the message
passes after the lane's `D`. -/
def laneRate (H : Bytes → Out) (E : Rho → Mat) (msg : Bytes) (κ : ℕ) (l : Fin κ) : ℝ :=
  overKeys fun rho s => 𝔼 τ : GroupTape κ, if (τ.out (E rho)).void l = false then
    passRate H (E rho) s (fun c => (τ.out (E rho)).d c l) (muAt H E msg rho s) else 0
end GyreHelped.Engine.Witness
