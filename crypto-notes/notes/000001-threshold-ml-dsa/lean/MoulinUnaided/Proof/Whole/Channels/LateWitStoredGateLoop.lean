import Shared.Games.Gadget.SmGadget
import Moulin.Proof.Chain.EndAll
import MoulinUnaided.Proof.Box.AlgRingRoot
import MoulinUnaided.Proof.Box.BaseRows
import MoulinUnaided.Proof.EngineWitness.CopyRound
import MoulinUnaided.Proof.Whole.Channels.LateWitRound
open MoulinUnaided.Box MoulinUnaided.Whole.Pairwise
noncomputable section
namespace Moulin.Proof.Late.Wit
open Classical Finset MoulinUnaided.Join
open Moulin.Engine hiding Fq q
open MoulinUnaided.Engine.Witness MoulinUnaided.Engine.Witness.Walk
open MoulinUnaided.Engine.Witness.Enter (Stop landed tagged sentOf replied crew echoAt Deaf Keeps together_round)
open MoulinUnaided.Whole.DigestLayer (Book)
open MoulinUnaided.Whole.Pairwise.Path (high walk_keyed)
variable {G : MoulinUnaided.Box.Setup} {k : Kit G} {ρ₀ : ℕ} {K : MoulinUnaided.Whole.LatticeCommit.ComKeys (E G)} {dr : MoulinUnaided.Whole.Pairwise.Drawn k.N} {sl : MoulinUnaided.Box.Party G → MoulinUnaided.Box.Party G → MoulinUnaided.Whole.Pairwise.Slot k.N}
  {X : Board k}
  {c : ℕ} {j h : MoulinUnaided.Box.Party G} {cs : List (Common (E G))} {r : MoulinUnaided.Box.Party G → Halt G} {y : MoulinUnaided.Box.Party G → Said k}

def gave (past : MoulinUnaided.Box.Party G → List (Got (E G))) (j : MoulinUnaided.Box.Party G) : Engine.Dealt := (past j)[1]?.elim 0 (·.given)
variable (ρ₀) in
def One (X : Board k) (cs : List (Common (E G))) (σ : MoulinUnaided.Box.Party G → Engine.Points (E G)) : Prop :=
  ∀ i ∈ (task (G := G) ρ₀).old, At X.w .one (task ρ₀, cs.getLast?.toList) i (σ i)
theorem Rest.congr {giv giv'} (B : Rest K dr sl ρ₀ cs giv r y X) (e : ∀ j ∈ (task (G := G) ρ₀).old, giv j = giv' j) :
    Rest K dr sl ρ₀ cs giv' r y X := ⟨B.glob, fun c j hc => e j (seat_old hc) ▸ B.seat c j hc, B.first⟩
end Moulin.Proof.Late.Wit
