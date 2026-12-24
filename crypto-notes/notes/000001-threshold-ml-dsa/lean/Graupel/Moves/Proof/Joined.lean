import Graupel.Moves.Proof.CountFront
import Graupel.Moves.Proof.CountHint
import Graupel.Moves.Proof.GateTop
import Graupel.Moves.Proof.JoinAll
import Graupel.Moves.Proof.NatCount
import Graupel.Moves.Proof.NatSeals
import Graupel.Moves.Proof.NatToss
import Graupel.Moves.Proof.NumTop
import Graupel.Moves.Proof.OuterTop
import Graupel.Moves.Proof.PadHop
import Graupel.Moves.Proof.SumTop
import Graupel.Moves.Proof.UntilRun
import Graupel.Moves.Proof.WaitAll
/-! # Across resharing under adaptive corruption: the hops below the simulation, joined -/
namespace Graupel.Reshare.Moves
attribute [local irreducible] Outer Played Until Rarely Sound Mirrors Later Cleared Fronted Imitated Sums.Paid Hinted Wide.Gated Wide.Seals
  Wide.Waits Wide.Tosses Wide.Padding Wide.Joins Sums.Smudged
theorem hops_of (r : Rarely) (s : Sound) (m : Mirrors) : Hops where
  outer := Outside.outer
  played := Moves.played
  «until» := until_hop
  rarely := r
  sound := s
  mirrors := m
  later := Outside.later
  cleared := Outside.cleared
  fronted := Moves.fronted
  imitated := Moves.imitated
  paid := Sums.paid
  hinted := Moves.hinted
  gated := Wide.gates
  seals := Wide.seals_late
  waits := Wide.waits
  tosses := Wide.tosses
  pads := Wide.padding
  joins := Wide.joins
  smudged := Sums.smudged
end Graupel.Reshare.Moves
