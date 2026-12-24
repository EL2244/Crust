import MoulinMajority.Witness.OnBytes.HandStep
import MoulinMajority.Witness.PackedOnBytes.ReachZMachine
noncomputable section
namespace MoulinMajority.ByteMove.PkWit.R5
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority MoulinMajority.Witness MoulinMajority.ByteMove.Wit

theorem machs_step_one (tab : Wit.Tab kit) (g : Oracles) (hT : oraTab kit tab = g) (T : Table Tri) (l : Link Tri) (e : ℕ)
    (he : l.runBelow = .inl e) (r : Broadcast Tri) (p : Private Tri) (hn : l.n = 1) (z : GameState Tri) (lo : (Lows kit).σ)
    (nl : List (Sit × PairStreams × PairStreams)) (hnl : VWalk kit tab (z, lo) (stepArcs l) nl (z, lo))
    (hnamed : (fun i => nl.lookup i) = namedOf T l.party) (y : Response Tri) (z' : GameState Tri)
    (hd : (y, z') ∈ (fixed g ((StepCall.reply e r { p with named := namedOf T l.party } 0 0).answer z)).support) :
    (y, (((), z'), lo)) ∈ (fixed tab (Hop.raise (Wit.handler kit (.step l r p) (((), z), lo)))).support := by
  refine hs_step kit tab z z' lo l r p e he (by omega) (by rw [hn]; simp) nl y hnl ?_
  rw [hT, hnamed]
  exact hd
end MoulinMajority.ByteMove.PkWit.R5
