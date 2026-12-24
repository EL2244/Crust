import MoulinHelped.Witness.OnBytes.HandWalk
import MoulinHelped.Witness.PackedOnBytes.ReachZPlan
open Common.Hop
noncomputable section
namespace MoulinHelped.ByteMove.PkWit.R5
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped MoulinHelped.Witness MoulinHelped.ByteMove.Wit
open MoulinHelped.Approvals (Does)
variable (tab : Wit.Tab kit) (g : Oracles) (hT : oraTab kit tab = g)
include hT

theorem machs_start (j : Sit) (t : Task Tri) (z : GameState Tri) (lo : (Lows kit).σ) (y : Response Tri) (z' : GameState Tri)
    (hd : Does g (.start j t) z y z') :
    (y, (((), z'), lo)) ∈ (fixed tab (raise (Wit.handler kit (.start j t) (((), z), lo)))).support := by
  apply handler_of_vwalk
  refine vwalk_ask kit tab (r := y) (st' := (z', lo)) ?_ (vwalk_ret kit tab _ _)
  apply lowH_bare_point
  rw [hT]
  exact hd

theorem machs_wave (e : ℕ) (ts : List ℕ) (msg : Bytes) (z : GameState Tri) (lo : (Lows kit).σ) (y : Response Tri) (z' : GameState Tri)
    (hd : Does g (.online (.sign e ts msg)) z y z') :
    (y, (((), z'), lo)) ∈ (fixed tab (raise (Wit.handler kit (.sign e ts msg) (((), z), lo)))).support := by
  apply handler_of_vwalk
  refine vwalk_ask kit tab (r := y) (st' := (z', lo)) ?_ (vwalk_ret kit tab _ _)
  apply lowH_bare_point
  rw [hT]
  exact hd

theorem machs_next (l : Link Tri) (e : ℕ) (he : l.runBelow = .inr e) (hs : l.fast = false) (r : Broadcast Tri) (p : Private Tri) (z : GameState Tri)
    (lo : (Lows kit).σ) (y : Response Tri) (z' : GameState Tri) (hd : (y, z') ∈ (fixed g ((StepCall.next e r p).answer z)).support) :
    (y, (((), z'), lo)) ∈ (fixed tab (raise (Wit.handler kit (.step l r p) (((), z), lo)))).support := by
  apply handler_of_vwalk
  obtain ⟨seat, t, parts, at', first, keys, nonce, rid, dg, nu, seeds, sent, runs, apart, n, start, tries, live, taken, last,
    audited, open', picks, short⟩ := l
  dsimp only at he hs
  subst he hs
  refine vwalk_ask kit tab (r := y) (st' := (z', lo)) ?_ (vwalk_ret kit tab _ _)
  apply lowH_bare_point
  rw [hT]
  exact hd
end MoulinHelped.ByteMove.PkWit.R5
