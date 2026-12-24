import Refine.MoulinMajorityFull.Proof.LinkRunning
import Refine.MoulinMajorityFull.Proof.OnlineRunLaws
noncomputable section
namespace Refine.MoulinMajorityFull.Online
open Classical Aeneas Aeneas.Std Result moulin_majority_full Shared.Games Moulin.Proof MoulinMajority
variable [X : MoulinMajority.Rust.Ext] {G : Setup}

def takenOf (ts : List ℕ) (u : OnlineU) : List ℕ :=
  let live := ts.filter fun τ => (u.1 τ).map (·.c) ≠ none
  live.filter fun τ => (u.2.2 (live.idxOf τ)).1 = 1

def PartyAt (H0 : Here G) (ts : List ℕ) (k : ℕ) (u : OnlineU) (x : link.Link) (H : Here G) : Prop :=
  LinkRel .committed x H ∧ H.l.task = H0.l.task ∧ H.l.party = H0.l.party ∧ H.l.start = H0.l.start ∧ H.l.attempts = H0.l.attempts ∧
    H.l.n = H0.l.start + k ∧ H.l.runBelow = .inr 0 ∧ H.bare = false ∧ H.keys = H0.keys ∧ H.runs = H0.runs ∧ H.seeds = H0.seeds ∧
    (4 ≤ k → H.l.live = (ts.filter fun τ => (u.1 τ).map (·.c) ≠ none).length) ∧
    (k = 5 → H.l.taken = (takenOf ts u).length)

end Refine.MoulinMajorityFull.Online
