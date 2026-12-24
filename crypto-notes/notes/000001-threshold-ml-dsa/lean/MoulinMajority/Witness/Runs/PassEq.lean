import MoulinMajority.Proof.FlowBase
import MoulinMajority.Witness.Runs.Plan
noncomputable section
namespace MoulinMajority.Witness
open Classical Finset Function MoulinMajority Shared.Games Moulin.Proof Common
variable {G : Setup}

def passWorld (w : World G) (I : SessionId G) : World G :=
  if (w.committed.lookup I).isSome then w else { w with committed := w.committed ++ [(I, 0)] }
def passEntry (w : World G) (a : PrepRun G) (κ : PrepResult G) (I : SessionId G) : Entry G :=
  let no := (w.committed.map (·.1)).idxOf I; let o := w.own a
  ⟨a.party, a.transcript.afterCommit, no, (w.committed.take no).countP (·.1.1 matches .keygen _), κ.revealed,
    κ.out a.party o + Pi.single .pad (padOver a.party a.transcript.task.parties o.streams .online) + (w.committed.lookup I).getD 0 a.party⟩

theorem pass_eq {ρ : Task G → Plan} {U : Above G} (aim : Aim G) (T : Table G) (δ : Row → ℕ → Pair) (w : World G)
    (a : PrepRun G) (κ : PrepResult G) {I : SessionId G} (hI : a.transcript.sid = some I) (st : U.σ) :
    (w.commit ((mode' ρ U false aim 0).pinned T δ) a κ).run st =
      PMF.map (fun y => ((y.1, passWorld w I), y.2)) (U.enter (passEntry (passWorld w I) a κ I) st) := by
  simp only [World.commit, hI, Option.elim]
  unfold passWorld
  split
  · simp only [pure_bind, StateT.run_map, Mode.pinned, mode']
    rfl
  · simp only [Mode.pinned, mode', Bool.false_eq_true, false_and, if_false]
    have : ¬ ∃ n ∈ w.index a.transcript, n < 0 := by simp
    rw [if_neg this]
    simp only [map_pure, pure_bind, StateT.run_map]
    rfl
end MoulinMajority.Witness
