import Refine.MoulinMajorityFull.Proof.ClaimKeepsOnlineWire
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Common
variable {G : Setup} (k : Kit G) (X : Tables)

theorem online_wire_refused {s : OnState G} {c : ℕ} {H : Here G} {keep : OutputShares} {pool : ReadyBatch} (hE : EndedL s c H keep (some pool))
    {data rid ts msg : Bytes} (hdec : decodeParts data = some [rid, ts, msg]) (hrid : rid = H.l.sid)
    (hno : ¬ ∃ ts', AttemptsOk pool ts ts') (ch : Pick) (f : Feed) :
    Msg.runW k X ch (act k (.sign c data)) s.1.1 (s.1.2.2, s.2) f = ((none, s.1.1), (s.1.2.2, s.2), f) := by
  obtain ⟨l, e, a, hl, hS, -, hat, ha, -, -, -, hk, -⟩ := hE
  have hrid' : rid = l.sid := hrid.trans hS.sid.symm
  by_cases hc : ts = counted (ts.tail.map (·.val))
  · have hT : ¬ ((ts.tail.map (·.val)) ≠ [] ∧ (ts.tail.map (·.val)).Pairwise (· < ·) ∧
        (∀ τ ∈ ts.tail.map (·.val), pool.image τ ≠ none) ∧
        s.1.2.2.2.attemptsSpent + (if a.transcript.task.IsLeader a.party then (ts.tail.map (·.val)).length else 0) ≤ G.maxAttempts) := fun hT' =>
      hno ⟨ts.tail.map (·.val), hc, rfl, hT'.1, hT'.2.1, hT'.2.2.1⟩
    have hk' : a.result = some (some pool) := by simpa using hk
    have hcore := coreAt_online_refused X ch e (ts.tail.map (·.val)) msg s.1.2.2.1 s.1.2.2.2 f a pool ha hk' hT
    exact runW_online_refused k X ch c data s.1.1 (s.1.2.2, s.2) f l e rid ts msg hl hdec hat ⟨hrid', hc⟩ hcore
  · exact runW_online_wrong k X ch c data s.1.1 (s.1.2.2, s.2) f l e rid ts msg hl hdec hat (fun ⟨_, h⟩ => hc h)
end Refine.MoulinMajorityFull
