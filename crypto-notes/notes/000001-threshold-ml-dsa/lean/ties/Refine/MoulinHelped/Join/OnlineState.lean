import Refine.MoulinHelped.Join.OnlineJoin
open MoulinHelped
noncomputable section
namespace Refine.Helped
open Classical Finset Shared.Games Moulin.Proof Common
variable {G : Setup} (k : Kit G) (X : Tables) (ch : Pick)

theorem online_state {s : OnState G} {c : ℕ} {H : Here G} {keep : OutputShares} {pool : ReadyBatch}
    (hR : EndedL s c H keep (some pool)) {data : Bytes} {ts : List ℕ} {msg : Bytes} (hW : OnlineOk s H pool data ts msg 2)
    (_hbatch : ∃ S key K, H.l.task = .batch S key K) (hold : H.l.party ∈ H.l.task.parties) (f : Feed) :
    ∃ l e a Kw, s.1.1.links[c]? = some l ∧ l.runBelow = .inr e ∧ s.1.2.2.2.runs[e]? = some a ∧ a.party = H.l.party ∧ a.transcript.task = H.l.task ∧
      a.result = some (some pool) ∧
      signingHere H.l.task H.l.party pool ts msg = .ask (.spend pool.key pool.A msg) (fun mu => .send { echo := H.l.task.parties } (Kw mu)) ∧
      (wireAt k X ch (.sign c data) s.1.1 (s.1.2.2, s.2) f).2 =
        (({ s.1.1 with links := s.1.1.links ++ [onlineOpen X l s.1.2.2.2.runs.length ts msg] },
          (s.1.2.2.1, onlineSettled X s.1.2.2.2 e a pool ts msg Kw), s.2), f) := by
  obtain ⟨l, e, a, hl, hS, hSec, hat, ha, hseat, -, htask, hkept, hok, hn, -⟩ := hR
  obtain ⟨Kw, hK⟩ := signingHere_head H.l.task H.l.party pool ts msg
  obtain ⟨m, -, -, h3⟩ := online_both k X ch hl hS hSec hat ha hseat htask hkept hok hn hW hold hK f ⟨⟨0, 0, 0⟩, none, none⟩
  exact ⟨l, e, a, Kw, hl, hat, ha, hseat, htask, hkept, hK, by rw [h3]⟩
end Refine.Helped
