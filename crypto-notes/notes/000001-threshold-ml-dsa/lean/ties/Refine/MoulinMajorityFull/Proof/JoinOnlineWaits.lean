import Refine.MoulinMajorityFull.Proof.JoinOnlineJoin
import Refine.MoulinMajorityFull.Proof.JoinPlanBase
import Refine.MoulinMajorityFull.Proof.QuorumLoops
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Common
variable {G : Setup} (k : Kit G) (X : Tables) (ch : Pick)
include ch

theorem online_waits (ok : G.Ok) {s : OnState G} {c : ℕ} {H : Here G} {keep : OutputShares} {pool : ReadyBatch}
    (hR : EndedL s c H keep (some pool)) {data : Bytes} {ts : List ℕ} {msg : Bytes} (hW : OnlineOk s H pool data ts msg)
    (hbatch : ∃ S key K, H.l.task = .batch S key K) (hold : H.l.party ∈ H.l.task.parties) (d : Duty G) (h : Host) (f : Feed) :
    ∃ m k', next X (((onlineRun k.K d keep pool data).run H).run) ⟨[], some h, [], none, none, false⟩ =
      .wait (some m) k' ⟨[], some h, [], none, none, false⟩ ∧ m.length ≤ 8192 := by
  obtain ⟨l, e, a, hl, hS, hSec, hat, ha, hseat, hkeep, htask, hkept, hok, hn, hmk, hbare, htaken, hround⟩ := hR
  obtain ⟨rid, ts', hdec, hrid, hts', rfl, hne, hpw, him, hmet⟩ := hW
  obtain ⟨Kw, hK⟩ := signingHere_head H.l.task H.l.party pool (ts'.tail.map (·.val)) msg
  have htr : (List.tail ts').length ≠ 0 := by
    intro h0; apply hne; rw [List.length_eq_zero_iff] at h0; rw [h0]; rfl
  have hdgH : l.digest = H.l.digest := hS.dg
  have hSame := online_same hS s.1.2.2.2.runs.length 0 (List.ofFn (X.fn (Fun.hash (encode [label "sign", l.digest, ts', msg]))))
    (List.tail ts').length htr
  have hSec' : ∀ z : Safe G × KemState G, z.1 = s.2.1 → Secrets z.1
      (onlineLink l s.1.2.2.2.runs.length (List.ofFn (X.fn (Fun.hash (encode [label "sign", l.digest, ts', msg]))))
          (List.tail ts').length)
      { H with l := { onlineLink H.l 0 (List.ofFn (X.fn (Fun.hash (encode [label "sign", l.digest, ts', msg])))) (List.tail ts').length with isOpen := l.isOpen } } := by
    intro z hz; rw [hz]
    exact ⟨hSec.sent, hSec.seeds, hSec.seedsIn, hSec.audited, hSec.keys, hSec.runs⟩
  have hd : Disjoint l.task.parties l.task.receivers := by
    obtain ⟨S, key, K, hK'⟩ := hbatch
    rw [show l.task = H.l.task from hS.t, hK']
    exact Finset.disjoint_empty_right _
  have hw : (List.tail ts').length ≠ 0 → ¬ (l.task matches .keygen _) ∨ 1 ≤ l.n := fun _ => Or.inr (by omega)
  obtain ⟨msgw, -, hw2⟩ := Msg.alike_message_sec (k := k) (X := X) (ch := ch) (w := s.1.1) (b := (s.1.2.2, s.2)) (f := f)
    (L := ⟨[], some h, [], none, none, false⟩) (onlineLink l s.1.2.2.2.runs.length (List.ofFn (X.fn (Fun.hash (encode [label "sign", l.digest, ts', msg])))) (List.tail ts').length)
      { H with l := { onlineLink H.l 0 (List.ofFn (X.fn (Fun.hash (encode [label "sign", l.digest, ts', msg])))) (List.tail ts').length with isOpen := l.isOpen } } hSame hbare (hSec' _ rfl) hd hw {}
  have hm : exec X ((({ H with l := (onlineLink H.l 0 (List.ofFn (X.fn (Fun.hash (encode [label "sign", H.l.digest, ts', msg]))))
      (List.tail ts').length) } : Here G).staged ({ echo := H.l.task.parties } : Outgoing G OutputShares).step).message
      (({ echo := H.l.task.parties } : Outgoing G OutputShares).body keep)).run ⟨[], some h, [], none, none, false⟩ =
      (.ok (.ok msgw), ⟨[], some h, [], none, none, false⟩) := by
    rw [← hdgH]
    exact hw2
  rw [show ((onlineRun k.K d keep pool data).run H).run = Run.prog (onlineRun k.K d keep pool data) H from rfl,
    online_local X k.K d keep pool data H _ rid ts' msg hdec ⟨hrid, hts'⟩,
    online_head X k.K d keep H.l.task H.l.party pool _ msg s.1.2.2.2 a _ _ Kw hK, serve_spend_ev,
    late_send_next X k.K keep (serve d keep) { echo := H.l.task.parties } _ pure _ _ rfl msgw hm]
  have hin : H.l.party ∈ H.l.task.partyList := (Finset.mem_sort _).2 hold
  rw [if_neg (by
      show ¬ (onlineLink H.l 0 _ _).fields.any _ = true
      rw [fields_online _ _ _ _ (by exact htr)]; simp [Here.staged, onlineLink, hin]),
    if_pos ⟨.echo "sign" H.l.task.partyList H.l.task.partyList, by
      show _ ∈ (onlineLink H.l 0 _ _).fields
      rw [fields_online _ _ _ _ (by exact htr)]; exact List.mem_singleton_self _, hin⟩]
  refine ⟨_, _, rfl, ?_⟩
  obtain ⟨m, he, -, len⟩ := Send.message_ends (X := X) (H := ({ H with l := (onlineLink H.l 0
    (List.ofFn (X.fn (Fun.hash (encode [label "sign", H.l.digest, ts', msg])))) (List.tail ts').length) } : Here G).staged .other)
    {} hbare (fun z => absurd z htr)
  obtain rfl : m = msgw := Except.ok.inj (Exit.ok.inj (Prod.mk.inj ((he _).1.symm.trans hm)).1)
  have e := len _ (fields_online _ _ _ _ (by exact htr)) hin
  have all := allParties_length_le ok (hS.t ▸ hok : H.l.task.Ok)
  have : (H.l.task.partyList.erase H.l.party).length ≤ 256 := List.length_erase_le.trans (le_trans (by simp [allParties]) all)
  simp only [Field.entry, Field.targets, ite_self, List.append_nil, show Form.size [] = 0 from rfl] at e
  exact e.trans_le (by show 0 + 32 * (H.l.task.partyList.erase H.l.party).length ≤ _; omega)
end Refine.MoulinMajorityFull
