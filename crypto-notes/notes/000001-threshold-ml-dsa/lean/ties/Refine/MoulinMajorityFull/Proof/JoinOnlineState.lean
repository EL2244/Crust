import Refine.MoulinMajorityFull.Proof.JoinOnlineJoin
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Common
variable {G : Setup} (k : Kit G) (X : Tables) (ch : Pick)

def onlineSettled (s : State G) (e : ℕ) (a : OnlineRun G) (pool : ReadyBatch) (ts : List ℕ) (msg : Bytes)
    (Kw : (Ask.spend pool.key pool.A msg).Ans → Broadcast G → (Party G → Vals) → PostCommit G Bool) : State G :=
  let mu := Tables.ev X.ora (digest MoulinMajority.hash (pool.key.pk pool.A) msg)
  let dg : Transcript G := ⟨a.transcript.task, { request := (ts, msg) } :: a.transcript.past⟩
  { onlineState s e a pool ts msg with
    sessions := (pool.key.keyNo, dg, msg, mu) :: s.sessions
    runs := (onlineState s e a pool ts msg).runs.set s.runs.length
      ⟨a.party, dg, a.own, [({ echo := a.transcript.task.parties }, {})], some fun r l => Kw mu r l >>= onlineFin, none⟩
    tags := (a.party, dg, ({} : Message G).entry) :: s.tags }
def onlineOpen (l : Link G) (n : ℕ) (ts : List ℕ) (msg : Bytes) : Link G :=
  { onlineLink l n (List.ofFn (X.fn (.hash (encode [label "sign", l.digest, counted ts, msg])))) ts.length with last := {}, isOpen := true }

theorem online_state {s : OnState G} {c : ℕ} {H : Here G} {keep : OutputShares} {pool : ReadyBatch}
    (hR : EndedL s c H keep (some pool)) {data : Bytes} {ts : List ℕ} {msg : Bytes} (hW : OnlineOk s H pool data ts msg)
    (hbatch : ∃ S key K, H.l.task = .batch S key K) (hold : H.l.party ∈ H.l.task.parties) (f : Feed) :
    ∃ l e a Kw, s.1.1.links[c]? = some l ∧ l.runBelow = .inr e ∧ s.1.2.2.2.runs[e]? = some a ∧ a.party = H.l.party ∧ a.transcript.task = H.l.task ∧
      a.result = some (some pool) ∧
      signingHere H.l.task H.l.party pool ts msg = .ask (.spend pool.key pool.A msg) (fun mu => .send { echo := H.l.task.parties } (Kw mu)) ∧
      (wireAt k X ch (.sign c data) s.1.1 (s.1.2.2, s.2) f).2 =
        (({ s.1.1 with links := s.1.1.links ++ [onlineOpen X l s.1.2.2.2.runs.length ts msg] },
          (s.1.2.2.1, onlineSettled X s.1.2.2.2 e a pool ts msg Kw), s.2), f) := by
  obtain ⟨l, e, a, hl, hS, hSec, hat, ha, hseat, hkeep, htask, hkept, hok, hn, hmk, hbare, htaken, hround⟩ := hR
  obtain ⟨rid, ts', hdec, hrid, hts', rfl, hne, hpw, him, hmet⟩ := hW
  obtain ⟨Kw, hK⟩ := signingHere_head H.l.task H.l.party pool (ts'.tail.map (·.val)) msg
  refine ⟨l, e, a, Kw, hl, hat, ha, hseat, htask, hkept, hK, ?_⟩
  have hcore := coreAt_online X ch e (ts'.tail.map (·.val)) msg s.1.2.2.1 s.1.2.2.2 f a pool ha hkept
    ⟨hne, hpw, him, by rw [htask, hseat]; exact hmet⟩
  have hn' : (onlineState s.1.2.2.2 e a pool (ts'.tail.map (·.val)) msg).runs[s.1.2.2.2.runs.length]? =
      some ⟨a.party, ⟨a.transcript.task, { request := (ts'.tail.map (·.val), msg) } :: a.transcript.past⟩, a.own, [], none, none⟩ := by
    simp [onlineState]
  rw [htask, hseat] at hcore
  rw [settle_online X H.l.task H.l.party pool _ msg _ _ _ hn' Kw hK] at hcore
  have hrid' : rid = l.sid := hrid.trans hS.sid.symm
  rw [wireAt_online, runW_online k X ch c data s.1.1 (s.1.2.2, s.2) f l e rid ts' msg hl hdec hat ⟨hrid', hts'⟩ {} _ hcore,
    online_runW_put_sent]
  dsimp only
  clear hcore hn'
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
    (L := ⟨[], none, [], none, none, false⟩) (onlineLink l s.1.2.2.2.runs.length (List.ofFn (X.fn (Fun.hash (encode [label "sign", l.digest, ts', msg])))) (List.tail ts').length)
      { H with l := { onlineLink H.l 0 (List.ofFn (X.fn (Fun.hash (encode [label "sign", l.digest, ts', msg])))) (List.tail ts').length with isOpen := l.isOpen } } hSame hbare (hSec' _ rfl) hd hw {}
  have hmsgW : ∀ (w : Wires G) (z : GameState G), Msg.runW k X ch ((onlineLink l s.1.2.2.2.runs.length
      (List.ofFn (X.fn (Fun.hash (encode [label "sign", l.digest, ts', msg])))) (List.tail ts').length).message {}) w (z, s.2) f =
      ((some msgw, w), (z, s.2), f) := by
    intro w z
    obtain ⟨a', h1, h2⟩ := Msg.alike_message_sec (k := k) (X := X) (ch := ch) (w := w) (b := (z, s.2)) (f := f)
      (L := ⟨[], none, [], none, none, false⟩) (onlineLink l s.1.2.2.2.runs.length (List.ofFn (X.fn (Fun.hash (encode [label "sign", l.digest, ts', msg])))) (List.tail ts').length)
      { H with l := { onlineLink H.l 0 (List.ofFn (X.fn (Fun.hash (encode [label "sign", l.digest, ts', msg])))) (List.tail ts').length with isOpen := l.isOpen } } hSame hbare (hSec' _ rfl) hd hw {}
    rw [hw2] at h2
    simp only [Prod.mk.injEq, Exit.ok.injEq, Except.ok.injEq] at h2
    rw [← h2.1] at h1
    exact h1
  rw [hmsgW]
  have hin : l.party ∈ l.task.partyList := by rw [show l.task = H.l.task from hS.t, show l.party = H.l.party from hS.party]; exact (Finset.mem_sort _).2 hold
  have old : a.party ∈ H.l.task.parties := hseat ▸ hold
  rw [fields_online _ _ _ _ htr, if_pos old]
  simp only [onlineOpen, onlineSettled, List.length_map, htask]
  rw [List.set_append_right _ _ le_rfl, Nat.sub_self, List.set_cons_zero]
  simp only [onlineLink, onlineState, List.any_cons, List.any_nil, hin, not_true, false_and, decide_false, Bool.or_false,
    Bool.not_false]
  rw [← hts']
end Refine.MoulinMajorityFull
