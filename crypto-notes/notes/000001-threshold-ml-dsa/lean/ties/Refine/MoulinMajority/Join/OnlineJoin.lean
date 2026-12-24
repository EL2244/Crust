import Refine.MoulinMajority.Join.OnlineCore
import Refine.MoulinMajority.Join.OnlineLocal
import Refine.MoulinMajority.Join.SettleLatePass
open MoulinMajority
noncomputable section
namespace Refine.Moulin
open Classical Finset Shared.Games Moulin.Proof Common
variable {G : Setup} (k : Kit G) (X : Tables) (ch : Pick)

theorem online_message_quiet (H : Here G) (b : Message G) (L L' : Line) (m : Bytes) (hs : ¬ H.Sends)
    (he : exec X (H.message b).run L = (.ok (.ok m), L')) : m = [] := by
  have hf : H.l.fields.filter (fun f => decide (H.l.party ∈ f.senders H.l.task)) = [] := by
    rw [List.filter_eq_nil_iff]; intro f hf hd; exact hs ⟨f, hf, by simpa using hd⟩
  unfold Here.message at he
  rw [hf] at he
  simp only [List.mapM_nil] at he
  have h2 : ((Exit.ok (Except.ok ([] : Bytes)), L) : Exit (Except Halt Bytes) × Line) = (Exit.ok (Except.ok m), L') := he
  simp only [Prod.mk.injEq, Exit.ok.injEq, Except.ok.injEq] at h2
  exact h2.1.symm

theorem online_runW_put_sent (l : Link G) (n : ℕ) (bd : Message G) (w : Wires G) (b : GameState G × Safe G × KemState G) (f : Feed) :
    Msg.runW k X ch (l.put n (.sent bd)) w b f =
      Msg.runW k X ch (l.message bd) { w with
        links := w.links.set n { l with
          last := bd
          isOpen := !(l.fields.any fun | .echo w _ to' .. => l.party ∉ to' ∧ (l.task.slots = 0 ∨ w = "locked") | .toCoordinator .. => l.attempts ≠ 0 | _ => false) } } b f := by
  unfold Link.put
  rw [Msg.runW_bind]
  rfl

theorem serve_spend_ev (s : State G) (a : OnlineRun G) (pool : ReadyBatch) (m : Bytes) :
    (Tables.valueOf X.ora (s.serve a (.spend pool.key pool.A m))).1 = Tables.valueOf X.ora (digest MoulinMajority.hash (pool.key.pk pool.A) m) := by
  simp only [State.serve, ev_map']

theorem online_same {l L : Link G} (hS : Same { l with isOpen := true } L) (n n' : ℕ) (dg : Bytes) (tr : ℕ) (htr : tr ≠ 0) :
    Same (onlineLink l n dg tr) { onlineLink L n' dg tr with isOpen := l.isOpen } where
  party := hS.party
  t := hS.t
  parts := hS.parts
  nonce := hS.nonce
  rid := hS.rid
  dg := rfl
  nu := hS.nu
  n := hS.n
  start := hS.n
  attempts := rfl
  live := rfl
  fields := by
    have ht : l.task = L.task := hS.t
    have hn : l.n = L.n := hS.n
    simp only [Link.fields, onlineLink, htr, if_false, Nat.sub_self, ht]
    rfl
  last := hS.last
  audited := hS.audited
  open' := rfl
  side := rfl
  picks := rfl

theorem fields_online (L : Link G) (n : ℕ) (dg : Bytes) (tr : ℕ) (htr : tr ≠ 0) :
    (onlineLink L n dg tr).fields = [.echo "sign" L.task.partyList L.task.partyList] := by
  simp only [Link.fields, onlineLink, htr, if_false, Nat.sub_self]
  rfl

theorem next_ite {α : Type} {P : Next α → Prop} {c : Prop} [Decidable c] {A B : Next α} (ha : c → P A) (hb : ¬ c → P B) :
    P (if c then A else B) := by
  split_ifs with h
  exacts [ha h, hb h]
theorem getD_msg {c : Prop} [Decidable c] {m : Bytes} (h : ¬ c → m = []) : (if c then some m else none).getD [] = m := by
  split_ifs with hc
  · rfl
  · exact (h hc).symm

theorem online_join {s : OnState G} {c : ℕ} {H : Here G} {keep : OutputShares} {pool : ReadyBatch}
    (hR : EndedL s c H keep (some pool)) {data : Bytes} {ts : List ℕ} {msg : Bytes} (hW : OnlineOk s H pool data ts msg)
    (hbatch : ∃ S key K, H.l.task = .batch S key K) (hold : H.l.party ∈ H.l.task.parties) (h : Host) (f : Feed) (hH : HostIs k h H.l.party (s.1.2.2, s.2) f) :
    Agree k onlineOut s.1.1.links.length (fun s' p' => MirrorL k.K s' s.1.1.links.length p' keep (serve keep) onlineFin pure)
      (fun _ _ _ => True) (wireAt k X ch (.sign c data) s.1.1 (s.1.2.2, s.2) f)
      (next X (((onlineRun k.K keep pool data).run H).run) ⟨h, none, none⟩) := by
  obtain ⟨l, e, a, hl, hS, hSec, hat, ha, hseat, hkeep, htask, hkept, hok, hn, hmk, hbare, htaken, hround, hk⟩ := hR
  obtain ⟨sid, ts', hdec, hrid, hts', rfl, hne, hpw, him, hmet⟩ := hW
  obtain ⟨Kw, hK⟩ := signingHere_head H.l.task H.l.party pool (ts'.tail.map (·.val)) msg
  have hcore := coreAt_online X ch e (ts'.tail.map (·.val)) msg s.1.2.2.1 s.1.2.2.2 f a pool ha hkept
    ⟨hne, hpw, him, by rw [htask, hseat]; exact hmet⟩
  have hn' : (onlineState s.1.2.2.2 e a pool (ts'.tail.map (·.val)) msg).runs[s.1.2.2.2.runs.length]? =
      some ⟨a.party, ⟨a.transcript.task, { request := (ts'.tail.map (·.val), msg) } :: a.transcript.past⟩, a.own, [], none, none⟩ := by
    simp [onlineState]
  rw [htask, hseat] at hcore
  rw [settle_online X H.l.task H.l.party pool _ msg _ _ _ hn' Kw hK] at hcore
  have hrid' : sid = l.sid := hrid.trans hS.rid.symm
  rw [wireAt_online, runW_online k X ch c data s.1.1 (s.1.2.2, s.2) f l e sid ts' msg hl hdec hat ⟨hrid', hts'⟩ {} _ hcore,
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
    (L := ⟨h, none, none⟩) (onlineLink l s.1.2.2.2.runs.length (List.ofFn (X.fn (Fun.hash (encode [label "sign", l.digest, ts', msg])))) (List.tail ts').length)
      { H with l := { onlineLink H.l 0 (List.ofFn (X.fn (Fun.hash (encode [label "sign", l.digest, ts', msg])))) (List.tail ts').length with isOpen := l.isOpen } } hSame hbare (hSec' _ rfl) hd hw {}
  have hmsgW : ∀ (w : Wires G) (z : GameState G), Msg.runW k X ch ((onlineLink l s.1.2.2.2.runs.length
      (List.ofFn (X.fn (Fun.hash (encode [label "sign", l.digest, ts', msg])))) (List.tail ts').length).message {}) w (z, s.2) f =
      ((some msgw, w), (z, s.2), f) := by
    intro w z
    obtain ⟨a', h1, h2⟩ := Msg.alike_message_sec (k := k) (X := X) (ch := ch) (w := w) (b := (z, s.2)) (f := f)
      (L := ⟨h, none, none⟩) (onlineLink l s.1.2.2.2.runs.length (List.ofFn (X.fn (Fun.hash (encode [label "sign", l.digest, ts', msg])))) (List.tail ts').length)
      { H with l := { onlineLink H.l 0 (List.ofFn (X.fn (Fun.hash (encode [label "sign", l.digest, ts', msg])))) (List.tail ts').length with isOpen := l.isOpen } } hSame hbare (hSec' _ rfl) hd hw {}
    rw [hw2] at h2
    simp only [Prod.mk.injEq, Exit.ok.injEq, Except.ok.injEq] at h2
    rw [← h2.1] at h1
    exact h1
  rw [hmsgW]
  dsimp only
  have hm : exec X ((({ H with l := (onlineLink H.l 0 (List.ofFn (X.fn (Fun.hash (encode [label "sign", H.l.digest, ts', msg]))))
      (List.tail ts').length) } : Here G).staged ({ echo := H.l.task.parties } : Outgoing G OutputShares).step).message
      (({ echo := H.l.task.parties } : Outgoing G OutputShares).body keep)).run ⟨h, none, none⟩ =
      (.ok (.ok msgw), ⟨h, none, none⟩) := by
    rw [← hdgH]
    exact hw2
  rw [show ((onlineRun k.K keep pool data).run H).run = Run.prog (onlineRun k.K keep pool data) H from rfl,
    online_local X k.K keep pool data H _ sid ts' msg hdec ⟨hrid, hts', hne, hpw, him⟩,
    online_head X k.K keep H.l.task H.l.party pool _ msg s.1.2.2.2 a _ _ Kw hK, serve_spend_ev,
    late_send_next X k.K keep (serve keep) { echo := H.l.task.parties } _ pure _ _ rfl msgw hm]
  refine next_ite (fun hlast => absurd hlast (by
      have hin : H.l.party ∈ H.l.task.partyList := (Finset.mem_sort _).2 hold
      show ¬ lastOf (onlineLink H.l 0 _ (List.tail ts').length) = true
      unfold lastOf
      rw [fields_online H.l 0 _ _ htr]; simp [onlineLink, hin])) (fun hlast => ⟨?_, ⟨_, _⟩, rfl, ?_, ?_⟩)
  · show some msgw = some (Option.getD _ [])
    rw [getD_msg (fun hs => online_message_quiet X _ _ _ _ msgw hs hm)]
  · clear hw2 hmsgW hm hK
    have ht : l.task = H.l.task := hS.t
    have hse : l.party = H.l.party := hS.party
    have hin : l.party ∈ l.task.partyList := by rw [ht, hse]; exact (Finset.mem_sort _).2 hold
    exact ⟨_, s.1.2.2.2.runs.length, _, Kw (Tables.valueOf X.ora (digest MoulinMajority.hash (pool.key.pk pool.A) msg)), false,
      by simp only [joined]; exact List.getElem?_set_self (by simp),
      by exact ⟨hse, ht, hS.parts, hS.nonce, hS.rid, by show List.ofFn _ = List.ofFn _; rw [hdgH], hS.nu, hS.n, hS.n, rfl, rfl,
        by show (onlineLink l 0 [] (List.tail ts').length).fields = (onlineLink H.l 0 [] (List.tail ts').length).fields
           rw [fields_online _ _ _ _ htr, fields_online _ _ _ _ htr, ht],
        rfl, hS.audited,
        by dsimp only; rw [fields_online _ _ _ _ htr]; simp [Here.staged, onlineLink, hin, ← hS.open'], rfl,
        rfl⟩,
      by exact ⟨hSec.sent, hSec.seeds, hSec.seedsIn, hSec.audited, hSec.keys, hSec.runs⟩, by rfl,
      by simp only [joined]; exact List.getElem?_set_self (by simp [onlineState]),
      by exact ⟨hseat, hkeep, htask, ⟨_, rfl, rfl, rfl, rfl, rfl⟩, rfl, hk.1,
        ⟨by show ((⟨a.transcript.task, _ :: a.transcript.past⟩ : Transcript G).reply 1).sid = _; rw [reply_cons_one _ _ hk.2.2.2]; exact hk.2.1,
          hk.2.2.1, by simp⟩⟩, by rfl, by rfl, by rfl, by exact hok,
      by dsimp only; rw [fields_online _ _ _ _ htr]; simp [onlineLink, hin], by exact hn, by exact hmk, by exact hbare,
      by exact htaken, by exact hround, by intro y hy; cases hy⟩
  · exact ⟨hH.seed, hH.hedge, hH.reads⟩
end Refine.Moulin
