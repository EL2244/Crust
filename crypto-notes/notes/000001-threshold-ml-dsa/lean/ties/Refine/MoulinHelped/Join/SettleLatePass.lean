import Refine.MoulinHelped.Join.MsgKeys
import Refine.MoulinHelped.Join.SettleHelp
import Refine.MoulinHelped.Join.SettleLocal
import Refine.MoulinHelped.Join.SettlePost
import Refine.MoulinHelped.Join.SettleReply
import MoulinHelped.Proof.DepositPad.Top
open Rust MoulinMajority MoulinHelped MoulinHelped.DepositPad
noncomputable section
namespace Refine.Helped
open Classical Finset Shared.Games Moulin.Proof Common
variable {G : Setup} {β : Type} (k : Kit G) (X : Tables) (ch : Pick)

theorem lateHead_runs {γ : Type} (a : OnlineRun G) (F : PostCommit G γ) (s : State G) : (lateHead X a F s).2.runs = s.runs := by
  induction F generalizing s with
  | done b => rfl
  | fail => rfl
  | send m k' _ => rfl
  | ask x k' ih => exact (ih _ _).trans (serve_runs X s a x)

theorem lands_head {q n} (a : OnlineRun G) (F : PostCommit G (Option ReadyBatch)) (s : State G) (h : Lands q n F) : Lands q n (lateHead X a F s).1 := by
  induction F generalizing s with
  | ask x k' ih => exact ih _ _ (h _)
  | _ => exact h
theorem loads_head {t tr n m} (a : OnlineRun G) (F : PostCommit G (Option ReadyBatch)) (s : State G) (h : Loads t tr n m F) : Loads t tr n m (lateHead X a F s).1 := by
  induction F generalizing s with
  | ask x k' ih => exact ih _ _ (h _)
  | _ => exact h
/-- The one field after reply 19 of a batch. -/
theorem Landed.fields {H : Here G} (h : Landed H) {l : Link G} (hS : l.fields = H.l.fields) : l.fields = [.sum (H.l.task.partyList.filter (· ∉ H.l.task.signers))
    [(false, 512 + 2788 * H.l.task.attempts), (true, (8 + 8 * #H.l.task.signers) * H.l.task.attempts)]] ∧ H.l.task.receivers = ∅ := by
  obtain ⟨⟨h0, ht, -⟩, hn, hk⟩ := h
  rw [hS, Link.fields, if_pos h0, hn]
  rcases e : H.l.task with _ | ⟨S, key, K, _ | k, w, T⟩ | _ <;> rw [e] at ht hk <;> first | exact absurd rfl ht | cases hk | skip
  exact ⟨rfl, rfl⟩
theorem Landed.message {H : Here G} (h : Landed H) (hj : H.l.party ∉ H.l.task.signers) (v : Vals) : H.message { sum := v } =
    pure (MoulinHelped.pack [(false, 512 + 2788 * H.l.task.attempts), (true, (8 + 8 * #H.l.task.signers) * H.l.task.attempts)] v) := by
  obtain ⟨e, nw⟩ := h.fields rfl
  have m : H.l.party ∈ H.l.task.partyList.filter (· ∉ H.l.task.signers) := List.mem_filter.2 ⟨(Finset.mem_sort _).2 h.1.2.2, by simpa using hj⟩
  unfold Here.message
  rw [e, List.filter_cons_of_pos (by simpa [Field.senders] using m)]
  simp [Here.entry, nw]

theorem same_end {l1 : Link G} {H : Here G} (hS : Same l1 H.l) (r : Broadcast G) (live' : ℕ) (hlv : live' = l1.live)
    (hopen : l1.isOpen = true) :
    Same { l1 with live := live', taken := (fit G.point l1.task.parties l1.task.f r.list).elim 0 fun y =>
      (List.range live').countP fun n => (y 0 n).1 = 1, isOpen := true } (lateMid r H).l := by
  subst hlv
  refine ⟨hS.party, hS.t, hS.parts, hS.nonce, hS.rid, hS.dg, hS.nu, hS.n, hS.start, hS.attempts, hS.live, ?_, hS.last,
    hS.audited, hopen.symm.trans hS.open', hS.side, hS.picks, hS.short⟩
  unfold Link.fields
  simp only [lateMid]
  rw [hS.attempts, hS.t, hS.n, hS.live, hS.start, hS.short]
  rfl

/-- A reply adds to the past of a late run, whose first reply then stays. -/
theorem reply_cons_one (d : Transcript G) (r : Broadcast G) (h : d.past ≠ []) :
    (⟨d.task, r :: d.past⟩ : Transcript G).reply 1 = d.reply 1 := by
  unfold Transcript.reply
  simp only [List.reverse_cons, Nat.sub_self]
  rw [List.getD_append _ _ _ _ (by simpa using List.length_pos_iff.2 h)]

theorem ended_of {c e : ℕ} {l1 : Link G} {H : Here G} {keep : OutputShares} (r : Broadcast G) (w : Wires G) (hc : c < w.links.length)
    (live' : ℕ) (hlv : live' = l1.live) (pk : Bytes) (hpk : pk = l1.picks) (sN : State G) (ar1 : OnlineRun G) (x0 : Option ReadyBatch) (B : Message G)
    (hr : sN.runs[e]? = some (ar1.ready x0)) (b2 : Safe G × KemState G) (w0 : World G)
    (hS : Same l1 H.l) (hSec : Secrets b2.1 l1 H) (he : l1.runBelow = .inr e) (hseat : ar1.party = H.l.party)
    (hkeep : ar1.own.2 = keep) (htask : ar1.transcript.task = H.l.task) (hOk : l1.task.Ok) (hn3 : 3 ≤ l1.n)
    (hn24 : l1.task matches .keygen _ → 24 ≤ l1.n) (hbare : H.bare = false) (hk0 : H.l.task.slots = 0)
    (hseedlen : l1.n = 2 → l1.party ∈ l1.task.rounders → l1.task.candidates ≤ l1.seeds.length) (hopen : l1.isOpen = true)
    (hrid : (ar1.transcript.reply 1).sid = fix 64 H.l.sid ∧ H.l.sid.length = 64 ∧ ar1.transcript.past ≠ [])
    (howe : ∀ p, x0 = some p → Masks l1.masked (some p) ∧ l1.owed = owedOf X (lateMid r H) p.maskedKey) :
    EndedL (joined ({ w with links := w.links.set c { { l1 with picks := pk, live := live', taken := (fit G.point l1.task.parties l1.task.f r.list).elim 0 fun y => (List.range live').countP fun n => (y 0 n).1 = 1 } with last := B, isOpen := false } }, (w0, sN), b2)) c
      (lateMid r H) (readied X (lateMid r H) keep x0) x0 := by
  subst hlv hpk
  unfold EndedL joined
  refine ⟨{ { l1 with live := l1.live, taken := (fit G.point l1.task.parties l1.task.f r.list).elim 0 fun y => (List.range l1.live).countP fun n => (y 0 n).1 = 1 } with last := B, isOpen := false }, e, ar1.ready x0,
    ?_, ?_, ?_, he, hr, hseat, ?_, htask, by cases x0 <;> rfl, hOk, ?_, ?_, hbare, ?_, ?_, ⟨(by first | exact hk0 | simpa [lateMid] using hk0), hrid⟩⟩
  · exact List.getElem?_set_self hc
  · exact { same_end hS r l1.live rfl hopen with last := rfl }
  · exact hSec.of_eq rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  · rcases x0 with _ | p
    · exact hkeep
    · refine ⟨(howe p rfl).1, keep, ?_, ?_⟩
      · show _ = ready l1.task l1.party p keep
        rw [hS.t, hS.party, ← hkeep, ← hseat, ← htask]; rfl
      · show repaid H.l.task H.l.party p keep _ = repaid l1.task l1.party p keep l1.owed
        rw [hS.t, hS.party, (howe p rfl).2]
  · show 2 ≤ l1.n; omega
  · intro h; have := hn24 h; show 23 ≤ l1.n; omega
  · show _ = (fit G.point H.l.task.parties H.l.task.f r.list).elim 0 fun y => (List.range H.l.live).countP fun n => (y 0 n).1 = 1
    rw [hS.t, hS.live]
  · exact hseedlen

theorem liveOf_step (st : Step) (l1 : Link G) (H : Here G) (hS : Same l1 H.l) :
    (match some st with | some (Step.testValue y) => (List.range 32).countP (y · ≠ none) | _ => l1.live) =
      (H.staged st).l.live := by
  cases st <;> simp [Here.staged, hS.live]

theorem staged_picks (H : Here G) (st : Step) :
    (H.staged st).l.picks = match st with | .testValue y => Here.picksOf y | _ => [] := by
  cases st <;> rfl

theorem same_send {l1 : Link G} {H : Here G} (hS : Same l1 H.l) (r : Broadcast G) (st : Step) (H3 : Here G)
    (hH3 : H3 = Here.staged (lateMid r H) st) :
    Same { l1 with picks := H3.l.picks, live := H3.l.live, taken := (fit G.point l1.task.parties l1.task.f r.list).elim 0 fun y => (List.range H3.l.live).countP fun n => (y 0 n).1 = 1 } H3.l := by
  subst hH3
  have ht : (Here.staged (lateMid r H) st).l.taken = (fit G.point l1.task.parties l1.task.f r.list).elim 0 fun y => (List.range (Here.staged (lateMid r H) st).l.live).countP fun n => (y 0 n).1 = 1 := by
    cases st <;> simp [Here.staged, lateMid, hS.t]
  refine ⟨hS.party, hS.t, hS.parts, hS.nonce, hS.rid, hS.dg, hS.nu, hS.n, hS.start, hS.attempts, rfl, ?_, hS.last, hS.audited,
    hS.open', hS.side, rfl, hS.short⟩
  unfold Link.fields
  rw [ht]
  simp only [Here.staged, lateMid]
  rw [hS.attempts, hS.t, hS.n, hS.start, hS.short]
  rfl

theorem hostIs_keep {h : Host} {j : Party G} {b b' : GameState G × Safe G × KemState G} {f : Feed} {L L' : Line}
    (hH : HostIs k h j b f) (hLh : L.host = h) (hk : L'.host = L.host) (hring : b'.2.2.1 = b.2.2.1)
    (hsafe : b'.2.1.hedge = b.2.1.hedge) : HostIs k L'.host j b' f := by
  rw [hk, hLh]
  exact ⟨by rw [hring]; exact hH.seed, by rw [hsafe]; exact hH.hedge, hH.reads⟩

theorem late_pass (_hX : Fits k X) (c e : ℕ) (l1 : Link G) (x : Cut G) (r : Broadcast G) (bad : Finset (Party G)) (w1 : Wires G)
    (b1 : GameState G × Safe G × KemState G) (f : Feed) (he : l1.runBelow = .inr e) (ar : OnlineRun G) (ha : b1.1.2.runs[e]? = some ar)
    {γ : Type} (F : PostCommit G γ) (fin : γ → PostCommit G (Option ReadyBatch))
    (hq : ar.heard r ⟨fun _ => none, l1.received x, bad⟩ = some (.inr (F >>= fin)))
    (H : Here G) (L : Line) (h : Host) (hLp : L.past = []) (hLh : L.host = h) (hLs : L.stopped = false) (keep : OutputShares)
    (rest : Last γ → Run G β) (out : β → Option Bytes) (hL : EndsL out keep fin rest) (hkeep : ar.own.2 = keep)
    (hseat : ar.party = H.l.party) (htask : ar.transcript.task = H.l.task) (hS : Same l1 H.l) (hSec : Secrets b1.2.1 l1 H) (hOk : l1.task.Ok)
    (hn3 : 3 ≤ l1.n) (hn24 : l1.task matches .keygen _ → 24 ≤ l1.n) (hbare : H.bare = false) (htaken : l1.taken = H.l.taken)
    (hseedlen : l1.n = 2 → l1.party ∈ l1.task.rounders → l1.task.candidates ≤ l1.seeds.length)
    (hlive : ∀ y, (ar.log.head?.elim .other (·.1.step)) = .testValue y → l1.live = (List.range 32).countP (y · ≠ none))
    (hpicks : H.l.picks = match ar.log.head?.elim .other (·.1.step) with | .testValue y => Here.picksOf y | _ => [])
    (hk0 : H.l.task.slots = 0) (hH : HostIs k h H.l.party b1 f) (hc : c < w1.links.length) (hopen : l1.isOpen = true)
    (hrid : (ar.transcript.reply 1).sid = fix 64 H.l.sid ∧ H.l.sid.length = 64 ∧ ar.transcript.past ≠ []) (hlong : H.l.fast = false)
    (hland : Lands (l1.attempts = 0 ∧ l1.task.attempts ≠ 0 ∧ l1.party ∈ l1.task.parties) l1.n (F >>= fin)) (hload : Loads l1.task l1.attempts l1.n l1.masked (F >>= fin))
    (howe : l1.Loaded → ∀ p, Masks l1.masked (some p) → H.l.party ∈ H.l.task.parties → l1.owed = owedOf X H p.maskedKey) :
    Agree k out c (fun s' p' => MirrorL k.K s' c p' keep (serve keep) fin rest) (EndsAt fin rest c keep)
      (let y := Msg.runW k X ch (replyPost c l1.task l1 x r bad) w1 b1 f; (y.1.1, (y.1.2, y.2.1), y.2.2))
      (next X (Run.prog (late k.K keep (serve keep) F >>= rest) (lateMid r H)) L) := by
  have hel : e < b1.1.2.runs.length := by
    rcases Nat.lt_or_ge e b1.1.2.runs.length with h' | h'
    · exact h'
    · rw [List.getElem?_eq_none h'] at ha; simp at ha
  set ar1 : OnlineRun G := { ar with wait := none, transcript := ⟨ar.transcript.task, r :: ar.transcript.past⟩ } with har1
  set s1 : State G := { b1.1.2 with runs := b1.1.2.runs.set e ar1 } with hs1
  have ha1 : s1.runs[e]? = some ar1 := by simp [hs1, hel]
  have hland := lands_head X ar1 _ s1 hland
  have hload := loads_head X ar1 _ s1 hload
  rw [lateHead_bind] at hland hload
  rw [post_gen k X ch c l1.task l1 x r bad w1 b1 f e he (hS.short.trans hlong) _ _ (coreAt_next X ch e r _ b1.1 f ar (F >>= fin) ha hq)
    (by rw [settle_runs_length]; simp)]
  rw [settle_head X e ar1 (F >>= fin) s1 ha1, lateHead_bind]
  obtain ⟨l', hnx, hk', -⟩ := late_local_head X k.K keep rest ar1 F s1 (lateMid r H) L
  have hp' : l'.past = [] := rfl
  rw [hnx]
  ·
    have hs2 := lateHead_runs X ar1 F s1
    rcases hhd : lateHead X ar1 F s1 with ⟨hd, s2⟩
    rw [hhd] at hs2 hland hload
    simp only at hs2
    cases hd with
    | send m k' =>
      have ha2 : s2.runs[e]? = some ar1 := by rw [hs2]; exact ha1
      dsimp only
      rw [settle_send X e m (fun r l => k' r l >>= fin) s2 ar1 ha2]
      dsimp only
      rw [step_after e m _ _ s2 ar1 ha2, deposits_idle (l := l1) hload.1]
      have hB : m.body ar1.own.2 = m.body keep := by rw [show ar1.own.2 = keep from hkeep]
      rw [hB]
      set H3 := Here.staged (lateMid r H) m.step with hH3
      have hlv : liveStep (some m.step) l1.live = H3.l.live := by
        rw [hH3]; cases m.step <;> simp [liveStep, Here.staged, lateMid, hS.live]
      rw [hlv]
      have hpk : picksStep (some m.step) = H3.l.picks := by
        rw [hH3]; cases m.step <;> simp [picksStep, Here.staged, lateMid]
      rw [hpk]
      have hsame := same_send hS r m.step H3 hH3
      have hbare3 : H3.bare = false := rfl
      set b' : GameState G × Safe G × KemState G := ((b1.1.1, { s2 with runs := s2.runs.set e (Run.send ar1 m (m.body keep) (fun r l => k' r l >>= fin) s2.tags).1, tags := (Run.send ar1 m (m.body keep) (fun r l => k' r l >>= fin) s2.tags).2 }), b1.2) with hb'
      have hsec3 : Secrets b'.2.1 { l1 with picks := H3.l.picks, live := H3.l.live, taken := (fit G.point l1.task.parties l1.task.f r.list).elim 0 fun y => (List.range H3.l.live).countP fun n => (y 0 n).1 = 1 } H3 :=
        hSec.of_eq rfl rfl rfl rfl rfl rfl rfl rfl (by rw [hH3]; rfl) (by rw [hH3]; rfl) (by rw [hH3]; rfl) (by rw [hH3]; rfl)
      have hd := ok_disjoint l1.task hOk
      obtain ⟨msg, -, hexec⟩ := Msg.alike_message_sec (k := k) (X := X) (ch := ch) (w := w1) (b := b') (f := f) (L := l')
        _ H3 hsame hbare3 hsec3 hd (fun _ => Or.inr (by show 1 ≤ l1.n; omega)) (m.body keep)
      have hm : ∀ w', Msg.runW k X ch (({ l1 with picks := H3.l.picks, live := H3.l.live, taken := (fit G.point l1.task.parties l1.task.f r.list).elim 0 fun y => (List.range H3.l.live).countP fun n => (y 0 n).1 = 1 } : Link G).message (m.body keep)) w' b' f = ((some msg, w'), b', f) := by
        intro w'
        obtain ⟨a', h1, h2⟩ := Msg.alike_message_sec (k := k) (X := X) (ch := ch) (w := w') (b := b') (f := f) (L := l')
          _ H3 hsame hbare3 hsec3 hd (fun _ => Or.inr (by show 1 ≤ l1.n; omega)) (m.body keep)
        rw [hexec] at h2
        simp only [Prod.mk.injEq, Exit.ok.injEq, Except.ok.injEq] at h2
        rw [← h2.1] at h1; exact h1
      rw [runW_put_sent k X ch _ c (m.body keep) _ b' f msg hm]
      rw [late_send_next X k.K keep (serve keep) m k' rest _ l' hp' msg hexec]
      simp only [← hH3]
      by_cases hlc : lastOf H3.l = true
      · rw [if_pos hlc]
        obtain ⟨v, H', hrun, hout⟩ := hL.2 X (.last msg) { H3 with l := { H3.l with last := m.body keep }, echo := m.echo, lists := m.lists, spread := m.spread }
        replace hout := hout nofun
        have hn : next X (Run.prog (rest (.last msg)) { H3 with l := { H3.l with last := m.body keep }, echo := m.echo, lists := m.lists, spread := m.spread }) l' = .done (.ok (v, H')) l' := by
          exact hrun l'
        rw [hn]
        unfold Agree
        exact ⟨by simp [hout], ⟨X, .last msg, _, hrun, fun b x hb => nomatch hb⟩, closed_of_set _ _ _ _ rfl (by dsimp only; rw [lastOf_same hsame, hlc]; rfl)⟩
      · rw [if_neg hlc]
        have hlast : lastOf ({ l1 with picks := H3.l.picks, live := H3.l.live, taken := (fit G.point l1.task.parties l1.task.f r.list).elim 0 fun y => (List.range H3.l.live).countP fun n => (y 0 n).1 = 1 } : Link G) = false := by
          rw [lastOf_same hsame]; simpa using hlc
        have htk3 : H3.l.taken = (fit G.point l1.task.parties l1.task.f r.list).elim 0 fun y => (List.range H3.l.live).countP fun n => (y 0 n).1 = 1 := by
          rw [hH3]; cases m.step <;> simp [Here.staged, lateMid, hS.t]
        have hes2 : e < s2.runs.length := by rw [hs2, hs1]; simp [hel]
        unfold Agree
        refine ⟨?_, ⟨{ H3 with l := { H3.l with last := m.body keep }, echo := m.echo, lists := m.lists, spread := m.spread },
          fun got => Here.answer k.K (m.step matches .commit) got >>= Here.onward (fun r l => late k.K keep (serve keep) (k' r l)) >>= rest⟩,
          rfl, ?_, ?_⟩
        · by_cases hs : H3.Sends
          · rw [if_pos hs]; rfl
          · rw [if_neg hs]
            have hq : exec X (H3.message (m.body keep)).run l' = (.ok (.ok []), l') := by rw [message_quiet H3 _ hs]; rfl
            rw [hexec] at hq
            simp only [Prod.mk.injEq, Exit.ok.injEq, Except.ok.injEq] at hq
            rw [hq.1]; rfl
        · refine ⟨{ ({ l1 with picks := H3.l.picks, live := H3.l.live, taken := (fit G.point l1.task.parties l1.task.f r.list).elim 0 fun y => (List.range H3.l.live).countP fun n => (y 0 n).1 = 1 } : Link G) with last := m.body keep, isOpen := !(lastOf ({ l1 with picks := H3.l.picks, live := H3.l.live, taken := (fit G.point l1.task.parties l1.task.f r.list).elim 0 fun y => (List.range H3.l.live).countP fun n => (y 0 n).1 = 1 } : Link G)) }, e, (Run.send ar1 m (m.body keep) (fun r l => k' r l >>= fin) s2.tags).1, k', _, ?_, ?_, ?_, he, ?_, ?_, rfl, rfl, rfl, hOk,
            ?_, ?_, ?_, hbare3, ?_, hseedlen, ?_, fun r' y => ⟨hland r' y, hload.2 r' y⟩⟩
          · simp only [joined]
            have hlen' : ∀ w' : Wires G, w'.links = w1.links → c < w'.links.length := fun w' h' => h' ▸ hc
            refine List.getElem?_set_self (hlen' _ ?_)
            split <;> rfl
          · exact ⟨hsame.party, hsame.t, hsame.parts, hsame.nonce, hsame.rid, hsame.dg, hsame.nu, hsame.n, hsame.start,
              hsame.attempts, hsame.live, hsame.fields, rfl, hsame.audited,
              by rw [hlast, hH3]; show true = H.l.isOpen; rw [← hS.open', hopen],
              hsame.side, hsame.picks, hsame.short⟩
          · exact hsec3.of_eq rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
          · exact List.getElem?_set_self hes2
          · exact { party := hseat, keep := hkeep, task := htask, sent := ⟨_, rfl, rfl, rfl, rfl, rfl⟩, picks := (by rw [hH3]; exact staged_picks (lateMid r H) m.step),
                         k0 := (by rw [hH3]; exact hk0),
                         rid := ⟨by show ((⟨ar.transcript.task, r :: ar.transcript.past⟩ : Transcript G).reply 1).sid = fix 64 H.l.sid; rw [reply_cons_one _ _ hrid.2.2]; exact hrid.1,
                           hrid.2.1, by show r :: ar.transcript.past ≠ []; simp⟩,
                         long := (by rw [hH3]; exact hlong) }
          · simp [hlast]
          · show 2 ≤ l1.n; omega
          · intro hm'; have := hn24 hm'; show 23 ≤ l1.n; omega
          · exact htk3.symm
          · intro y hy
            simp only [Run.send, List.head?_cons, Option.elim_some] at hy
            show H3.l.live = _
            rw [hH3]; simp [Here.staged, hy]
        · exact hostIs_keep k hH hLh hk' rfl rfl
    | done b0 =>
      have landed (p) (h : fin b0 = .done (some p)) : Landed (lateMid r H) := by
        dsimp only at hland
        rw [h] at hland
        obtain ⟨⟨a1, a2, a3⟩, a4⟩ := hland nofun
        exact ⟨⟨hS.attempts ▸ a1, hS.t ▸ a2, hS.t ▸ hS.party ▸ a3⟩, hS.n ▸ a4, hk0⟩
      obtain ⟨v, H', hrun, hout⟩ := hL.2 X (.done b0) (lateMid r H)
      replace hout : (out v).getD [] = told X (lateMid r H) keep (fin b0) := hout fun _ p e h => by cases e; exact landed p h
      have hn : next X (Run.prog (late k.K keep (serve keep) (.done b0 : PostCommit G γ) >>= rest) (lateMid r H)) l' =
          .done (.ok (v, H')) l' := by
        show next X (Run.prog (pure (.done b0) >>= rest) _) l' = _
        rw [next_run_bind]
        exact hrun l'
      rw [hn]
      dsimp only
      rcases hL.1 b0 with ⟨x0, hx0⟩ | hx0
      · have hh : lateHead X ar1 (fin b0) s2 = (.done x0, s2) := by rw [hx0]; rfl
        have ha2 : s2.runs[e]? = some ar1 := by rw [hs2]; exact ha1
        simp only [hh, State.settle, ev_pure', ha2, Option.elim_some]
        have hstep : ((s2.runs.modify e (·.ready x0)).map (·.log.head?.elim .other (·.1.step)))[e]? =
              some (ar.log.head?.elim .other (·.1.step)) := by
          rw [List.getElem?_map, List.getElem?_modify, ha2]
          simp [har1, OnlineRun.ready]
        have hlv : liveStep (some (ar.log.head?.elim .other (·.1.step))) l1.live = l1.live := by
          generalize ar.log.head?.elim Step.other (fun x => x.1.step) = st at hlive ⊢
          cases st with
          | testValue y => exact (hlive y rfl).symm
          | _ => rfl
        have hpk : picksStep (some (ar.log.head?.elim .other (·.1.step))) = l1.picks := by
          rw [hS.picks, hpicks]
          generalize ar.log.head?.elim Step.other (fun x => x.1.step) = st
          cases st <;> rfl
        rw [hstep, hlv, hpk]
        have owe (p) (e : x0 = some p) : Masks l1.masked (some p) ∧ l1.owed = owedOf X (lateMid r H) p.maskedKey := by
          subst e
          have L := landed p hx0
          have m : Masks l1.masked (some p) := by dsimp only at hload; rwa [hx0] at hload
          exact ⟨m, howe ⟨hS.n.trans L.2.1, hS.attempts.trans L.1.1, hS.t ▸ L.1.2.1⟩ p m L.1.2.2⟩
        have ended (B : Message G) (w : Wires G) (hc : c < w.links.length) := ended_of X (c := c) r w hc _ rfl _ rfl { s2 with runs := s2.runs.modify e (·.ready x0) } ar1 x0 B
          (by rw [List.getElem?_modify, ha2]; simp) b1.2 b1.1.1 hS hSec he hseat hkeep htask hOk hn3 hn24 hbare hk0 hseedlen hopen
          ⟨by show ((⟨ar.transcript.task, r :: ar.transcript.past⟩ : Transcript G).reply 1).sid = fix 64 H.l.sid; rw [reply_cons_one _ _ hrid.2.2]; exact hrid.1, hrid.2.1, by show r :: ar.transcript.past ≠ []; simp⟩ owe
        rw [hx0] at hout
        by_cases hd : x0.isSome ∧ ar1.party ∉ ar1.transcript.task.signers
        · obtain ⟨p, rfl⟩ := Option.isSome_iff_exists.1 hd.1
          have hj : H.l.party ∉ H.l.task.signers := by rw [← hseat, ← htask]; exact hd.2
          have L19 := landed p hx0
          have hsame := same_end hS r l1.live rfl hopen
          have hsame' : Same { l1 with taken := (fit G.point l1.task.parties l1.task.f r.list).elim 0 fun y => (List.range l1.live).countP fun n => (y 0 n).1 = 1 } (lateMid r H).l :=
            { hsame with open' := hS.open' }
          rw [OnlineRun.deposit, if_pos hd, show (ar1.ready (some p)).own.2 .part = depositShare H.l.task H.l.party p keep by
            rw [← hkeep, ← hseat, ← htask]; exact Function.update_self Output.part _ _,
            show l1.deposits (.sent { sum := depositShare H.l.task H.l.party p keep }) = .sent { sum := depositShare H.l.task H.l.party p keep + l1.owed } from
              congrArg Response.sent (if_pos ⟨hS.n.trans L19.2.1, hS.attempts.trans L19.1.1, hS.t ▸ L19.1.2.1⟩)]
          rw [runW_put_sent k X ch _ c _ _ _ f (told X (lateMid r H) keep (.done (some p))) fun w' => by
            obtain ⟨a', h1, h2⟩ := Msg.alike_message_sec (k := k) (X := X) (ch := ch) (w := w')
              (b := ((b1.1.1, { s2 with runs := s2.runs.modify e (·.ready (some p)) }), b1.2)) (f := f) (L := l') _ (lateMid r H) hsame' rfl
              (hSec.of_eq rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) (ok_disjoint l1.task hOk) (fun _ => Or.inr (by show 1 ≤ l1.n; omega))
              { sum := depositShare H.l.task H.l.party p keep + l1.owed }
            rw [L19.message hj] at h2
            cases h2
            rw [told, if_neg (show ¬ (lateMid r H).l.party ∈ (lateMid r H).l.task.signers from hj), readied, Option.elim_some, ← (owe p rfl).2, repaid,
              ready, Function.update_self]
            exact ((cancels.2.2.1 G H.l p keep).1 l1.owed) ▸ h1]
          have hlast : lastOf ({ l1 with taken := (fit G.point l1.task.parties l1.task.f r.list).elim 0 fun y => (List.range l1.live).countP fun n => (y 0 n).1 = 1 } : Link G) = true := by
            rw [lastOf_same hsame', lastOf, (L19.fields rfl).1]
            simp [(L19.fields rfl).2, L19.2.1, L19.1.2.1, show (lateMid r H).l.fast = false from hlong]
          unfold Agree
          refine ⟨by rw [hout], ⟨X, .done b0, _, hrun, ?_⟩, closed_of_set _ _ _ _ rfl (by dsimp only; rw [hlast]; rfl)⟩
          rintro b y ⟨⟩ hy
          cases hx0.symm.trans hy
          rw [hlast]
          exact ended _ _ (by split <;> exact hc)
        · rw [OnlineRun.deposit, if_neg hd, show l1.deposits .quiet = .quiet from rfl, runW_put_other k X ch _ c .quiet (fun _ h => nomatch h)]
          unfold Agree
          refine ⟨?_, ⟨X, .done b0, _, hrun, ?_⟩, closed_of_set _ _ _ _ rfl rfl⟩
          · rw [hout]
            rcases x0 with _ | p
            · rfl
            · have hj : (lateMid r H).l.party ∈ (lateMid r H).l.task.signers := by
                rw [show (lateMid r H).l.party = ar1.party from hseat.symm, show (lateMid r H).l.task = ar1.transcript.task from htask.symm]; simpa using hd
              rw [told, if_pos hj]
          rintro b y ⟨⟩ hy
          cases hx0.symm.trans hy
          exact ended _ _ (by split <;> exact hc)
      · have hh : lateHead X ar1 (fin b0) s2 = (.fail, s2) := by rw [hx0]; rfl
        simp only [hh, State.settle, ev_pure']
        rw [show l1.deposits .quiet = .quiet from rfl, runW_put_other k X ch _ c .quiet (fun _ h => nomatch h)]
        unfold Agree
        refine ⟨by rw [hout, hx0]; rfl, ⟨X, .done b0, _, hrun, ?_⟩, closed_of_set _ _ _ _ rfl rfl⟩
        rintro b y hb hy
        cases hb
        rw [hx0] at hy
        cases hy
    | fail =>
      have hn : next X (Run.prog (late k.K keep (serve keep) (.fail : PostCommit G γ) >>= rest) (lateMid r H)) l' =
          .done (.error (.failed (lateMid r H).why)) l' := rfl
      rw [hn]
      simp only [State.settle, ev_pure']
      rw [show l1.deposits .quiet = .quiet from rfl, runW_put_other k X ch _ c .quiet (fun _ h => nomatch h)]
      exact ⟨rfl, fun _ => closed_of_set _ _ _ _ rfl rfl⟩
    | ask y k' => exact absurd hhd (lateHead_not_ask X ar1 F s1 y k' s2)

end Refine.Helped
