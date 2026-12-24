import Refine.MoulinHelped.Join.PassAfter
import Refine.MoulinHelped.Join.SettleEarlyFlow
import Refine.MoulinHelped.Join.SettleEarlySeamLate
open Rust MoulinMajority MoulinHelped
noncomputable section
namespace Refine.Helped
open Classical Finset Shared.Games Moulin.Proof Common
variable {G : Setup} {β : Type} (k : Kit G) (X : Tables) (ch : Pick)

theorem early_end_packed {rest : Last (PrepResult G) → Run G β} {tail : OutputShares → Last (Option ReadyBatch) → Run G β} {share : Vals}
    (out : β → Option Bytes) (c e : ℕ) (t0 : MoulinHelped.Task G) (L1 : Link G) (r1 : Broadcast G) (P1 : Private G) (D : ℕ → Pair) (v : Vals)
    (z : GameState G) (f0 : Feed) (w1 : Wires G) (S1 : Safe G) (R : KemState G) (ar : PrepRun G) (κ : PrepResult G)
    (H1 : Here G) (LL : Line) (h h0 : Host)
    (ha : z.1.runs[e]? = some ar) (hhear : ar.heard r1 P1 = some (.inr (.done κ)))
    (hpass : PassAt t0 L1.party L1.n (.done κ : PreCommit G (PrepResult G)))
    (hLt : L1.task = t0) (hLat : L1.runBelow = .inl e) (hLtr : L1.attempts = 0)
    (hS1 : Same L1 H1.l) (hSec1 : Secrets S1 L1 H1) (hbare1 : H1.bare = false) (hOk : t0.Ok) (hopen1 : H1.l.isOpen = true)
    (hseedlen1 : L1.party ∈ t0.rounders → t0.candidates ≤ L1.seeds.length) (htk : takenOf t0 r1 L1.live = H1.l.taken)
    (hLp : LL.past = []) (hLh : LL.host = h) (hLs : LL.stopped = false)
    (hnamed : (runAfter ar r1 P1 D).own.1.named = H1.named) (hhanded : (runAfter ar r1 P1 D).own.1.received = H1.handed)
    (hdith : (runAfter ar r1 P1 D).own.2 = H1.dith)
    (hseat1 : ar.party = H1.l.party) (htask1 : ar.transcript.task = H1.l.task) (htab : z.1.tables = []) (hz : ∀ x ∈ z.1.committed, x.2 = 0)
    (hc : c < w1.links.length) (hHost : HostIs k h H1.l.party (z, S1, R) f0)
    (hE : EndsK k.K t0 share rest tail) (hshare : (z.2.share t0 H1.l.party).getD 0 = share) (hL : ∀ keep, EndsL out keep PartySteps.done (tail keep))
    (hwide : (∃ ρ, t0 = .keygen ρ) → v = H1.wide)
    (hreplies : ∀ n, ((runAfter ar r1 P1 D).transcript.reply n).sid = (H1.reply n).sid ∧
      ((runAfter ar r1 P1 D).transcript.reply n).word = (H1.reply n).word)
    (hkp : t0.slots ≠ 0) (hseatIn1 : L1.party ∈ t0.partyList ++ t0.receiverList)
    (hrid1 : (H1.reply 1).sid = fix 64 H1.l.sid ∧ H1.l.sid.length = 64) (hlong : H1.l.fast = false) :
    Agree k out c
      (fun s' p' => MirrorE k.K s' c p' rest ∨ ∃ keep, MirrorL k.K s' c p' keep (serve keep) PartySteps.done (tail keep))
      (fun s' v H' => ∃ keep, EndsAt PartySteps.done (tail keep) c keep s' v H')
      (wireAfter k X ch c e t0 L1 r1 P1 D v z f0 w1 S1 R) (next X (Run.prog (early k.K (.done κ) >>= rest) H1) LL) := by
  rw [early_done_next k.K X κ rest H1 LL]
  have ht1 : H1.l.task = t0 := hS1.t.symm.trans hLt
  have hkW : L1.party ∈ t0.holders := keeper_of hkp hseatIn1 hpass.2.2.1
  have hok' : t0.afterCommit.Ok := after_ok_of_keeper hOk hkW
  have hkeepH : H1.l.party ∈ t0.holders := hS1.party ▸ hkW
  have hkD : (runAfter ar r1 P1 D).transcript.task.slots ≠ 0 := by show ar.transcript.task.slots ≠ 0; rw [htask1, ht1]; exact hkp
  have hHP : H1.crossed = { H1 with l := { H1.l with runBelow := .inr 0, task := t0.afterCommit, n := 17 }, past := (Transcript.afterCommit ⟨t0, H1.past⟩).past } := by
    unfold Here.crossed; rw [if_neg (by rw [ht1]; exact hkp), ht1]
  rw [rest_done_next k.K X hE κ H1 ht1 LL, hHP]
  obtain ⟨I, hI⟩ : ∃ I, (runAfter ar r1 P1 D).transcript.sid = some I :=
    Option.isSome_iff_exists.1 (by simp [Transcript.sid, runAfter])
  obtain ⟨w', en, hcore, hens, hend0, hent, heno, hwt⟩ := coreAt_reply_done' X ch e r1 P1 D v z f0 ar κ I ha hhear hI hz
  have hend : en.transcript = (runAfter ar r1 P1 D).transcript.afterCommit := hend0
  unfold wireAfter
  rw [hcore]
  dsimp only
  obtain ⟨m, kG, hfly, hng, hoth⟩ := flowOf_send en
  have hland := lands_flow en (q := L1.attempts = 0 ∧ t0.attempts ≠ 0 ∧ L1.party ∈ t0.afterCommit.parties) (n := 17) fun _ _ _ _ => by
    obtain ⟨S, key, K, k', w, T, e⟩ := Task.packed hkp
    exact ⟨⟨hLtr, by have := hOk; rw [e] at this ⊢; have := this.2.2.2.1; show K ≠ 0; omega, by rw [Task.after_old]; exact hkW⟩, rfl⟩
  have hload := loads_flow en (t := t0.afterCommit) (n := 17) (by rw [hend, Transcript.after_t]; show Task.afterCommit ar.transcript.task = t0.afterCommit; rw [htask1, ht1])
    (fun _ _ _ _ => ⟨by
      obtain ⟨S, key, K, k', w, T, e⟩ := Task.packed hkp
      have := hOk; rw [e] at this ⊢; have := this.2.2.2.1; show K ≠ 0; omega, rfl⟩) L1.masked
  rw [hfly] at hland hload
  have hsim := entered_sim { H1 with l := { H1.l with runBelow := .inr 0, task := t0.afterCommit, n := 17 }, past := (Transcript.afterCommit ⟨t0, H1.past⟩).past } κ en
    (by rw [hend, Transcript.after_t]; show Task.afterCommit ar.transcript.task = t0.afterCommit; rw [htask1, ht1])
    (by rw [hens]; exact hseat1) (by rw [hend]; exact (after_replies hkD hkp (d' := ⟨t0, H1.past⟩) hreplies 1).1)
    (by rw [hend]; exact (after_replies hkD hkp (d' := ⟨t0, H1.past⟩) hreplies 4).2) hent
  rw [hfly] at hsim
  rw [hfly]
  generalize hFL : entered { H1 with l := { H1.l with runBelow := .inr 0, task := t0.afterCommit, n := 17 }, past := (Transcript.afterCommit ⟨t0, H1.past⟩).past } κ = FL at hsim ⊢
  cases hsim with
  | tag => cases hoth
  | @send m kL kG2 hk =>
    have ha0 : ({ z.2 with runs := z.2.runs ++ [⟨en.party, en.transcript, (en.runNo, enterKeep en.transcript.task en.party en.out v ((z.2.share en.transcript.task en.party).getD 0)), [], none, none⟩] } : State G).runs[z.2.runs.length]? = some ⟨en.party, en.transcript, (en.runNo, enterKeep en.transcript.task en.party en.out v ((z.2.share en.transcript.task en.party).getD 0)), [], none, none⟩ := by
      simp
    rw [settle_send X _ m kG _ _ ha0]
    dsimp only
    have hdt : en.transcript.task = t0.afterCommit := by rw [hend, Transcript.after_t]; show Task.afterCommit ar.transcript.task = t0.afterCommit; rw [htask1, ht1]
    have hse : en.party = H1.l.party := by rw [hens]; exact hseat1
    have hown : w'.own { runAfter ar r1 P1 D with result := κ } = H1.own := by
      rw [world_own_nil _ _ (hwt.trans htab)]
      show (⟨fun j => ((runAfter ar r1 P1 D).own.1.named j).getD 0, (runAfter ar r1 P1 D).own.1.received,
        (runAfter ar r1 P1 D).own.2⟩ : PartyState G) = ⟨fun j => (H1.named j).getD 0, H1.handed, H1.dith⟩
      rw [hnamed, hhanded, hdith]
    have hout : en.out = passOut κ H1.l.party H1.l.task H1.own := by
      rw [heno, hown]
      show passOut κ ar.party ar.transcript.task H1.own = _
      rw [hseat1, htask1]
    have hkeep : enterKeep en.transcript.task en.party en.out v ((z.2.share en.transcript.task en.party).getD 0) =
        enterKeep H1.l.task H1.l.party (passOut κ H1.l.party H1.l.task H1.own) H1.wide share := by
      rw [hdt, hse, hout, ht1, State.share_after _ (Finset.mem_union_left _ hkeepH), hshare]
      obtain ⟨S, key, K, k', w, T, e⟩ := Task.packed hkp
      rw [e]; rfl
    rw [hkeep]
    set keepL := enterKeep H1.l.task H1.l.party (passOut κ H1.l.party H1.l.task H1.own) H1.wide share with hkeepL
    set H1' : Here G := { H1 with l := { H1.l with runBelow := .inr 0, task := t0.afterCommit, n := 17 }, past := (Transcript.afterCommit ⟨t0, H1.past⟩).past } with hH1'
    set H1'' : Here G := { H1' with l := { H1'.l with picks := [] } }
    have hLe : enteredLink t0 L1 r1 z.2.runs.length m.step = ({ L1 with task := t0.afterCommit, n := 17, runBelow := .inr z.2.runs.length, live := liveStep (some m.step) L1.live, taken := takenOf t0 r1 (liveStep (some m.step) L1.live), picks := picksStep (some m.step) } : Link G) := by
      unfold enteredLink; rw [if_pos hkp]
    set L' : Link G := { L1 with task := t0.afterCommit, n := 17, runBelow := .inr z.2.runs.length, live := liveStep (some m.step) L1.live, taken := takenOf t0 r1 (liveStep (some m.step) L1.live), picks := picksStep (some m.step) } with hL'
    have hlive : liveStep (some m.step) L1.live = L1.live := by
      generalize m.step = st at hng ⊢; cases st <;> first | rfl | simp at hng
    have htrH : H1.l.attempts = 0 := hS1.attempts.symm.trans hLtr
    have hfl : L'.fields = H1''.l.fields := by
      show (if L1.attempts = 0 then _ else _) = (if H1.l.attempts = 0 then _ else _)
      rw [hLtr, htrH]; rfl
    have hpk0 : picksStep (some m.step) = [] := by
      generalize m.step = st at hng ⊢; cases st <;> first | rfl | simp at hng
    have hS' : Same L' H1''.l := ⟨hS1.party, rfl, hS1.parts, hS1.nonce, hS1.rid, hS1.dg, hS1.nu, rfl, hS1.start, hS1.attempts,
      hlive.trans hS1.live, hfl, hS1.last, hS1.audited, hS1.open', rfl, hpk0, hS1.short⟩
    have hSec' : Secrets S1 L' H1'' := Secrets.after hSec1 (hLt ▸ hok') (by show t0.afterCommit = L1.task.afterCommit; rw [hLt])
      rfl rfl rfl rfl rfl rfl (by have := hpass.1; omega) rfl rfl rfl rfl
    have hLtr' : L'.attempts = 0 := hLtr
    have hd' : Disjoint L'.task.parties L'.task.receivers := by
      show Disjoint t0.afterCommit.parties t0.afterCommit.receivers; rw [Task.after_new, Task.new_packed hkp]; exact Finset.disjoint_empty_right _
    obtain ⟨msg, -, hlm⟩ := Msg.alike_message_sec (k := k) (X := X) (ch := ch) (w := w1) (b := (z, S1, R)) (f := f0) (L := LL)
      L' H1'' hS' hbare1 hSec' hd' (fun htr => absurd hLtr' htr) (m.body keepL)
    have hm : ∀ (w0 : Wires G) (b0 : GameState G × Safe G × KemState G), b0.2.1 = S1 →
        Msg.runW k X ch (L'.message (m.body keepL)) w0 b0 f0 = ((some msg, w0), b0, f0) := by
      intro w0 b0 hb0
      obtain ⟨m2, h1, h2⟩ := Msg.alike_message_sec (k := k) (X := X) (ch := ch) (w := w0) (b := b0) (f := f0) (L := LL)
        L' H1'' hS' hbare1 (by rw [hb0]; exact hSec') hd' (fun htr => absurd hLtr' htr) (m.body keepL)
      rw [hlm] at h2
      injection h2 with h3; injection h3 with h4; injection h4 with h5
      subst h5; exact h1
    rw [replyTail_sent_enter k X ch c t0 L1 r1 _ w1 w' z.2 _ S1 R f0 msg m.step ?hlen ?hrecs ?hstep
      (fun w0 => by rw [hLe]; exact hm w0 _ rfl), hLe]
    rw [late_send_next X k.K keepL (serve keepL) m kL (tail keepL) H1' LL hLp msg (by rw [staged_clears _ _ hng]; exact hlm)]
    rw [staged_clears _ _ hng]
    by_cases hlc : lastOf H1''.l = true
    · rw [if_pos hlc]
      obtain ⟨v', H', hrun, hout⟩ := (hL keepL).2 X (.last msg)
        { H1'' with l := { H1''.l with last := m.body keepL }, echo := m.echo, lists := m.lists, spread := m.spread }
      replace hout := hout nofun
      have hn : next X (Run.prog (tail keepL (.last msg))
          { H1'' with l := { H1''.l with last := m.body keepL }, echo := m.echo, lists := m.lists, spread := m.spread }) LL =
          .done (.ok (v', H')) LL := by
        exact hrun LL
      rw [hn]
      exact ⟨by simp [hout], ⟨keepL, X, .last msg, _, hrun, fun b x hb => nomatch hb⟩,
        closed_of_set _ _ _ _ rfl (by dsimp only; rw [lastOf_same hS', hlc]; rfl)⟩
    · rw [if_neg hlc]
      have hlast' : lastOf L' = false := by rw [lastOf_same hS']; simpa using hlc
      have hkk : ∀ r l, late k.K keepL (serve keepL) (kL r l) = late k.K keepL (serve keepL) (kG r l) :=
        fun r l => late_numSim k.K keepL (hk r l)
      refine ⟨?_, ⟨⟨_, _⟩, rfl, Or.inr ⟨keepL, ?_⟩, ?_⟩⟩
      · by_cases hs : H1''.Sends
        · rw [if_pos hs]; rfl
        · rw [if_neg hs]
          have hq := message_quiet H1'' (m.body keepL) hs
          rw [hq] at hlm
          injection hlm with h3; injection h3 with h4; injection h4 with h5
          rw [← h5]; rfl
      · refine ⟨{ L' with last := m.body keepL, isOpen := !(lastOf L') }, z.2.runs.length,
          (({ party := en.party, transcript := en.transcript, own := (en.runNo, keepL), log := [], wait := none, result := none } : OnlineRun G).send
            m (m.body keepL) kG z.2.tags).1, kG, _, ?_, ?_, ?_, rfl, ?_, ?_, ?_, ?_, rfl, ?_, ?_, ?_, ?_, hbare1, ?_, ?_, ?_, ?_⟩
        · simp only [joined]
          rw [List.getElem?_set_self hc]
        · exact same_last_open hS' (m.body keepL) _ (by rw [hlast']; exact hopen1.symm)
        · exact Secrets.of_eq hSec' rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        · show ((z.2.runs ++ [_]).set z.2.runs.length _)[z.2.runs.length]? = _
          rw [List.getElem?_set_self (by simp)]
        · have hridP : (en.transcript.reply 1).sid = fix 64 H1.l.sid ∧ H1.l.sid.length = 64 ∧ en.transcript.past ≠ [] :=
            ⟨by rw [hend, after_reply_idx _ hkD]; exact (hreplies _).1.trans hrid1.1, hrid1.2,
              by rw [hend]; unfold Transcript.afterCommit; rw [if_neg hkD]; simp⟩
          exact { party := hse, keep := rfl, task := hdt, sent := ⟨_, rfl, rfl, rfl, rfl, rfl⟩, picks := (by show ([] : Bytes) = (match m.step with | .testValue y => Here.picksOf y | _ => []); generalize m.step = st at hng ⊢; cases st <;> first | rfl | simp at hng), k0 := Task.after_k t0, rid := hridP, long := hlong }
        · show some kG = some (fun r lst => kG r lst >>= PartySteps.done)
          congr 1; funext r lst; exact (Flow.bind_done _).symm
        · show (fun got => Here.answer k.K _ got >>= Here.onward (fun r l => late k.K keepL (serve keepL) (kL r l)) >>= tail keepL) =
            fun got => Here.answer k.K _ got >>= Here.onward (fun r l => late k.K keepL (serve keepL) (kG r l)) >>= tail keepL
          simp only [hkk]
          rfl
        · exact hok'
        · show (!(lastOf L')) = true; rw [hlast']; rfl
        · show 2 ≤ 17; omega
        · intro hmk
          exfalso
          obtain ⟨S, key, K, k', w, T, e⟩ := Task.packed hkp
          change (Task.afterCommit t0 matches .keygen _) = true at hmk
          rw [e] at hmk; exact Bool.false_ne_true hmk
        · show takenOf t0 r1 (liveStep (some m.step) L1.live) = H1.l.taken
          rw [hlive]; exact htk
        · intro h2; exact absurd h2 (by show ¬ ((17 : ℕ) = 2); decide)
        · intro y hy
          simp only [Run.send, List.head?_cons, Option.elim_some] at hy
          rw [hy] at hng; simp at hng
        · intro r lst
          rw [show kG r lst >>= PartySteps.done = kG r lst from Flow.bind_done _]
          have := hland r lst
          refine ⟨by rwa [← Task.after_tries t0] at this, fun u => ?_⟩
          show Loads t0.afterCommit L1.attempts 18 (maskedAt t0.afterCommit L1.attempts 18 L1.masked r.list) _
          rw [hLtr]; exact hload.2 r lst u
      · rw [hLh]
        exact ⟨hHost.seed, hHost.hedge, hHost.reads⟩
    case hlen => simp
    case hrecs => rfl
    case hstep => simp [Run.send]

end Refine.Helped
