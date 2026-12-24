import Refine.MoulinHelped.Join.HelperBase
import Refine.MoulinHelped.Join.SettleEarlyFlow
open MoulinHelped
noncomputable section
namespace Refine.Helped
open Classical Finset Shared.Games Moulin.Proof Common
variable {G : Setup} {β : Type} (k : Kit G) (X : Tables) (ch : Pick)

theorem agree_last {out : β → Option Bytes} {c : ℕ} {M : OnState G → Paused G β → Prop}
    {D : OnState G → β → Here G → Prop} {rest : Last (PrepResult G) → Run G β}
    (hR : ∀ m (H : Here G), ∃ v H', ((rest (.last m)).run H).run = pure (.ok (v, H')) ∧ (out v).getD [] = m)
    (m : Bytes) (H : Here G) (L : Line) (g : Option Bytes × (Wires G × GameState G × Safe G × KemState G) × Feed)
    (hg : g.1 = some m) (hD : ∀ v H', D (joined g.2.1) v H') (hcl : ShutAt c g.2.1.1) :
    Agree k out c M D g (next X (Run.prog (rest (.last m)) H) L) := by
  obtain ⟨v, H', hrun, hout⟩ := hR m H
  rw [show Run.prog (rest (.last m)) H = pure (.ok (v, H')) from hrun]
  exact ⟨by rw [hg, hout], hD v H', hcl⟩

theorem early_flow_helper {rest : Last (PrepResult G) → Run G β}
    (out : β → Option Bytes) (c e : ℕ) (t0 : MoulinHelped.Task G) (L1 : Link G) (r1 : Broadcast G) (P1 : Private G) (D : ℕ → Pair) (v : MoulinMajority.Vals)
    (z : GameState G) (f0 : Feed) (w1 : Wires G) (S1 : Safe G) (R : KemState G) (ar : PrepRun G) (F : PreCommit G (PrepResult G))
    (H1 : Here G) (LL : Line) (h h0 : Host)
    (ha : z.1.runs[e]? = some ar) (hhear : ar.heard r1 P1 = some (.inr F))
    (hNP : NoLastH t0 L1.party L1.n F ∧ PassAt t0 L1.party L1.n F)
    (hLt : L1.task = t0) (hLat : L1.runBelow = .inl e) (hLtr : L1.attempts = 0) (hn1 : L1.n ≠ 0)
    (hS1 : Same L1 H1.l) (hSec1 : Secrets S1 L1 H1) (hbare1 : H1.bare = false) (hOk : t0.Ok) (hopen1 : H1.l.isOpen = true)
    (hseedlen1 : L1.party ∈ t0.rounders → t0.candidates ≤ L1.seeds.length) (hseatIn1 : L1.party ∈ t0.partyList ++ t0.receiverList)
    (hLp : LL.past = []) (hLh : LL.host = h)
    (hnamed : (runAfter ar r1 P1 D).own.1.named = H1.named) (hhanded : (runAfter ar r1 P1 D).own.1.received = H1.handed)
    (hdith : (runAfter ar r1 P1 D).own.2 = H1.dith)
    (hpast1 : (runAfter ar r1 P1 D).transcript.past.length = H1.past.length) (hcount1 : (runAfter ar r1 P1 D).transcript.past.length = H1.l.n)
    (hseat1 : ar.party = H1.l.party) (htask1 : ar.transcript.task = H1.l.task)
    (hreplies : ∀ n, ((runAfter ar r1 P1 D).transcript.reply n).sid = (H1.reply n).sid ∧
      ((runAfter ar r1 P1 D).transcript.reply n).word = (H1.reply n).word) (hrid1 : (H1.reply 1).sid = Rust.fix 64 H1.l.sid ∧ H1.l.sid.length = 64) (htab : z.1.tables = [])
    (hc : c < w1.links.length) (hlenE : e < z.1.runs.length) (hHost : HostIs k h H1.l.party (z, S1, R) f0) (hlong : H1.l.fast = false)
    (hR : ∀ m (H : Here G), ∃ v H', ((rest (.last m)).run H).run = pure (.ok (v, H')) ∧ (out v).getD [] = m) :
    Agree k out c
      (fun s' p' => MirrorEH k.K s' c p' rest) (fun s' _ _ => ∃ l, s'.1.1.links[c]? = some l ∧ l.isOpen = false)
      (wireAfter k X ch c e t0 L1 r1 P1 D v z f0 w1 S1 R) (next X (Run.prog (early k.K F >>= rest) H1) LL) := by
  cases hF : F with
  | ask q kq => exact q.elim
  | done κ => rw [hF] at hNP; exact False.elim hNP.1
  | fail =>
    rw [hF] at hhear
    unfold wireAfter
    rw [coreAt_reply_fail X ch e _ _ _ v _ f0 ar ha hhear]
    have hl2 : next X (Run.prog (early k.K (PartySteps.fail : PreCommit G (PrepResult G)) >>= rest) H1) LL = .done (.error (.failed H1.why)) LL := by
      rw [next_run_bind]; rfl
    rw [hl2]
    exact ⟨replyTail_other k X ch c t0 _ _ .quiet (by intro B hB; cases hB) _ _ _,
      fun _ => replyTail_other_closed k X ch c t0 _ _ .quiet (by intro B hB; cases hB) _ _ _⟩
  | send m kk =>
    rw [hF] at hhear hNP
    obtain ⟨⟨hng, hNLk⟩, hPA⟩ := hNP
    unfold wireAfter
    rw [coreAt_reply_send X ch e _ _ _ v _ f0 ar m kk ha hhear]
    set a' := runAfter ar r1 P1 D with ha'
    have hown : ∀ w : World G, w.tables = [] → w.own a' = H1.own := by
      intro w hw
      rw [world_own_nil w a' hw]
      show (⟨fun j => (a'.own.1.named j).getD 0, a'.own.1.received, a'.own.2⟩ : PartyState G) =
        ⟨fun j => (H1.named j).getD 0, H1.handed, H1.dith⟩
      rw [hnamed, hhanded, hdith]
    dsimp only
    rw [hown _ ?ht]
    · set tkW := takenOf t0 r1 L1.live with htkW
      have hfc : H1.staged m.step = { H1 with l := { H1.l with picks := [] } } := staged_clears H1 m.step hng
      have h0 := same_taken hS1 hLtr tkW H1.l.taken
      have hS'' : Same ({ L1 with taken := tkW, picks := [] } : Link G) ({ H1.l with picks := [] } : Link G) :=
        ⟨h0.party, h0.t, h0.parts, h0.nonce, h0.rid, h0.dg, h0.nu, h0.n, h0.start, h0.attempts, h0.live, h0.fields, h0.last,
          h0.audited, h0.open', h0.side, rfl, h0.short⟩
      have hSec'' : Secrets S1 { L1 with taken := tkW, picks := [] } { H1 with l := { H1.l with picks := [] } } :=
        Secrets.of_eq hSec1 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      have hd'' : Disjoint ({ L1 with taken := tkW, picks := [] } : Link G).task.parties ({ L1 with taken := tkW, picks := [] } : Link G).task.receivers := by
        show Disjoint L1.task.parties L1.task.receivers
        rw [hLt]; exact ok_disjoint t0 hOk
      obtain ⟨msg, -, hlm⟩ := Msg.alike_message_sec (k := k) (X := X) (ch := ch) (w := w1) (b := (z, S1, R)) (f := f0) (L := LL)
        _ { H1 with l := { H1.l with picks := [] } } hS'' hbare1 hSec'' hd'' (fun htr => absurd hLtr htr) (m.body H1.own)
      have hm : ∀ (w' : Wires G) (b' : GameState G × Safe G × KemState G), b'.2.1 = S1 →
          Msg.runW k X ch (({ L1 with taken := tkW, picks := [] } : Link G).message (m.body H1.own)) w' b' f0 = ((some msg, w'), b', f0) := by
        intro w' b' hb'
        obtain ⟨m2, h1, h2⟩ := Msg.alike_message_sec (k := k) (X := X) (ch := ch) (w := w') (b := b') (f := f0) (L := LL)
          _ { H1 with l := { H1.l with picks := [] } } hS'' hbare1 (by rw [hb']; exact hSec'') hd'' (fun htr => absurd hLtr htr)
          (m.body H1.own)
        rw [hlm] at h2
        injection h2 with h3; injection h3 with h4; injection h4 with h5
        subst h5; exact h1
      rw [replyTail_sent_inl k X ch c t0 L1 r1 (m.body H1.own) e hLat _ _ z.2 S1 R f0 msg (fun w' => hm w' _ rfl)]
      rw [early_send_next X k.K m kk rest H1 _ hLp msg (by rw [hfc]; exact hlm)]
      dsimp only
      rw [hfc]
      have hH1tr : H1.l.attempts = 0 := hS1.attempts.symm.trans hLtr
      have hearly : L1.n < Linking.passAt L1.task := hLt ▸ hPA.1.2
      have hearly' : H1.l.n < Linking.passAt H1.l.task := hS1.n ▸ hS1.t ▸ hearly
      by_cases hcl : lastW H1.l = true
      · erw [if_pos hcl]
        have hlw : LastAt H1.l.task H1.l.party H1.l.n = true := (fields_last H1.l hH1tr hlong hearly').symm.trans hcl
        rw [← hS1.t, ← hS1.party, ← hS1.n, hLt] at hlw
        have hlf : (!lastW ({ L1 with taken := tkW, picks := [] } : Link G)) = false := by
          rw [fields_last ({ L1 with taken := tkW, picks := [] } : Link G) hLtr (hS1.short.trans hlong) hearly]
          show (!LastAt L1.task L1.party L1.n) = false
          rw [hLt, hlw]; rfl
        exact agree_last k X hR msg _ LL _ rfl (fun _ _ => ⟨_, List.getElem?_set_self hc, hlf⟩)
          (closed_of_set _ _ _ _ rfl hlf)
      · erw [if_neg hcl]
        have hlastAt : LastAt t0 L1.party L1.n = false := by
          have h2 : LastAt H1.l.task H1.l.party H1.l.n = false := by
            rw [← fields_last H1.l hH1tr hlong hearly']; exact Bool.eq_false_iff.2 hcl
          rw [← hS1.t, ← hS1.party, ← hS1.n, hLt] at h2; exact h2
        have ho : (!(lastW ({ L1 with taken := tkW, picks := [] } : Link G))) = H1.l.isOpen := by
          rw [fields_last ({ L1 with taken := tkW, picks := [] } : Link G) hLtr (hS1.short.trans hlong) hearly]
          show (!LastAt L1.task L1.party L1.n) = H1.l.isOpen
          rw [hLt, hlastAt, hopen1]; rfl
        refine ⟨?_, ⟨⟨_, _⟩, rfl, ?_, ?_⟩⟩
        · by_cases hs : ({ H1 with l := { H1.l with picks := [] } } : Here G).Sends
          · rw [if_pos hs]; rfl
          · rw [if_neg hs]
            have hq := message_quiet { H1 with l := { H1.l with picks := [] } } (m.body H1.own) hs
            rw [hq] at hlm
            injection hlm with h3; injection h3 with h4; injection h4 with h5
            rw [← h5]; rfl
        · refine ⟨{ L1 with taken := tkW, last := m.body H1.own, picks := [], isOpen := !(lastW ({ L1 with taken := tkW, picks := [] } : Link G)) }, e,
            (Run.send a' m (m.body H1.own) kk z.1.tags).1, kk, _, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl, rfl, ?_, ?_, ?_,
            ?_, ?_, ?_, ?_, ?_, ?_⟩
          · exact List.getElem?_set_self hc
          · exact same_last_open hS'' (m.body H1.own) _ ho
          · exact Secrets.of_eq hSec'' rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
          · exact hLat
          · show (z.1.runs.set e _)[e]? = _
            rw [List.getElem?_set_self hlenE]
          · exact ⟨hseat1, hnamed, hhanded, hdith, ⟨_, rfl, rfl, rfl, rfl, rfl⟩, hpast1, hcount1, htask1, hreplies,
              fun hk hw => by
                have q := hPA.1.1 (by rw [← hLt, hS1.t]; exact hk) (by rw [← hLt, hS1.t, hS1.party]; exact hw)
                rw [hS1.n] at q; exact q,
              fun h0 => absurd (hcount1.trans h0) (by show (r1 :: ar.transcript.past).length ≠ 0; simp), fun _ => hrid1, hlong, hearly'⟩
          · intro h0; exact absurd h0 hn1
          · intro r' lst'
            show NoLastH L1.task L1.party (L1.n + 1) (kk r' lst') ∧ PassAt L1.task L1.party (L1.n + 1) (kk r' lst')
            rw [hLt]
            exact ⟨hNLk hlastAt r' lst', hPA.2 r' lst'⟩
          · show L1.task.Ok; rw [hLt]; exact hOk
          · exact ho.trans hopen1
          · exact hLtr
          · exact hbare1
          · show L1.party ∈ L1.task.rounders → L1.task.candidates ≤ L1.seeds.length
            rw [hLt]; exact hseedlen1
          · show L1.party ∈ L1.task.partyList ++ L1.task.receiverList
            rw [hLt]; exact hseatIn1
          · intro h0; exact absurd h0 hn1
        · rw [hLh]
          exact ⟨hHost.seed, hHost.hedge, hHost.reads⟩
    · exact htab
end Refine.Helped
