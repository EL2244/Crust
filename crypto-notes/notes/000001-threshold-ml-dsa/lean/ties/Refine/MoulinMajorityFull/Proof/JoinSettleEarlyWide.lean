import Refine.MoulinMajorityFull.Proof.JoinSettleEarlyHelp
import Refine.MoulinMajorityFull.Proof.JoinSettleEarlySeamAgree
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Common
variable {G : Setup} {β : Type} (k : Kit G) (X : Tables) (ch : Pick)

theorem Secrets.wide {s : Safe G} {l : Link G} {H : Here G} (h : Secrets s l H) (v : Sixty') : Secrets (wideSafe X s v) l H :=
  ⟨h.sent, h.seeds, h.seedsIn, h.audited, h.keys, h.runs⟩

set_option maxHeartbeats 1000000 in
theorem reply_early_wide (hX : Fits k X) {s : OnState G} {c : ℕ} {p : Paused G β} {rest : Last (PrepResult G) → Run G β}
    (hM : MirrorE k.K s c p rest) {share : Vals} {d : Duty G} {tail : OutputShares → Last (Option ReadyBatch) → Run G β}
    (hE : EndsK k.K p.H.l.task share d rest tail) (hshare : (s.1.2.2.2.share p.H.l.task p.H.l.party).getD 0 = share)
    (out : β → Option Bytes) (hL : ∀ keep, EndsL out PartySteps.done (tail keep)) (common private' : Bytes) (n : ℕ) (h : Host)
    (a : Option (Option Bytes)) (f : Feed) (hH : HostIs k h p.H.l.party (s.1.2.2, s.2) f) (hfeed : f.u.length = 3)
    (hcalls : h.calls + 4 < 2 ^ 64) (hw0 : s.1.2.2.1.tables = [] ∧ ∀ x ∈ s.1.2.2.1.committed, x.2 = 0)
    (hwd : p.H.l.n = 22 ∧ isMake p.H.l.task = true) :
    Agree k out p.H.l.task.attempts h
      (fun s' p' => MirrorE k.K s' c p' rest ∨ ∃ keep, MirrorL k.K s' c p' keep (serve d keep) PartySteps.done (tail keep))
      (fun s' v H' => ∃ keep, EndsAt PartySteps.done (tail keep) c keep s' v H')
      (wireAt k X ch (.reply c common private') s.1.1 (s.1.2.2, s.2) f)
      (next X (p.prog (some (common, private', n))) ⟨[], some h, [], none, a, false⟩) := by
  obtain ⟨l, e, ar, kf, lock, hl, hS, hSec, hat, ha, hEI, hwait, hEarly, hlock, hblind, hNP, hOk, hopen, htries, hbare,
    hseedlen, hseatIn, hkemT⟩ := hM
  have hEE := hE
  rw [wire_reply k X ch c common private' s.1.1 _ f l hl, paused_reply_early k p kf lock rest hEarly common private' n]
  have hd := ok_disjoint l.task hOk
  have hent : ∀ fd ∈ l.fields, l.party ∈ fd.senders l.task → Msg.Alike k X ch
      { s.1.1 with links := s.1.1.links.set c { l with isOpen := false } } (s.1.2.2, s.2) f ⟨[], some h, [], none, a, false⟩
      (l.entry l.last fd) (p.H.entry l.last fd) := by
    intro fd hfd hse
    refine Msg.alike_entry l p.H fd hS (fun j => (hSec.sent j).1) hSec.seeds (fun h1 j hj => hSec.runs (by omega) j hj) ?_ l.last
    intro by' hb hn c hc
    subst hb
    have hr := Msg.octets_late l by' hfd hn
    exact hSec.audited (by rw [hr] at hse; simpa [Field.senders, Finset.mem_sort] using hse) c hc
  have hk := fun x hx => cut_keys_early l p.H s.2.1 hSec hd htries common private' x hx
  have hn22 : l.n = 22 := hS.n.trans hwd.1
  obtain ⟨v, u, hf⟩ : ∃ v u, f.u = v :: u := by
    rcases hfu : f.u with _ | ⟨v, u⟩
    · rw [hfu] at hfeed; simp at hfeed
    · exact ⟨v, u, rfl⟩
  rcases take_join_wide' (X := X) k ch l p.H c e common private' s.1.1 (s.1.2.2, s.2) f h ⟨[], some h, [], none, a, false⟩ v u
      ⟨rfl, rfl, rfl⟩ hopen hS hbare hent hk hat hn22 hwd.2 hf (fun y => early k.K (kf y.1 y.2) >>= rest) with
    ⟨more, L', hw1, hl1⟩ | ⟨x, hx, hw1, hgood, hsrc⟩
  · rw [hw1, hl1]; exact Or.inl rfl
  · rw [hw1]
    simp only [vaultAt_look]
    obtain ⟨y0, hy0, hecho, hlists, hspread, hlast⟩ := hEI.sent
    have hSx := same_after X hS (Or.inl htries) x common s.1.1 s.2.1 h
    have hlist : (commonL X p.H x common).list = (commonW X l x common s.1.1 s.2.1).list := by
      rw [commonL_eq X hS x common s.1.1 s.2.1]
    obtain ⟨hhear, hends⟩ := heard_join (X := X) ar
      (midHere 22 x (commonL X p.H x common) (hereL X p.H x common h) [] [] (wideL X h)) x
      (commonW X l x common s.1.1 s.2.1) (commonL X p.H x common) (badOf X l p.H x)
      (privOf (linkW X l x common s.1.1 s.2.1) x (badOf X l p.H x) []) ⟨[], some h, [], none, a, false⟩
      hwait hy0 hEI.party (hecho.trans (hereL_keep X p.H x common h).1.symm)
      (hlists.trans (hereL_keep X p.H x common h).2.1.symm) (hspread.trans (hereL_keep X p.H x common h).2.2.1.symm) hlast rfl
      (by show (linkW X l x common s.1.1 s.2.1).received x false = _; rw [received_same hSx x]; rfl) hlist
    have hun := (takeEnd_ends' X x (commonL X p.H x common) (badOf X l p.H x)
      (midHere 22 x (commonL X p.H x common) (hereL X p.H x common h) [] [] (wideL X h))
      ⟨[], some h, [], none, a, false⟩).2.symm.trans hends.2
    injection hun with hout hline
    rw [hout, hline] at hgood hsrc
    have hLt : (linkW X l x common s.1.1 s.2.1).task = l.task := (linkW_n X l x common s.1.1 s.2.1).2.2
    set M := midHere 22 x (commonL X p.H x common) (hereL X p.H x common h) [] [] (wideL X h) with hM
    have hMt : M.l.task = l.task := hS.t.symm
    by_cases hG : h.Gives ∧ zeroL X h = false
    · rw [hgood hG.1 hG.2]
      by_cases hT2 : M.lists = true ∧ (if M.spread = true then M.l.received x false else (commonW X l x common s.1.1 s.2.1).list)
          M.l.party ≠ M.l.last.entry M.l.party
      · rw [if_pos hT2] at hhear
        simp only [if_pos hT2]
        rw [coreAt_reply_inl X ch e _ _ _ _ _ _ ar .quiet ha hhear]
        right; left
        exact replyTail_other k X ch c l.task _ _ .quiet (by intro B hB; cases hB) _ _ _
      · rw [if_neg hT2] at hhear
        simp only [if_neg hT2]
        rcases hmin : ((M.echo.erase M.l.party).filter (· ∈ badOf X l p.H x)).min with _ | j
        · rw [hmin] at hhear
          simp only [Option.elim] at hhear
          dsimp only
          have hhl : headList X common p.H x =
              (if M.spread = true then M.l.received x false else (commonW X l x common s.1.1 s.2.1).list) := by
            unfold headList
            rw [show M.spread = p.H.spread from (hereL_keep X p.H x common h).2.2.1, ← hlist]
            rfl
          rw [hhl]
          have hkf : ∀ lst, kf (commonL X p.H x common) lst = kf (commonW X l x common s.1.1 s.2.1) lst := by
            intro lst
            rw [commonL_eq X hS x common s.1.1 s.2.1, ← commonW_nonces X l x common s.1.1 s.2.1 (by omega)]
          rw [hkf]
          set L1 := linkW X l x common s.1.1 s.2.1 with hL1
          set r1 := commonW X l x common s.1.1 s.2.1 with hr1
          have hLtr : L1.attempts = 0 := by rw [hSx.attempts]; exact hS.attempts ▸ htries
          have hL1seat : L1.party = l.party := hSx.party.trans hS.party.symm
          have hL1n : L1.n = l.n + 1 := (linkW_n X l x common s.1.1 s.2.1).1
          have hL1at : L1.runBelow = .inl e := (linkW_n X l x common s.1.1 s.2.1).2.1.trans hat
          have hL1seeds : L1.seeds = l.seeds := by
            show (linkW X l x common s.1.1 s.2.1).seeds = l.seeds
            unfold linkW keyedW; split_ifs <;> rfl
          have hcount0 : ar.transcript.past.length = l.n := hEI.count.trans hS.n.symm
          have hlen : c < s.1.1.links.length := by
            rcases List.getElem?_eq_some_iff.1 hl with ⟨hc', -⟩; exact hc'
          have hlenE : e < s.1.2.2.1.runs.length := by
            rcases List.getElem?_eq_some_iff.1 ha with ⟨he', -⟩; exact he'
          have hnamed : (runAfter ar r1 (privOf L1 x (badOf X l p.H x) []) (([] : List Pair).getD · 0)).own.1.named = M.streams := by
            have h0 : ar.transcript.past.length ≠ 0 := by omega
            show (if ar.transcript.past.length = 0 then _ else ar.own.1.named) = (hereL X p.H x common h).streams
            rw [if_neg h0]
            exact hEI.named.trans (hereL_keep' X p.H x common h).1.symm
          have hhanded : (runAfter ar r1 (privOf L1 x (badOf X l p.H x) []) (([] : List Pair).getD · 0)).own.1.received = M.received := by
            have h1 : ar.transcript.past.length ≠ 1 := by omega
            have hk0 : ar.transcript.task.slots = 0 := by
              have hm := hwd.2
              rw [hEI.task]
              cases hT : p.H.l.task with
              | keygen ρ => rfl
              | _ => rw [hT] at hm; simp [isMake] at hm
            have hk1 : (hereL X p.H x common h).l.task.slots = 0 := by show p.H.l.task.slots = 0; rw [← hEI.task]; exact hk0
            show ar.transcript.task.receives ar.transcript.past.length ar.own.1.received _ =
              (hereL X p.H x common h).l.task.receives 22 (hereL X p.H x common h).received ((hereL X p.H x common h).l.received x)
            simp only [Task.receives, hk0, hk1, if_true, if_neg h1, show (22 : ℕ) ≠ 1 by decide, if_false]
            exact hEI.received.trans (hereL_keep' X p.H x common h).2.1.symm
          have hdith : (runAfter ar r1 (privOf L1 x (badOf X l p.H x) []) (([] : List Pair).getD · 0)).own.2 = M.dither := by
            have h1 : ar.transcript.past.length ≠ 1 := by omega
            show (if ar.transcript.past.length = 1 then _ else ar.own.2) = (hereL X p.H x common h).dither
            rw [if_neg h1]
            exact hEI.dither.trans (hereL_keep' X p.H x common h).2.2.1.symm
          have hsecW : Secrets (safeW k X l x common s.2.1 s.2.2) L1 (hereL X p.H x common h) := by
            have hseed : h.seed = (s.1.2.2, s.2).2.2.1 (k.host l.party) := by rw [hS.party]; exact hH.seed
            exact secrets_after k X hS hSec hX.K h hseed x common s.1.1 (fun h0 => absurd h0 (by omega))
              (fun h0 => absurd h0 (by omega)) (partners_other l.task l.party (olds_news_nodup l.task hOk)) (fun _ => hseedlen)
          have hS1 : Same L1 M.l := same_taken hSx hLtr L1.taken M.l.taken
          have hSec1 : Secrets (wideSafe X (safeW k X l x common s.2.1 s.2.2) v) L1 M :=
            Secrets.wide X (Secrets.of_eq hsecW rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl :
              Secrets (safeW k X l x common s.2.1 s.2.2) L1 M) v
          have hbare1 : M.bare = false := (hereL_keep X p.H x common h).2.2.2.trans hbare
          have hopen1 : M.l.isOpen = true := hS.open'.symm.trans hopen
          have hseedlen1 : L1.party ∈ l.task.rounders → l.task.candidates ≤ L1.seeds.length := by rw [hL1seat, hL1seeds]; exact hseedlen
          have hclen : c < ({ s.1.1 with links := s.1.1.links.set c { l with isOpen := false } } : Wires G).links.length := by
            show c < (s.1.1.links.set c _).length
            rw [List.length_set]; exact hlen
          have hH' : HostIs k h p.H.l.party (s.1.2.2, safeW k X l x common s.2.1 s.2.2, s.2.2) f :=
            hostIs_safe k h _ (s.1.2.2, s.2) f _ hH (safeW_hedge k X l x common s.2.1 s.2.2)
          have hHost : HostIs k (h.aim 3).fresh.2 M.l.party (s.1.2.2, wideSafe X (safeW k X l x common s.2.1 s.2.2) v, s.2.2) ⟨u, f.i⟩ :=
            hostIs_wide k X h _ _ f v u hH' hG.1 hfeed hf
          have hreplies : ∀ n, ((runAfter ar r1 (privOf L1 x (badOf X l p.H x) []) (([] : List Pair).getD · 0)).transcript.reply n).sid =
              (M.reply n).sid ∧ ((runAfter ar r1 (privOf L1 x (badOf X l p.H x) []) (([] : List Pair).getD · 0)).transcript.reply n).word =
              (M.reply n).word := by
            intro n
            have hrc : commonL X p.H x common = { r1 with nonces := fun j => .inr (integer (x.bytes j)) } :=
              commonL_eq X hS x common s.1.1 s.2.1
            show ((r1 :: ar.transcript.past).reverse.getD (n - 1) {}).sid =
                ((commonL X p.H x common :: (hereL X p.H x common h).past).reverse.getD (n - 1) {}).sid ∧
              ((r1 :: ar.transcript.past).reverse.getD (n - 1) {}).word =
                ((commonL X p.H x common :: (hereL X p.H x common h).past).reverse.getD (n - 1) {}).word
            rw [(hereL_keep' X p.H x common h).2.2.2]
            exact replies_cons hEI.past (fun i => by simpa [Transcript.reply, Here.reply] using hEI.replies (i + 1)) r1 _
              (by rw [hrc]) (by rw [hrc]) (n - 1)
          refine early_flow k X ch out c e l.task L1 r1 _ _ (wideW X (safeW k X l x common s.2.1 s.2.2) v) s.1.2.2 ⟨u, f.i⟩ _
            (wideSafe X (safeW k X l x common s.2.1 s.2.2) v) s.2.2 ar _ M _ (h.aim 3).fresh.2 h _
            ha hhear (by rw [hL1seat, hL1n]; exact hNP _ _) hLt hL1at hLtr (by rw [hL1n]; omega) hS1 hSec1 hbare1 hOk hopen1
            hseedlen1 (by rw [hL1seat]; exact hseatIn) rfl rfl hnamed hhanded hdith ?_ ?_ hEI.party hEI.task hreplies
            hw0.1 hclen hlenE hHost ?_
          · show (_ :: ar.transcript.past).length = (_ :: (hereL X p.H x common h).past).length
            simp only [List.length_cons, hEI.past, (hereL_keep' X p.H x common h).2.2.2]
          · show (_ :: ar.transcript.past).length = M.l.n
            show _ = (hereL X p.H x common h).l.n
            rw [← hSx.n, hL1n, List.length_cons, hcount0]
          · intro κ hκ
            have hpass : PassAt l.task L1.party L1.n (.done κ : PreCommit G (PrepResult G)) := by rw [hL1n, hL1seat, ← hκ]; exact (hNP _ _).2
            have htk : takenOf l.task r1 L1.live = M.l.taken := by
              show _ = (fit G.point (hereL X p.H x common h).l.task.parties (hereL X p.H x common h).l.task.f (commonL X p.H x common).list).elim 0
                fun y => (List.range (hereL X p.H x common h).l.live).countP fun n => (y 0 n).1 = 1
              unfold takenOf; rw [hlist, ← hSx.live, ← hSx.t, hLt]
            have hE' : EndsK k.K l.task share d rest tail := by rw [hS.t]; exact hEE
            have hshare' : (s.1.2.2.2.share l.task M.l.party).getD 0 = share := by rw [hS.t]; exact hshare
            have hv : v = h.tape 0 := by
              have h0 := hH.reads 0 (by rw [hf]; simp)
              rw [hf] at h0; simpa using h0
            have hwide : (∃ ρ, l.task = .keygen ρ) → wideW X (safeW k X l x common s.2.1 s.2.2) v = M.wide := fun _ =>
              (wide_eq X h (safeW k X l x common s.2.1 s.2.2) v hv ⟨hH'.hedge.1, hH'.hedge.2 hfeed⟩).symm
            rw [hκ]
            rw [hκ] at hhear
            exact early_end k X ch out c e l.task L1 r1 _ _ (wideW X (safeW k X l x common s.2.1 s.2.2) v) s.1.2.2 ⟨u, f.i⟩ _
              (wideSafe X (safeW k X l x common s.2.1 s.2.2) v) s.2.2 ar κ M _ (h.aim 3).fresh.2 h _
              ha hhear hpass hLt hL1at hLtr hS1 hSec1 hbare1 hOk hopen1 hseedlen1 htk rfl rfl rfl hnamed hhanded hdith
              hEI.party hEI.task hw0.1 hw0.2 hclen hHost hE' hshare' hL hwide hreplies (by rw [hL1seat]; exact hseatIn)
        · rw [hmin] at hhear
          simp only [Option.elim] at hhear
          dsimp only
          rw [coreAt_reply_inl X ch e _ _ _ _ _ _ ar (.complaint j) ha hhear]
          by_cases htr0 : M.l.task.attempts = 0
          · simp only [if_pos htr0]
            right; right
            exact ⟨htr0, _, replyTail_other k X ch c l.task _ _ (.complaint j) (by intro B hB; cases hB) _ _ _⟩
          · simp only [if_neg htr0]
            refine ⟨le 1 (l.task.number j), ?_, ?_⟩
            · simp only [Line.leave, Bool.false_eq_true, if_false, hMt]
            · exact (replyTail_other k X ch c l.task _ _ (.complaint j) (by intro B hB; cases hB) _ _ _).trans (by rw [hLt])
    · obtain ⟨L'', hL''⟩ := hsrc hG
      rw [hL'']
      by_cases hT2 : M.lists = true ∧ (if M.spread = true then M.l.received x false else (commonW X l x common s.1.1 s.2.1).list)
          M.l.party ≠ M.l.last.entry M.l.party
      · rw [if_pos hT2] at hhear
        simp only [if_pos hT2]
        rw [coreAt_reply_inl X ch e _ _ _ _ _ _ ar .quiet ha hhear]
        right; left
        exact replyTail_other k X ch c l.task _ _ .quiet (by intro B hB; cases hB) _ _ _
      · rw [if_neg hT2] at hhear
        simp only [if_neg hT2]
        rcases hmin : ((M.echo.erase M.l.party).filter (· ∈ badOf X l p.H x)).min with _ | j
        · rw [hmin] at hhear
          simp only [Option.elim] at hhear
          dsimp only
          trivial
        · rw [hmin] at hhear
          simp only [Option.elim] at hhear
          dsimp only
          rw [coreAt_reply_inl X ch e _ _ _ _ _ _ ar (.complaint j) ha hhear]
          by_cases htr0 : M.l.task.attempts = 0
          · simp only [if_pos htr0]
            right; right
            exact ⟨htr0, _, replyTail_other k X ch c l.task _ _ (.complaint j) (by intro B hB; cases hB) _ _ _⟩
          · simp only [if_neg htr0]
            refine ⟨le 1 (l.task.number j), ?_, ?_⟩
            · simp only [Line.leave, Bool.false_eq_true, if_false, hMt]
            · exact (replyTail_other k X ch c l.task _ _ (.complaint j) (by intro B hB; cases hB) _ _ _).trans (by rw [hLt])
end Refine.MoulinMajorityFull
