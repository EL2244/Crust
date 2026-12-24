import Refine.MoulinHelped.Join.SettleEarlyWide
open MoulinMajority MoulinHelped
noncomputable section
namespace Refine.Helped
open Classical Finset Shared.Games Moulin.Proof Common
variable {G : Setup} {β : Type} (k : Kit G) (X : Tables) (ch : Pick)

set_option maxHeartbeats 1000000 in
theorem reply_early0 (hX : Fits k X) {s : OnState G} {c : ℕ} {p : Paused G β} {rest : Last (PrepResult G) → Run G β}
    (hM : MirrorE k.K s c p rest) {share : Vals} {tail : OutputShares → Last (Option ReadyBatch) → Run G β}
    (hE : EndsK k.K p.H.l.task share rest tail) (hshare : (s.1.2.2.2.share p.H.l.task p.H.l.party).getD 0 = share)
    (out : β → Option Bytes) (hL : ∀ keep, EndsL out keep PartySteps.done (tail keep)) (common private' : Bytes) (h : Host)
    (a : Option (Option Bytes)) (f : Feed) (hH : HostIs k h p.H.l.party (s.1.2.2, s.2) f) (hfeed : 1 ≤ f.u.length)
    (hw0 : s.1.2.2.1.tables = [] ∧ ∀ x ∈ s.1.2.2.1.committed, x.2 = 0) :
    ∃ kf lock, p.Early k.K kf lock rest ∧ Agree k out c
      (fun s' p' => MirrorE k.K s' c p' rest ∨ ∃ keep, MirrorL k.K s' c p' keep (serve keep) PartySteps.done (tail keep))
      (fun s' v H' => ∃ keep, EndsAt PartySteps.done (tail keep) c keep s' v H')
      (wireAt k X ch (.reply c common private') s.1.1 (s.1.2.2, s.2) f)
      (next X (Run.prog (Here.take0 k.K common private' >>= fun y => early k.K (kf y.1 y.2) >>= rest) p.H) ⟨h, a, none⟩) := by
  by_cases hwd0 : p.H.l.n = 22 ∧ isMake p.H.l.task = true
  · exact reply_early_wide0 k X ch hX hM hE hshare out hL common private' h a f hH hfeed hw0 hwd0
  obtain ⟨l, e, ar, kf, lock, hl, hS, hSec, hat, ha, hEI, hwait, hEarly, hlock, hblind, hNP, hOk, hopen, htries, hbare,
    hseedlen, hseatIn, hkemT⟩ := hM
  refine ⟨kf, lock, hEarly, ?_⟩
  have hEE := hE
  rw [wire_reply k X ch c common private' s.1.1 _ f l hl]
  have hd := ok_disjoint l.task hOk
  have hnd := olds_news_nodup l.task hOk
  have hent : ∀ fd ∈ l.fields, l.party ∈ fd.senders l.task → Msg.Alike k X ch
      { s.1.1 with links := s.1.1.links.set c { l with isOpen := false } } (s.1.2.2, s.2) f ⟨h, a, none⟩
      (l.entry l.last fd) (p.H.entry l.last fd) := by
    intro fd hfd hse
    refine Msg.alike_entry l p.H fd hS (fun j => (hSec.sent j).1) hSec.seeds (fun h1 j hj => hSec.runs (by omega) j hj) ?_ l.last
    intro by' hb hn c hc
    subst hb
    have hr := Msg.octets_late l by' hfd hn
    exact hSec.audited (by rw [hr] at hse; simpa [Field.senders, Finset.mem_sort] using hse) c hc
  have hk := fun x hx => cut_keys_early l p.H s.2.1 hSec hd htries common private' x hx
  by_cases hwd : l.n = 22 ∧ isMake p.H.l.task = true
  · exact absurd ⟨hS.n ▸ hwd.1, hwd.2⟩ hwd0
  · have hkem0 : ∀ x, l.cut common private' = some x → l.n = 0 → ∀ z ∈ x.ps,
        s.2.1.kems.getD (l.sent z.1.2).2 [] = List.ofFn (p.H.sent z.1.2).2 := by
      intro x hx h0 z hz
      obtain ⟨hfd, hsrc⟩ := cut_ps_src hx z hz
      rw [first_fields_keying l h0 htries] at hfd
      have hmem := sources_targets_first l.task hnd l.party z.1.2 z.1.1 hfd hsrc
      rw [← first_fields_keying l h0 htries] at hmem
      exact hkemT h0 z.1.2 hmem
    have hsec : ∀ x, l.cut common private' = some x → ¬ (l.n = 0 ∧ ¬ ∀ z ∈ x.ps, k.K.ct z.2) →
        Secrets (safeW k X l x common (s.1.2.2, s.2).2.1 (s.1.2.2, s.2).2.2) (linkW X l x common s.1.1 (s.1.2.2, s.2).2.1)
          (hereL X p.H x common h) := by
      intro x hx hc
      have hseed : h.seed = (s.1.2.2, s.2).2.2.1 (k.host l.party) := by rw [hS.party]; exact hH.seed
      exact secrets_after k X hS hSec hX.K h hseed x common s.1.1 (cover_first hx · htries hseatIn)
        (fun h0 => hkem0 x hx h0) (partners_other l.task l.party hnd) (fun _ => hseedlen)
    rcases take_join_plain' (X := X) k ch l p.H c e common private' s.1.1 (s.1.2.2, s.2) f h ⟨h, a, none⟩
      ⟨rfl, rfl, rfl⟩ hopen hS ⟨.inr htries, hEI.idle hS⟩ hent hk hat (Or.inl htries) hnd hwd hEI.first hsec (fun y => early k.K (kf y.1 y.2) >>= rest) with
      ⟨more, ee, L', hw1, hl1, hee⟩ | ⟨x, named, dd, hx, hc, hw1, hl1⟩
    · rw [hw1, hl1]
      exact ⟨by rcases hee with rfl | rfl <;> rfl, fun _ => closed_of_set _ _ _ _ rfl rfl⟩
    · rw [hw1, hl1]
      simp only [vaultAt_look]
      obtain ⟨y0, hy0, hecho, hlists, hspread, hlast⟩ := hEI.sent
      have hSx := same_after X hS (Or.inl htries) x common s.1.1 s.2.1 h
      have hlist : (commonL X p.H x common).list = (commonW X l x common s.1.1 s.2.1).list := by
        rw [commonL_eq X hS x common s.1.1 s.2.1]
      obtain ⟨hhear, hends⟩ := heard_join (X := X) ar
        (midHere l.n x (commonL X p.H x common) (hereL X p.H x common h) named dd (hereL X p.H x common h).wide) x
        (commonW X l x common s.1.1 s.2.1) (commonL X p.H x common) (badOf X l p.H x)
        (privOf (linkW X l x common s.1.1 s.2.1) x (badOf X l p.H x) named) ⟨h, a, none⟩
        hwait hy0 hEI.party (hecho.trans (hereL_keep X p.H x common h).1.symm)
        (hlists.trans (hereL_keep X p.H x common h).2.1.symm) (hspread.trans (hereL_keep X p.H x common h).2.2.1.symm) hlast rfl
        (by show (linkW X l x common s.1.1 s.2.1).received x false = _; rw [handed_same hSx x]; rfl) hlist
      have hun := (takeEnd_ends' X x (commonL X p.H x common) (badOf X l p.H x)
        (midHere l.n x (commonL X p.H x common) (hereL X p.H x common h) named dd (hereL X p.H x common h).wide)
        ⟨h, a, none⟩).2.symm.trans hends.2
      injection hun with hout hline
      rw [hout, hline]
      by_cases hT2 : (midHere l.n x (commonL X p.H x common) (hereL X p.H x common h) named dd (hereL X p.H x common h).wide).lists = true ∧
          (if (midHere l.n x (commonL X p.H x common) (hereL X p.H x common h) named dd (hereL X p.H x common h).wide).spread = true
            then (midHere l.n x (commonL X p.H x common) (hereL X p.H x common h) named dd (hereL X p.H x common h).wide).l.received x false
            else (commonW X l x common s.1.1 s.2.1).list)
            (midHere l.n x (commonL X p.H x common) (hereL X p.H x common h) named dd (hereL X p.H x common h).wide).l.party ≠
          (midHere l.n x (commonL X p.H x common) (hereL X p.H x common h) named dd (hereL X p.H x common h).wide).l.last.entry
            (midHere l.n x (commonL X p.H x common) (hereL X p.H x common h) named dd (hereL X p.H x common h).wide).l.party
      · rw [if_pos hT2] at hhear
        simp only [if_pos hT2]
        rw [coreAt_reply_inl X ch e _ _ _ 0 _ f ar .quiet ha hhear]
        exact ⟨replyTail_other k X ch c l.task _ _ .quiet (by intro B hB; cases hB) _ _ _,
          fun _ => replyTail_other_closed k X ch c l.task _ _ .quiet (by intro B hB; cases hB) _ _ _⟩
      · rw [if_neg hT2] at hhear
        simp only [if_neg hT2]
        have hstop : (lineL X h ⟨h, a, none⟩ p.H x).stopped = false := rfl
        have hLt : (linkW X l x common s.1.1 s.2.1).task = l.task := (linkW_n X l x common s.1.1 s.2.1).2.2
        set H1 := midHere l.n x (commonL X p.H x common) (hereL X p.H x common h) named dd (hereL X p.H x common h).wide
          with hH1
        have hH1t : H1.l.task = l.task := hS.t.symm
        rcases hmin : ((H1.echo.erase H1.l.party).filter (· ∈ badOf X l p.H x)).min with _ | j
        · rw [hmin] at hhear
          simp only [Option.elim] at hhear
          dsimp only
          have hkf : ∀ lst, kf (commonL X p.H x common) lst = kf (commonW X l x common s.1.1 s.2.1) lst := by
            intro lst
            rw [commonL_eq X hS x common s.1.1 s.2.1]
            by_cases hn0 : l.n = 0
            · exact hblind hn0 _ _ _
            · rw [← commonW_nonces X l x common s.1.1 s.2.1 hn0]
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
          have hpast : (lineL X h ⟨h, a, none⟩ p.H x).past = [] := rfl
          have hhost : (lineL X h ⟨h, a, none⟩ p.H x).host = h := rfl
          have hcount0 : ar.transcript.past.length = l.n := hEI.count.trans hS.n.symm
          have hlen : c < s.1.1.links.length := by
            rcases List.getElem?_eq_some_iff.1 hl with ⟨hc', -⟩; exact hc'
          have hlenE : e < s.1.2.2.1.runs.length := by
            rcases List.getElem?_eq_some_iff.1 ha with ⟨he', -⟩; exact he'
          have hnamed : (runAfter ar r1 (privOf L1 x (badOf X l p.H x) named) (fun x => dd.getD x 0)).own.1.named = H1.named := by
            show (if ar.transcript.past.length = 0 then _ else ar.own.1.named) = (if l.n = 0 then _ else (hereL X p.H x common h).named)
            rw [hcount0]; split_ifs
            · rfl
            · exact hEI.named.trans (hereL_keep' X p.H x common h).1.symm
          have hhanded : (runAfter ar r1 (privOf L1 x (badOf X l p.H x) named) (fun x => dd.getD x 0)).own.1.received = H1.handed := by
            show ar.transcript.task.receives ar.transcript.past.length ar.own.1.received (privOf L1 x (badOf X l p.H x) named).received =
              (hereL X p.H x common h).l.task.receives l.n (hereL X p.H x common h).handed ((hereL X p.H x common h).l.received x)
            rw [hcount0]
            congr 1
            · exact hEI.task.trans (by rfl)
            · exact hEI.handed.trans (hereL_keep' X p.H x common h).2.1.symm
            · exact handed_same hSx x
          have hdith : (runAfter ar r1 (privOf L1 x (badOf X l p.H x) named) (fun x => dd.getD x 0)).own.2 = H1.dith := by
            show (if ar.transcript.past.length = 1 then _ else ar.own.2) = (if l.n = 1 then _ else (hereL X p.H x common h).dith)
            rw [hcount0]; split_ifs
            · rfl
            · exact hEI.dith.trans (hereL_keep' X p.H x common h).2.2.1.symm
          have hS1 : Same L1 H1.l := same_taken hSx hLtr L1.taken H1.l.taken
          have hSec1 : Secrets (safeW k X l x common s.2.1 s.2.2) L1 H1 :=
            Secrets.of_eq (hsec x hx hc) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
          have hbare1 : H1.bare = false := (hereL_keep X p.H x common h).2.2.2.trans hbare
          have hopen1 : H1.l.isOpen = true := hS.open'.symm.trans hopen
          have hlong1 : H1.l.fast = false := by rw [← hS1.short, ← hEI.long, ← hS.short]; exact linkW_short X l x common _ _
          have hseedlen1 : L1.party ∈ l.task.rounders → l.task.candidates ≤ L1.seeds.length := by rw [hL1seat, hL1seeds]; exact hseedlen
          have hclen : c < ({ s.1.1 with links := s.1.1.links.set c { l with isOpen := false } } : Wires G).links.length := by
            show c < (s.1.1.links.set c _).length
            rw [List.length_set]; exact hlen
          have hHost : HostIs k h H1.l.party (s.1.2.2, safeW k X l x common s.2.1 s.2.2, s.2.2) f :=
            ⟨hH.seed, (safeW_hedge k X l x common s.2.1 s.2.2).trans hH.hedge, hH.reads⟩
          have hreplies : ∀ n, ((runAfter ar r1 (privOf L1 x (badOf X l p.H x) named) (fun x => dd.getD x 0)).transcript.reply n).sid =
              (H1.reply n).sid ∧ ((runAfter ar r1 (privOf L1 x (badOf X l p.H x) named) (fun x => dd.getD x 0)).transcript.reply n).word =
              (H1.reply n).word := by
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
          have hrid1 := rid_after X p.H x common h l.n named dd (hereL X p.H x common h).wide hS.n (hEI.past.symm.trans hEI.count) hEI.rid
          refine early_flow k X ch out c e l.task L1 r1 _ _ 0 s.1.2.2 f _ (safeW k X l x common s.2.1 s.2.2) s.2.2 ar _ H1 _ h h
            ha hhear (by rw [hL1seat, hL1n]; exact hNP _ _) hLt hL1at hLtr (by rw [hL1n]; omega) hS1 hSec1 hbare1 hOk hopen1
            hseedlen1 (by rw [hL1seat]; exact hseatIn) hpast hhost hnamed hhanded hdith ?_ ?_ hEI.party hEI.task hreplies
            hrid1 hw0.1 hclen hlenE hHost hlong1 ?_
          · show (_ :: ar.transcript.past).length = (_ :: (hereL X p.H x common h).past).length
            simp only [List.length_cons, hEI.past, (hereL_keep' X p.H x common h).2.2.2]
          · show (_ :: ar.transcript.past).length = H1.l.n
            show _ = (hereL X p.H x common h).l.n
            rw [← hSx.n, hL1n, List.length_cons, hcount0]
          · intro κ hκ
            have hpass : PassAt l.task L1.party L1.n (.done κ : PreCommit G (PrepResult G)) := by rw [hL1n, hL1seat, ← hκ]; exact (hNP _ _).2
            have htk : takenOf l.task r1 L1.live = H1.l.taken := by
              show _ = (fit G.point (hereL X p.H x common h).l.task.parties (hereL X p.H x common h).l.task.f (commonL X p.H x common).list).elim 0
                fun y => (List.range (hereL X p.H x common h).l.live).countP fun n => (y 0 n).1 = 1
              unfold takenOf; rw [hlist, ← hSx.live, ← hSx.t, hLt]
            have hE' : EndsK k.K l.task share rest tail := by rw [hS.t]; exact hEE
            have hshare' : (s.1.2.2.2.share l.task H1.l.party).getD 0 = share := by rw [hS.t]; exact hshare
            have hwide : (∃ ρ, l.task = .keygen ρ) → (0 : Vals) = H1.wide := by
              rintro ⟨ρ, hρ⟩
              have h23 : L1.n = 23 := by
                have := hpass.2.1; rw [hρ] at this; exact this rfl
              exact absurd ⟨by omega, by rw [← hS.t, hρ]; rfl⟩ hwd
            rw [hκ]
            rw [hκ] at hhear
            exact early_end k X ch out c e l.task L1 r1 _ _ 0 s.1.2.2 f _ (safeW k X l x common s.2.1 s.2.2) s.2.2 ar κ H1 _ h h
              ha hhear hpass hLt hL1at hLtr hS1 hSec1 hbare1 hOk hopen1 hseedlen1 htk hpast hhost hstop hnamed hhanded hdith
              hEI.party hEI.task hw0.1 hw0.2 hclen hHost hE' hshare' hL hwide hreplies (by rw [hL1seat]; exact hseatIn) hrid1 hlong1
        · rw [hmin] at hhear
          simp only [Option.elim] at hhear
          dsimp only
          rw [coreAt_reply_inl X ch e _ _ _ 0 _ f ar (.complaint j) ha hhear]
          by_cases htr0 : H1.l.task.attempts = 0
          · simp only [if_pos htr0]
            exact ⟨⟨_, replyTail_other k X ch c l.task _ _ (.complaint j) (by intro B hB; cases hB) _ _ _⟩,
              fun _ => replyTail_other_closed k X ch c l.task _ _ (.complaint j) (by intro B hB; cases hB) _ _ _⟩
          · simp only [if_neg htr0]
            refine ⟨⟨le 1 (l.task.number j), ?_, ?_⟩, fun _ => replyTail_other_closed k X ch c l.task _ _ (.complaint j) (by intro B hB; cases hB) _ _ _⟩
            · simp only [Line.leave, Bool.false_eq_true, if_false, hH1t]
            · exact (replyTail_other k X ch c l.task _ _ (.complaint j) (by intro B hB; cases hB) _ _ _).trans (by rw [hLt])

/-- A reply at a link before its commit point carries the mirror to the next wait, or ends as the game's link does. -/
theorem reply_early' (hX : Fits k X) {s : OnState G} {c : ℕ} {p : Paused G β} {rest : Last (PrepResult G) → Run G β}
    (hM : MirrorE k.K s c p rest) {share : Vals} {tail : OutputShares → Last (Option ReadyBatch) → Run G β}
    (hE : EndsK k.K p.H.l.task share rest tail) (hshare : (s.1.2.2.2.share p.H.l.task p.H.l.party).getD 0 = share)
    (out : β → Option Bytes) (hL : ∀ keep, EndsL out keep PartySteps.done (tail keep)) (common private' : Bytes) (h : Host)
    (a : Option (Option Bytes)) (f : Feed) (hH : HostIs k h p.H.l.party (s.1.2.2, s.2) f) (hfeed : 1 ≤ f.u.length)
    (hw0 : s.1.2.2.1.tables = [] ∧ ∀ x ∈ s.1.2.2.1.committed, x.2 = 0) :
    Agree k out c
      (fun s' p' => MirrorE k.K s' c p' rest ∨ ∃ keep, MirrorL k.K s' c p' keep (serve keep) PartySteps.done (tail keep))
      (fun s' v H' => ∃ keep, EndsAt PartySteps.done (tail keep) c keep s' v H')
      (wireAt k X ch (.reply c common private') s.1.1 (s.1.2.2, s.2) f)
      (next X (p.prog (some (common, private'))) ⟨h, a, none⟩) := by
  obtain ⟨kf, lock, hEa, hA⟩ := reply_early0 k X ch hX hM hE hshare out hL common private' h a f hH hfeed hw0
  rcases paused_reply_early0 k X p kf lock rest hEa common private' ⟨h, a, none⟩ with ⟨L', e'⟩ | e'
  · rw [e']; exact agree_spent _ _
  · rw [e']; exact hA
end Refine.Helped
