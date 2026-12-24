import Refine.MoulinMajorityFull.Proof.JoinPointsJoin
import Refine.MoulinMajorityFull.Proof.JoinSettleLateReply
import Refine.MoulinMajorityFull.Proof.LocalCode
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Common
variable {G : Setup} {α β γ : Type} (X : Tables)

section Join
variable (k : Kit G) (ch : Pick)

theorem wire_hent (l : Link G) (H : Here G) (hS : Same l H.l) (c : ℕ) (common private' : Bytes) (x : Cut G)
    (hx : l.cut common private' = some x) (w : Wires G) (b : GameState G × Safe G × KemState G) (f : Feed) (L : Line)
    (hentA : ∀ fd ∈ l.fields, l.party ∈ fd.senders l.task → Msg.Alike k X ch { w with links := w.links.set c { l with isOpen := false } }
      b f L (l.entry l.last fd) (H.entry l.last fd))
    (hT2 : ∀ y, x.listed H.l.party = some y → ∃ L₁, exec X (H.entry H.l.last y.1).run L = (.ok (.ok y.2), L₁)) :
    ∀ y, x.listed l.party = some y → ∃ e, Msg.runW k X ch (l.entry l.last y.1)
      { w with links := w.links.set c { l with isOpen := false } } b f =
        ((some e, { w with links := w.links.set c { l with isOpen := false } }), b, f) ∧ y.2 = e := by
  intro y hy
  obtain ⟨e, he1, he2⟩ := hentA y.1 (listed_sends hx hy).1 (listed_sends hx hy).2
  obtain ⟨L₁, h3⟩ := hT2 y (by rw [← hS.party]; exact hy)
  rw [← hS.last, he2] at h3
  simp only [Prod.mk.injEq, Exit.ok.injEq, Except.ok.injEq] at h3
  exact ⟨e, he1, h3.1.symm⟩

theorem reply_late_points (_hX : Fits k X) {s : OnState G} {c : ℕ} {p : Paused G β} {keep : OutputShares} {d : Duty G} {γ : Type}
    {fin : γ → PostCommit G (Option ReadyBatch)} {rest : Last γ → Run G β} (hM : MirrorL k.K s c p keep (serve d keep) fin rest)
    (out : β → Option Bytes) (hL : EndsL out fin rest) (common private' : Bytes) (n : ℕ) (h : Host)
    (a : Option (Option Bytes)) (f : Feed) (_hH : HostIs k h p.H.l.party (s.1.2.2, s.2) f) :
    PointsIn X (p.prog (some (common, private', n))) ⟨[], some h, [], none, a, false⟩
      (wireAtT k X ch (.reply c common private') s.1.1 (s.1.2.2, s.2) f).2 := by
  intro z hz hr
  obtain ⟨l, e, ar, kf, lock, hl, hS, hSec, hat, ha, hLI, hwait, hLate, hlock, hOk, hopen, hn2, hn23, hbare, htaken,
    hseedlen, hlive⟩ := hM
  rw [paused_reply k p lock keep (serve d keep) kf rest hLate common private' n, take_eq, LawfulMonad.bind_assoc,
    lTests_bind] at hz
  obtain ⟨x, hcut, hT2, L₁, bad, L₂, -, hbad, hL₂, hz1⟩ := lTests_points X common private' _ p.H _ rfl hz hr
  have hx : l.cut common private' = some x := by
    rw [hbare, cutAt_false, ← cut_eq hS] at hcut; exact hcut
  rw [wireAtT_reply k X ch c common private' s.1.1 _ f l hl]
  have hd := ok_disjoint l.task hOk
  have hentA : ∀ fd ∈ l.fields, l.party ∈ fd.senders l.task → Msg.Alike k X ch
      { s.1.1 with links := s.1.1.links.set c { l with isOpen := false } } (s.1.2.2, s.2) f ⟨[], some h, [], none, a, false⟩
      (l.entry l.last fd) (p.H.entry l.last fd) := by
    intro fd hfd hse
    refine Msg.alike_entry l p.H fd hS (fun j => (hSec.sent j).1) hSec.seeds (fun h1 j hj => hSec.runs (by omega) j hj) ?_ l.last
    intro by' hb hn c hc
    subst hb
    have hr := Msg.octets_late l by' hfd hn
    exact hSec.audited (by rw [hr] at hse; simpa [Field.senders, Finset.mem_sort] using hse) c hc
  have hentW := wire_hent X k ch l p.H hS c common private' x hx s.1.1 (s.1.2.2, s.2) f _ hentA hT2
  have hk : ∀ y ∈ x.ps, TagsIn y.1.1 → (s.1.2.2, s.2).2.1.pairs.getD (l.keys y.1.2) [] = p.H.keys y.1.2 :=
    cut_keys l p.H s.2.1 hSec hd (by omega) common private' x hx
  rcases headRest_points X common p.H x bad _ L₂ hz1 hr with ⟨h2, ht2, rfl⟩ | ⟨y, H', L', hexec, hz2⟩
  · have hw := reply_audit k X ch l p.H c common private' s.1.1 (s.1.2.2, s.2) f hopen x hx hentW hk
      ⟨by rw [hS.n]; exact h2, by rw [hS.t]; exact ht2⟩
    rwa [hS.sid] at hw
  · have hn0 : l.n ≠ 0 := by omega
    have hnH : p.H.l.n ≠ 0 := by rw [← hS.n]; exact hn0
    have hhe := (headRest_ends X common p.H x bad L₂).1
    rw [hhe] at hexec
    simp only [headOut] at hexec
    by_cases hT2v : headT2 X common p.H x
    · rw [if_pos hT2v] at hexec; simp at hexec
    rw [if_neg hT2v] at hexec
    rcases hmin : ((p.H.echo.erase p.H.l.party).filter (· ∈ bad)).min with _ | j
    swap
    · simp only [hmin] at hexec; split_ifs at hexec <;> simp at hexec
    simp only [hmin, Prod.mk.injEq, Exit.ok.injEq, Except.ok.injEq] at hexec
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hexec
    have h2y : 2 ≤ p.H.l.n := by rw [← hS.n]; exact hn2
    have htl : (headLink X common p.H x).task = l.task := by rw [hS.t]; rfl
    have hwy : ¬ (p.H.l.n = 22 ∧ ({ p.H with l := headLink X common p.H x } : Here G).l.task matches .keygen _) := by
      rintro ⟨h22, hmk⟩
      have hmk' : (l.task matches .keygen _) = true := by rw [← htl]; exact hmk
      have := hn23 hmk'; rw [← hS.n] at h22; omega
    have hq := party_quiet k.K ⟨p.H.l.n, x, commonL X p.H x common, headList X common p.H x⟩
      { p.H with l := headLink X common p.H x } h2y hwy
    rw [pointsAsked_run_bind] at hz2
    rw [show Run.prog (Here.takeTail k.K ⟨p.H.l.n, x, commonL X p.H x common, headList X common p.H x⟩)
      { p.H with l := headLink X common p.H x } = _ from hq, pointsAsked_pure, exec_pure, List.nil_append] at hz2
    dsimp only at hz2
    rw [pointsAsked_run_bind] at hz2
    rcases List.mem_append.1 hz2 with hz3 | hz3
    · have hlp := pointsIn_late X k.K d keep _ _ L₂ hL₂ z hz3 hr
      have hbad' : bad = ((x.ps.filter (tagFails X l p.H x)).map (·.1.2)).toFinset := by
        rw [hbare] at hbad
        have hsp := (spoiled_ends X l p.H x hS L₁).1
        simp only [Bool.false_eq_true, if_false] at hbad
        rw [hsp] at hbad
        simp only [Prod.mk.injEq, Exit.ok.injEq, Except.ok.injEq] at hbad
        exact hbad.1.symm
      subst hbad'
      have hl1 : (linkW X l x common s.1.1 s.2.1).runBelow = .inr e := by
        rw [← hat]; unfold linkW keyedW; split <;> rfl
      have hS1 := same_after X hS (Or.inr htaken) x common s.1.1 s.2.1 h
      have hhere : (hereL X p.H x common h).l = headLink X common p.H x := by rw [hereL_of_ne X p.H x common h hnH]; rfl
      rw [hhere] at hS1
      have hcw : commonW X l x common s.1.1 s.2.1 = commonL X p.H x common := commonW_eq X hS x common s.1.1 s.2.1 hn0
      obtain ⟨⟨sn, bd⟩, hhead, hecho, hlists, hspread, hlast⟩ := hLI.sent
      have hheard := heard_eq ar (commonW X l x common s.1.1 s.2.1)
        ⟨fun _ => none, (linkW X l x common s.1.1 s.2.1).received x, ((x.ps.filter (tagFails X l p.H x)).map (·.1.2)).toFinset⟩
        hwait hhead
      have hhand : (linkW X l x common s.1.1 s.2.1).received x = (headLink X common p.H x).received x := received_same hS1 x
      have hlst : (if sn.spread then (linkW X l x common s.1.1 s.2.1).received x false else (commonW X l x common s.1.1 s.2.1).list)
          = headList X common p.H x := by
        rw [hspread, hhand, hcw]; rfl
      have hT2v' : ¬ (sn.lists = true ∧ headList X common p.H x p.H.l.party ≠ p.H.l.last.entry p.H.l.party) := by
        rw [hlists]; exact hT2v
      have hmin' : ((p.H.echo.erase p.H.l.party).filter (· ∈ ((x.ps.filter (tagFails X l p.H x)).map (·.1.2)).toFinset)).min = none := hmin
      have hstep := late_step_pts k X ch (linkW X l x common s.1.1 s.2.1) (commonW X l x common s.1.1 s.2.1)
        ⟨fun _ => none, (linkW X l x common s.1.1 s.2.1).received x, ((x.ps.filter (tagFails X l p.H x)).map (·.1.2)).toFinset⟩
        e hl1 { s.1.1 with links := s.1.1.links.set c { l with isOpen := false } }
        (s.1.2.2, safeW k X l x common s.2.1 s.2.2, s.2.2) f ar ha
        (kf (commonL X p.H x common) (headList X common p.H x) >>= fin) (by
          rw [hheard]
          dsimp only
          have hlast' : bd = p.H.l.last := hlast
          have hecho' : sn.echo = p.H.echo := hecho
          rw [hlst, hLI.party, hlast', hecho', hmin', hcw]
          rw [if_neg hT2v']
          rfl)
      refine reply_step_sub k X ch l p.H c common private' s.1.1 (s.1.2.2, s.2) f hopen x hx hentW hk
        (fun h0 => hn0 h0.1) ?_
      rw [hstep]
      apply lateHeadPts_bind_sub
      exact late_pts_sub X d keep _ _ _ _ _ z hlp hr
    · rcases he : exec X (Run.prog (late k.K keep (serve d keep) (kf (commonL X p.H x common) (headList X common p.H x)))
          _) L₂ with ⟨(e' | ⟨v, H3⟩) | _ | _, L3⟩ <;> rw [he] at hz3
      all_goals first
        | exact absurd hz3 List.not_mem_nil
        | (obtain ⟨v', H4, hrv, -⟩ := hL.2 v H3
           dsimp only at hz3
           rw [show Run.prog (rest v) H3 = _ from hrv, pointsAsked_pure] at hz3
           exact absurd hz3 List.not_mem_nil)
end Join
end Refine.MoulinMajorityFull
