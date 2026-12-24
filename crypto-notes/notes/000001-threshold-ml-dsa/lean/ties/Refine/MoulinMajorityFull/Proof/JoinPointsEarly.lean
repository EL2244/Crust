import Refine.MoulinMajorityFull.Proof.JoinPointsLate
import Refine.MoulinMajorityFull.Proof.JoinPointsLocalTail
import Refine.MoulinMajorityFull.Proof.JoinPointsMirror
import Refine.MoulinMajorityFull.Proof.JoinSettleEarlyBase
import Refine.MoulinMajorityFull.Proof.JoinSettleEarlyHelp
import Refine.MoulinMajorityFull.Proof.JoinSettleEarlySendCase
import MoulinMajority.Proof.Simulation.ShapeDigest
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Common
variable {G : Setup} {α β γ : Type} (X : Tables) (k : Kit G) (ch : Pick)

theorem tail_keyed_ok (K : Kem) (y : Landing G) (H : Here G) (l : Line) (h0 : y.n = 0) (hb : H.bare = false)
    {z : Point} (hz : z ∈ pointsAsked X (Run.prog (Here.takeTail K y) H) l) (hr : Risky z) :
    ∃ H₀ l₀, exec X (H.keyed K y.x).run l = (.ok (.ok H₀), l₀) ∧ keyedAt X K y H l = (H₀, l₀) := by
  unfold Here.takeTail at hz
  rw [pointsAsked_run_bind, run_get, pointsAsked_pure, exec_pure, List.nil_append] at hz
  dsimp only at hz
  rw [if_pos ⟨h0, hb⟩] at hz
  obtain ⟨a, l₁, he, -⟩ := mem_points_lift_bind X _ _ H l (allQ_keyed H [] K y.x) hz hr
  refine ⟨a, l₁, he, ?_⟩
  unfold keyedAt
  rw [if_pos ⟨h0, hb⟩, run_lift]
  simp only [ExceptT.run_map]
  rw [exec_map, he]
  rfl

theorem keyedL_runs_keys (H : Here G) (l' : Link G) (x : Cut G) (h : Host) (ht : l'.task = H.l.task) (hs : l'.party = H.l.party)
    (hr : l'.sid = H.l.sid) (hp : l'.parts = H.l.parts) :
    (keyedL X { H with l := l' } x h).runs = (keyedL X H x h).runs ∧ (keyedL X { H with l := l' } x h).keys = (keyedL X H x h).keys := by
  obtain ⟨Hl, Hk, Hr, Hs, Hse, Hn, Hh, Hd, He, Hli, Hsp, Hpa, Hw, Hre, Hb⟩ := H
  obtain ⟨s1, t1, p1, a1, f1, k1, n1, r1, d1, nu1, se1, sn1, ru1, ap1, nn1, st1, tr1, li1, ta1, la1, au1, o1⟩ := l'
  simp only at ht hs hr hp
  subst ht hs hr hp
  constructor <;> rfl

theorem reply_early_points (hX : Fits k X) {s : OnState G} {c : ℕ} {p : Paused G β} {rest : Last (PrepResult G) → Run G β}
    (hM : MirrorE0 k.K s c p rest) (common private' : Bytes) (n : ℕ) (h : Host) (a : Option (Option Bytes)) (f : Feed)
    (hH : HostIs k h p.H.l.party (s.1.2.2, s.2) f) (hnw : ¬ (p.H.l.n = 22 ∧ isMake p.H.l.task = true))
    (hrest : ∀ e H l, l.past = [] → ∀ z ∈ pointsAsked X (Run.prog (rest e) H) l, ¬ Risky z) :
    PointsIn X (p.prog (some (common, private', n))) ⟨[], some h, [], none, a, false⟩
      (wireAtT k X ch (.reply c common private') s.1.1 (s.1.2.2, s.2) f).2 := by
  intro z hz hr
  obtain ⟨l, e, ar, kf, lock, hl, hS, hSec, hat, ha, hEI, hwait, hEarly, hlock, hblind, hNP, hOk, hopen, htries, hbare,
    hseedlen, hseatIn, hkemT⟩ := hM
  rw [paused_reply_early k p kf lock rest hEarly common private' n, take_eq, LawfulMonad.bind_assoc, lTests_bind] at hz
  obtain ⟨x, hcut, hT2, L₁, bad, L₂, hL₁, hbad, hL₂, hz1⟩ := lTests_points X common private' _ p.H _ rfl hz hr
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
    cut_keys_early l p.H s.2.1 hSec hd htries common private' x hx
  rcases headRest_points X common p.H x bad _ L₂ hz1 hr with ⟨h2, ht2, rfl⟩ | ⟨y, H', L', hexec, hz2⟩
  · have hw := reply_audit k X ch l p.H c common private' s.1.1 (s.1.2.2, s.2) f hopen x hx hentW hk
      ⟨by rw [hS.n]; exact h2, by rw [hS.t]; exact ht2⟩
    rwa [hS.sid] at hw
  · have hhe := (headRest_ends X common p.H x bad L₂).1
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
    set y0 : Landing G := ⟨p.H.l.n, x, commonL X p.H x common, headList X common p.H x⟩ with hy0
    set H0 : Here G := { p.H with l := headLink X common p.H x } with hH0
    rw [pointsAsked_run_bind] at hz2
    rcases List.mem_append.1 hz2 with hz3 | hz3
    · have hL₁0 : L₁ = ⟨[], some h, [], none, a, false⟩ := by
        rcases hL₁ with rfl | ⟨y, hy, hey⟩
        · rfl
        · obtain ⟨a', -, ha'⟩ := hentA y.1 (listed_sends hx (by rw [hS.party]; exact hy)).1
            (listed_sends hx (by rw [hS.party]; exact hy)).2
          rw [hS.last] at ha'
          rw [ha'] at hey
          simp only [Prod.mk.injEq] at hey
          exact hey.2.symm
      subst hL₁0
      have hsp := (spoiled_ends X l p.H x hS ⟨[], some h, [], none, a, false⟩).1
      rw [hbare] at hbad
      simp only [Bool.false_eq_true, if_false] at hbad
      rw [hsp] at hbad
      simp only [Prod.mk.injEq, Exit.ok.injEq, Except.ok.injEq] at hbad
      obtain ⟨rfl, rfl⟩ := hbad
      have htp := pointsIn_takeTail X k.K _ _ _ z hz3 hr
      simp only [tailPts, List.mem_append] at htp
      have hnd := olds_news_nodup l.task hOk
      have hl1 : (linkW X l x common s.1.1 s.2.1).runBelow = .inl e := (linkW_n X l x common s.1.1 s.2.1).2.1.trans hat
      have hl1n : (linkW X l x common s.1.1 s.2.1).n = l.n + 1 := (linkW_n X l x common s.1.1 s.2.1).1
      have hSx := same_after X hS (Or.inl htries) x common s.1.1 s.2.1 h
      have hhl : (hereL X p.H x common h).l = headLink X common p.H x := by
        unfold hereL headLink; split_ifs <;> rfl
      rw [hhl] at hSx
      rcases htp with (h0 | h1) | hw
      · by_cases hn0 : p.H.l.n = 0
        · rw [if_pos hn0] at h0
          obtain ⟨H₀, l₀, hke, hka⟩ := tail_keyed_ok X k.K y0 H0 ⟨[], some h, [], none, a, false⟩ hn0 hbare hz3 hr
          rw [hka] at h0
          dsimp only at h0
          have hke2 := keyed_ends X k.K H0 x h ⟨[], some h, [], none, a, false⟩ ⟨rfl, rfl, rfl⟩
          by_cases hct : ∀ z ∈ x.ps, k.K.ct z.2
          · have e1 := (hke2.1 hct).1
            rw [e1] at hke
            simp only [Prod.mk.injEq, Exit.ok.injEq, Except.ok.injEq] at hke
            obtain ⟨rfl, -⟩ := hke
            have hl0 : l.n = 0 := by rw [hS.n]; exact hn0
            have hkem0 : ∀ z ∈ x.ps, s.2.1.kems.getD (l.sent z.1.2).2 [] = List.ofFn (p.H.sent z.1.2).2 := by
              intro z hz
              obtain ⟨hfd, hsrc⟩ := cut_ps_src hx z hz
              rw [first_fields_keygen l hl0 htries] at hfd
              have hmem := sources_targets_first l.task hnd l.party z.1.2 z.1.1 hfd hsrc
              rw [← first_fields_keygen l hl0 htries] at hmem
              exact hkemT hl0 z.1.2 hmem
            have hsec := secrets_after k X (b := (s.1.2.2, s.2)) hS hSec hX.K h (by rw [hS.party]; exact hH.seed) x common
              s.1.1 (cover_first hx · htries hseatIn) (fun _ => hkem0) (partners_other l.task l.party hnd) (fun _ => hseedlen)
            have hrk := keyedL_runs_keys X { p.H with l := stepped X p.H.l x common } (headLink X common p.H x) x h rfl rfl rfl rfl
            have hhr : (hereL X p.H x common h).runs = (keyedL X H0 x h).runs ∧
                (hereL X p.H x common h).keys = (keyedL X H0 x h).keys := by
              unfold hereL; simp only [hn0, if_true]; exact ⟨hrk.1.symm, hrk.2.symm⟩
            obtain ⟨restW, hstep⟩ := step_pts k X ch (linkW X l x common s.1.1 s.2.1) (commonW X l x common s.1.1 s.2.1)
              ⟨fun _ => none, (linkW X l x common s.1.1 s.2.1).received x, ((x.ps.filter (tagFails X l p.H x)).map (·.1.2)).toFinset⟩
              e hl1 { s.1.1 with links := s.1.1.links.set c { l with isOpen := false } }
              (s.1.2.2, safeW k X l x common s.2.1 s.2.2, s.2.2) f
            refine reply_step_sub k X ch l p.H c common private' s.1.1 (s.1.2.2, s.2) f hopen x hx hentW hk
              (fun h0' => h0'.2 hct) ?_
            rw [hstep]
            apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_left
            rw [if_pos (by rw [hl1n, hl0])]
            have hLt : (linkW X l x common s.1.1 s.2.1).task = l.task := (linkW_n X l x common s.1.1 s.2.1).2.2
            have hnd1 : ((linkW X l x common s.1.1 s.2.1).task.partyList ++ (linkW X l x common s.1.1 s.2.1).task.receiverList).Nodup := by
              rw [hLt]; exact hnd
            rw [namedPts_congr _ _ _ (hereL X p.H x common h).runs _ (hereL X p.H x common h).keys _
              (fun o ho => hsec.runs (by rw [hl1n]; omega) o ho)
              (fun o ho => (hsec.keys o ((List.Nodup.mem_erase_iff hnd1).1 ho).2 ((List.Nodup.mem_erase_iff hnd1).1 ho).1
                (Or.inl (by rw [hl1n]; omega))).1), hhr.1, hhr.2, hSx.t, hSx.party, hSx.sid]
            exact h0
          · obtain ⟨L', hL'⟩ := hke2.2 hct
            rw [hL'.1] at hke
            simp at hke
        · rw [if_neg hn0] at h0; exact absurd h0 List.not_mem_nil
      · by_cases hn1 : p.H.l.n = 1
        · rw [if_pos hn1] at h1
          have hn0' : ¬ (y0.n = 0 ∧ H0.bare = false) := fun hc => by have := hc.1; simp only [hy0] at this; omega
          have hkat : keyedAt X k.K y0 H0 ⟨[], some h, [], none, a, false⟩ = (H0, ⟨[], some h, [], none, a, false⟩) := by
            unfold keyedAt; rw [if_neg hn0', exec_lift_pure]
          rw [hkat] at h1
          dsimp only at h1
          have hl1' : l.n = 1 := by rw [hS.n]; exact hn1
          have hsafe : safeW k X l x common s.2.1 s.2.2 = s.2.1 := by simp [safeW, hl1']
          have hL1seeds : (linkW X l x common s.1.1 s.2.1).seeds = l.seeds := by
            unfold linkW keyedW; split_ifs <;> rfl
          have hdith : (linkW X l x common s.1.1 s.2.1).dither = (headLink X common p.H x).dither := by
            funext c'; simp only [Link.dither, hSx.sid, hSx.nu, hSx.t, hSx.party]
          obtain ⟨restW, hstep⟩ := step_pts k X ch (linkW X l x common s.1.1 s.2.1) (commonW X l x common s.1.1 s.2.1)
            ⟨fun _ => none, (linkW X l x common s.1.1 s.2.1).received x, ((x.ps.filter (tagFails X l p.H x)).map (·.1.2)).toFinset⟩
            e hl1 { s.1.1 with links := s.1.1.links.set c { l with isOpen := false } }
            (s.1.2.2, safeW k X l x common s.2.1 s.2.2, s.2.2) f
          refine reply_step_sub k X ch l p.H c common private' s.1.1 (s.1.2.2, s.2) f hopen x hx hentW hk
            (fun h0' => by omega) ?_
          rw [hstep]
          apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_right
          rw [if_pos (by rw [hl1n, hl1'])]
          simp only [hsafe, hL1seeds, hSec.seeds, hdith]
          exact h1
        · rw [if_neg hn1] at h1; exact absurd h1 List.not_mem_nil
      · split_ifs at hw with hw22
        · exfalso; apply hnw
          have hn0' : ¬ (y0.n = 0 ∧ H0.bare = false) := fun hc => by have := hc.1; have := hw22.1; simp only [hy0] at *; omega
          have hkat : keyedAt X k.K y0 H0 ⟨[], some h, [], none, a, false⟩ = (H0, ⟨[], some h, [], none, a, false⟩) := by
            unfold keyedAt; rw [if_neg hn0', exec_lift_pure]
          rw [hkat] at hw22
          refine ⟨hw22.1, ?_⟩
          have hm := hw22.2
          have ht : H0.l.task = p.H.l.task := rfl
          rw [ht] at hm
          revert hm; cases p.H.l.task <;> simp [isMake]
        · exact absurd hw List.not_mem_nil
    · rcases he : exec X (Run.prog (Here.takeTail k.K ⟨p.H.l.n, x, commonL X p.H x common, headList X common p.H x⟩)
          { p.H with l := headLink X common p.H x }) L₂ with ⟨(e' | ⟨v, H3⟩) | _ | _, L3⟩ <;> rw [he] at hz3
      all_goals try exact absurd hz3 List.not_mem_nil
      dsimp only at hz3
      have hL3 : L3.past = [] := past_of_exec X he hL₂
      rw [pointsAsked_run_bind] at hz3
      rcases List.mem_append.1 hz3 with hz4 | hz4
      · exact absurd (pointsIn_early X k.K _ H3 L3 hL3 [] z hz4 hr) List.not_mem_nil
      · rcases he2 : exec X (Run.prog (early k.K (kf v.1 v.2)) H3) L3 with ⟨(e2 | ⟨v2, H4⟩) | _ | _, L4⟩ <;>
          rw [he2] at hz4
        all_goals try exact absurd hz4 List.not_mem_nil
        exact absurd hr (hrest v2 H4 L4 (past_of_exec X he2 hL3) z hz4)
end Refine.MoulinMajorityFull
