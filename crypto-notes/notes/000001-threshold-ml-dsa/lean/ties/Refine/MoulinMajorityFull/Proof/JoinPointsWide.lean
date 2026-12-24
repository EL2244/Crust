import Refine.MoulinMajorityFull.Proof.JoinPointsLate
import Refine.MoulinMajorityFull.Proof.JoinPointsLocalTail
import Refine.MoulinMajorityFull.Proof.JoinPointsMirror
import Refine.MoulinMajorityFull.Proof.JoinSettleEarlyBase
import Refine.MoulinMajorityFull.Proof.JoinSettleEarlyHelp
import MoulinMajority.Proof.Simulation.ShapeDigest
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Common
variable {G : Setup} {α β γ : Type} (X : Tables)

theorem need_line {p : Prop} [Decidable p] {h : Halt} {l l' : Line} {r : Exit (Except Halt Unit)}
    (he : exec X (need p h).run l = (r, l')) : l' = l := by
  unfold need at he
  split_ifs at he <;> simp [exec_pure] at he <;> exact he.2.symm

theorem lTests_points_line (common private' : Bytes) (κ' : Here G → Cut G → Finset (Party G) → Run G γ) (H : Here G) (L : Line)
    (hLp : L.past = [])
    (hkeep : ∀ x y, cutAt H.bare H.l common private' = some x → x.listed H.l.party = some y → ∀ r L',
      exec X (H.entry H.l.last y.1).run L = (r, L') → L' = L)
    {z : Point} (hz : z ∈ pointsAsked X (Run.prog (lTests common private' κ') H) L) (hr : Risky z) :
    ∃ x, cutAt H.bare H.l common private' = some x ∧
      (∀ y, x.listed H.l.party = some y → exec X (H.entry H.l.last y.1).run L = (.ok (.ok y.2), L)) ∧
      ∃ bad L₂, exec X (if H.bare = true then pure ∅ else H.spoiled x : Prg (Finset (Party G))).run L = (.ok (.ok bad), L₂) ∧
        L₂.past = [] ∧ z ∈ pointsAsked X (Run.prog (κ' H x bad) H) L₂ := by
  unfold lTests at hz
  rw [pointsAsked_run_bind, run_get, pointsAsked_pure, exec_pure, List.nil_append] at hz
  dsimp only at hz
  rcases hc : cutAt H.bare H.l common private' with _ | x
  · simp only [hc] at hz
    rw [run_lift] at hz
    exact absurd hz List.not_mem_nil
  · simp only [hc] at hz
    refine ⟨x, rfl, ?_⟩
    have hsp : AllQ (Within []) (if H.bare = true then pure ∅ else H.spoiled x : Prg (Finset (Party G))).run :=
      allQ_prg_ite (fun _ => allQ_prg_pure _) (fun _ => allQ_spoiled H [] x)
    rcases hl : x.listed H.l.party with _ | y
    · simp only [hl] at hz
      obtain ⟨bad, L₂, hb, hz2⟩ := mem_points_lift_bind X _ _ H L hsp hz hr
      exact ⟨fun y hy => by simp at hy, bad, L₂, hb, past_of_exec X hb hLp, hz2⟩
    · simp only [hl] at hz
      obtain ⟨e, L₁, he, hz1⟩ := mem_points_lift_bind X _ _ H L (allQ_entry H [] _ _) hz hr
      have hL₁ : L₁ = L := hkeep x y hc hl _ _ he
      subst hL₁
      obtain ⟨u, L₂, hn, hz2⟩ := mem_points_lift_bind X _ _ H L₁ (allQ_need _ _) hz1 hr
      have hye : y.2 = e := need_of_exec X hn
      have hL₂ : L₂ = L₁ := need_line X hn
      subst hL₂
      obtain ⟨bad, L₃, hb, hz3⟩ := mem_points_lift_bind X _ _ H L₂ hsp hz2 hr
      refine ⟨fun y' hy' => ?_, bad, L₃, hb, past_of_exec X hb hLp, hz3⟩
      cases hy'
      rw [hye]; exact he
section Wide
variable (k : Kit G) (ch : Pick)

theorem reply_early_wide_points {s : OnState G} {c : ℕ} {p : Paused G β} {rest : Last (PrepResult G) → Run G β}
    (hM : MirrorE0 k.K s c p rest) (common private' : Bytes) (n : ℕ) (h : Host) (a : Option (Option Bytes)) (f : Feed)
    (hH : HostIs k h p.H.l.party (s.1.2.2, s.2) f) (hfeed : f.u.length = 3) (hwd : p.H.l.n = 22 ∧ isMake p.H.l.task = true)
    (hrestPts : ∀ e H l, l.past = [] → ∀ z ∈ pointsAsked X (Run.prog (rest e) H) l, ¬ Risky z) :
    PointsIn X (p.prog (some (common, private', n))) ⟨[], some h, [], none, a, false⟩
      (wireAtT k X ch (.reply c common private') s.1.1 (s.1.2.2, s.2) f).2 := by
  intro z hz hr
  obtain ⟨l, e, ar, kf, lock, hl, hS, hSec, hat, ha, hEI, hwait, hEarly, hlock, hblind, hNP, hOk, hopen, htries, hbare,
    hseedlen, hseatIn, hkemT⟩ := hM
  rw [paused_reply_early k p kf lock rest hEarly common private' n, take_eq, LawfulMonad.bind_assoc, lTests_bind] at hz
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
  have hcx : ∀ x, cutAt p.H.bare p.H.l common private' = some x → l.cut common private' = some x := by
    intro x hc; rw [hbare, cutAt_false, ← cut_eq hS] at hc; exact hc
  have hkeep : ∀ x y, cutAt p.H.bare p.H.l common private' = some x → x.listed p.H.l.party = some y → ∀ r L',
      exec X (p.H.entry p.H.l.last y.1).run ⟨[], some h, [], none, a, false⟩ = (r, L') → L' = ⟨[], some h, [], none, a, false⟩ := by
    intro x y hc hy r L' he
    have hx := hcx x hc
    have hy' : x.listed l.party = some y := by rw [hS.party]; exact hy
    obtain ⟨e', -, he2⟩ := hentA y.1 (listed_sends hx hy').1 (listed_sends hx hy').2
    rw [hS.last, he] at he2
    exact (Prod.mk.inj he2).2
  obtain ⟨x, hcut, hT2, bad, L₂, hbad, hL₂, hz1⟩ := lTests_points_line X common private' _ p.H _ rfl hkeep hz hr
  have hx := hcx x hcut
  rw [wireAtT_reply k X ch c common private' s.1.1 _ f l hl]
  have hentW := wire_hent X k ch l p.H hS c common private' x hx s.1.1 (s.1.2.2, s.2) f _ hentA
    (fun y hy => ⟨_, hT2 y hy⟩)
  have hk := cut_keys_early l p.H s.2.1 hSec hd htries common private' x hx
  rcases headRest_points X common p.H x bad _ L₂ hz1 hr with ⟨h2, -, -⟩ | ⟨y, H', L', hexec, hz2⟩
  · omega
  · have hn0 : l.n ≠ 0 := by rw [hS.n, hwd.1]; omega
    have hnH : p.H.l.n ≠ 0 := by rw [hwd.1]; omega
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
    rw [pointsAsked_run_bind] at hz2
    rcases List.mem_append.1 hz2 with hz3 | hz3
    · have ht := pointsIn_takeTail X k.K _ _ L₂ z hz3 hr
      have hsp := (spoiled_ends X l p.H x hS ⟨[], some h, [], none, a, false⟩).1
      rw [hbare] at hbad
      simp only [Bool.false_eq_true, if_false] at hbad
      rw [hsp] at hbad
      simp only [Prod.mk.injEq, Exit.ok.injEq, Except.ok.injEq] at hbad
      obtain ⟨rfl, rfl⟩ := hbad
      have hmk : (l.task matches .keygen _) = true := by
        have := hwd.2; rw [← hS.t] at this; unfold isMake at this; split at this <;> simp_all
      set y0 : Landing G := ⟨p.H.l.n, x, commonL X p.H x common, headList X common p.H x⟩ with hy0
      set H0 : Here G := { p.H with l := headLink X common p.H x } with hH0
      have hka : keyedAt X k.K y0 H0 ⟨[], some h, [], none, a, false⟩ = (H0, ⟨[], some h, [], none, a, false⟩) := by
        unfold keyedAt
        rw [if_neg (by show ¬ (p.H.l.n = 0 ∧ _); rw [hwd.1]; omega), exec_lift_pure]
      have hH0t : (H0.l.task matches .keygen _) = true := by
        show ((headLink X common p.H x).task matches .keygen _) = true
        rw [show (headLink X common p.H x).task = l.task by rw [hS.t]; rfl]; exact hmk
      unfold tailPts at ht
      rw [hka] at ht
      simp only [show y0.n = 22 from hwd.1, show ¬ ((22 : ℕ) = 0) from by decide, show ¬ ((22 : ℕ) = 1) from by decide,
        if_false, List.nil_append] at ht
      split_ifs at ht with hc
      swap
      · exact absurd ⟨trivial, hH0t⟩ hc
      have hfr := (endsP_query (X := X) (ends_fresh (X := X) (fresh_line (pu := 3) ⟨[], some h, [], none, a, false⟩ h
        ⟨rfl, rfl, rfl⟩))).1
      unfold freshKey at ht
      rw [hfr] at ht
      by_cases hg : (h.aim 3).Gives
      swap
      · simp [Host.fresh, hg] at ht
      simp only [Host.fresh, hg, if_true, Option.map_some, Option.elim] at ht
      obtain ⟨v, u, hf⟩ : ∃ v u, f.u = v :: u := by
        rcases hfu : f.u with _ | ⟨v, u⟩
        · rw [hfu] at hfeed; simp at hfeed
        · exact ⟨v, u, rfl⟩
      have hv : v = h.tape 0 := by
        have := hH.reads 0 (by rw [hf]; simp); rw [hf] at this; simpa using this
      have hkey : (X.source (encode [List.ofFn (h.tape 0), h.hedge, le 8 (h.aim 3).calls])).read 0 64 =
          (X.fn (sourcePt s.2.1 v) : MoulinMajority.Stream).read 0 64 := by
        unfold sourcePt Tables.source
        rw [hv, Msg.call_g X _ label_source_ne, h.le_aim, show s.2.1.hedge.1 = h.hedge from hH.hedge.1,
          show s.2.1.hedge.2 = upTo 3 h.calls from hH.hedge.2 hfeed]
      have hL1at : (linkW X l x common s.1.1 s.2.1).runBelow = .inl e := (linkW_n X l x common s.1.1 s.2.1).2.1.trans hat
      have hL1n : (linkW X l x common s.1.1 s.2.1).n = 23 := by
        rw [(linkW_n X l x common s.1.1 s.2.1).1, hS.n, hwd.1]
      have hL1t : (linkW X l x common s.1.1 s.2.1).task = l.task := (linkW_n X l x common s.1.1 s.2.1).2.2
      have hsafe : safeW k X l x common s.2.1 s.2.2 = s.2.1 := by simp [safeW, hn0]
      obtain ⟨rst, hst⟩ := step_pts k X ch (linkW X l x common s.1.1 s.2.1) (commonW X l x common s.1.1 s.2.1)
        ⟨fun _ => none, (linkW X l x common s.1.1 s.2.1).received x, ((x.ps.filter (tagFails X l p.H x)).map (·.1.2)).toFinset⟩
        e hL1at { s.1.1 with links := s.1.1.links.set c { l with isOpen := false } }
        (s.1.2.2, safeW k X l x common s.2.1 s.2.2, s.2.2) f
      refine reply_step_sub k X ch l p.H c common private' s.1.1 (s.1.2.2, s.2) f hopen x hx hentW hk
        (fun h0 => hn0 h0.1) ?_
      rw [hst, hL1n, hL1t]
      simp only [show ¬ ((23 : ℕ) = 1) from by decide, show ¬ ((23 : ℕ) = 2) from by decide, if_false, List.nil_append,
        List.mem_append]
      left
      rw [safe_wide_pts k X ch _ f v u hf, hsafe]
      split_ifs with hc2
      · rw [List.mem_cons]
        right
        rw [← hkey]; exact ht
      · exact absurd ⟨trivial, hmk⟩ hc2
    · rcases he : exec X (Run.prog (Here.takeTail k.K ⟨p.H.l.n, x, commonL X p.H x common, headList X common p.H x⟩)
          { p.H with l := headLink X common p.H x }) L₂ with ⟨(e' | ⟨v, H''⟩) | _ | _, L''⟩ <;> rw [he] at hz3
      all_goals try exact absurd hz3 List.not_mem_nil
      dsimp only at hz3
      have hp'' : L''.past = [] := past_of_exec X he hL₂
      rw [pointsAsked_run_bind] at hz3
      rcases List.mem_append.1 hz3 with hz4 | hz4
      · exact absurd (pointsIn_early X k.K _ H'' L'' hp'' [] z hz4 hr) List.not_mem_nil
      · rcases he2 : exec X (Run.prog (early k.K (kf v.1 v.2)) H'') L'' with ⟨(e2 | ⟨eo, H3⟩) | _ | _, L3⟩ <;>
          rw [he2] at hz4
        all_goals try exact absurd hz4 List.not_mem_nil
        exact absurd hr (hrestPts eo H3 L3 (past_of_exec X he2 hp'') z hz4)
end Wide
end Refine.MoulinMajorityFull
