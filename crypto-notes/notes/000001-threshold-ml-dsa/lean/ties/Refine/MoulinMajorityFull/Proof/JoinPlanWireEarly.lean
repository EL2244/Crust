import Refine.MoulinMajorityFull.Proof.JoinPlanWireLate
import Refine.MoulinMajorityFull.Proof.JoinSettleEarlyHelp
import Refine.MoulinMajorityFull.Proof.JoinSettleEarlySeamLate
import Refine.MoulinMajorityFull.Proof.JoinSettleEarlySend
import Refine.MoulinMajorityFull.Proof.JoinSettleEarlyTail
open MoulinMajority
open Refine.MoulinMajorityFull.Wired
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Common Refine.MoulinMajorityFull.Msg Refine.MoulinMajorityFull.Wired
variable {G : Setup} {β : Type} (k : Kit G) (X : Tables) (ch : Pick)

namespace Wired
variable {k X ch}
theorem flow_shut {rest : Last (PrepResult G) → Run G β} {d share tail out} {c e : ℕ} {t : MoulinMajority.Task G} {L1 : Link G} {r1 P1 D v z f0 before b2}
    {w1 : Wires G} (hw : LinkAt c (·.isOpen = false) w1) {ar : PrepRun G} {F : PreCommit G (PrepResult G)} {H : Here G} {L : Line}
    (ha : z.1.runs[e]? = some ar) (hhear : ar.heard r1 P1 = some (.inr F)) (hN : NoLast H.l.task H.l.party H.l.n F)
    (htr : H.l.attempts = 0) (hp : L.past = []) (hE : EndsK k.K H.l.task share d rest tail) (hL : ∀ keep, EndsL out PartySteps.done (tail keep)) :
    Wired.Shut c (runW k X ch (replyTail c t L1 r1 before (coreAt X ch (.reply e r1 P1 D v) z f0).1) w1
      ((coreAt X ch (.reply e r1 P1 D v) z f0).2.1, b2) (coreAt X ch (.reply e r1 P1 D v) z f0).2.2).1.2
      (next X (Run.prog (early k.K F >>= rest) H) L) := by
  cases F with
  | ask q => exact q.elim
  | fail =>
    rw [coreAt_reply_fail X ch e _ _ _ v _ f0 ar ha hhear]
    exact fun _ _ => (tail_closed _ _ _ .quiet nofun _ _ _ hw).1
  | done κ =>
    rw [early_done_next, rest_done_next k.K X hE κ H rfl]
    obtain ⟨s, k', e⟩ := entered_send H.passed κ
    rw [e]
    exact (late_send_ok k.K _ _ s k' (hL _) _ L hp).shut
  | send s k' =>
    obtain ⟨m, em⟩ := gives_message (X := X) (H.staged s.step) (s.body H.own)
    rw [early_send_next X k.K s k' rest H L hp m (em L).1]
    dsimp only
    split
    · next hcl => exact absurd (((fields_last (H.staged s.step).l htr).symm.trans hcl).symm.trans hN.1) nofun
    · exact NotFail.shut nofun
theorem endOut_ok {x : Cut G} {r bad M y M'} (h : endOut x r bad M = .ok (y, M')) :
    y = (r, if M.spread then M.l.received x false else r.list) ∧ M' = M := by
  unfold endOut at h
  generalize (if M.spread then M.l.received x false else r.list) = lst at h ⊢
  split at h
  · cases h
  split at h
  · split at h <;> cases h
  · cases h; exact ⟨rfl, rfl⟩
end Wired

set_option maxHeartbeats 800000 in
theorem reply_early_fineAll' (hX : Fits k X) {s : OnState G} {c : ℕ} {p : Paused G β} {rest : Last (PrepResult G) → Run G β}
    (hM : MirrorE k.K s c p rest) {share : Vals} {d : Duty G} {tail : OutputShares → Last (Option ReadyBatch) → Run G β}
    (hE : EndsK k.K p.H.l.task share d rest tail) (hshare : (s.1.2.2.2.share p.H.l.task p.H.l.party).getD 0 = share)
    (out : β → Option Bytes) (hL : ∀ keep, EndsL out PartySteps.done (tail keep)) (common private' : Bytes) (n : ℕ) (h : Host)
    (f : Feed) (hH : HostIs k h p.H.l.party (s.1.2.2, s.2) f) (hfeed : f.u.length = 3)
    (hcalls : h.calls + 4 < 2 ^ 64) (hw0 : s.1.2.2.1.tables = [] ∧ ∀ x ∈ s.1.2.2.1.committed, x.2 = 0) :
    FineAll X c p common private' n h (wireAt k X ch (.reply c common private') s.1.1 (s.1.2.2, s.2) f) := by
  have _ := And.intro hshare (And.intro hcalls hw0)
  obtain ⟨l, e, ar, kf, lock, hl, hS, hSec, hat, ha, hEI, hwait, hEarly, -, hblind, hNP, hOk, hopen, htries, hbare,
    hseedlen, hseatIn, hkemT⟩ := hM
  have hnd := olds_news_nodup l.task hOk
  have hk := fun x hx => cut_keys_early l p.H s.2.1 hSec (ok_disjoint l.task hOk) htries common private' x hx
  have hent := entries_alike (k := k) (X := X) (ch := ch) (b := (s.1.2.2, s.2)) hS hSec
    (w := { s.1.1 with links := s.1.1.links.set c { l with isOpen := false } }) (f := f) (L := stepLine h)
  have closed : LinkAt c (·.isOpen = false) { s.1.1 with links := s.1.1.links.set c { l with isOpen := false } } := linkAt_set rfl
  obtain ⟨y0, hy0, hecho, hlists, hspread, hlast⟩ := hEI.sent
  have core (x named dd wd m) (v f0 S1) (L : Line) (hp : L.past = []) (hm : l.n = m) (o : Next (Except Halt (β × Here G)))
      (ho : NotFail o ∨ o = next X (Run.prog (early k.K (kf (commonL X p.H x common) (if p.H.spread then
        (hereL X p.H x common h).l.received x false else (commonL X p.H x common).list)) >>= rest)
        (midHere m x (commonL X p.H x common) (hereL X p.H x common h) named dd wd)) L) (lo : Halt → Line) :
      let M := midHere m x (commonL X p.H x common) (hereL X p.H x common h) named dd wd
      let z := coreAt X ch (.reply e (commonW X l x common s.1.1 s.2.1)
        (privOf (linkW X l x common s.1.1 s.2.1) x (badOf X l p.H x) named) (dd.getD · 0) v) s.1.2.2 f0
      let y := runW k X ch (replyTail c l.task (linkW X l x common s.1.1 s.2.1) (commonW X l x common s.1.1 s.2.1)
        (s.1.2.2.2.runs.map (·.log.head?.elim .other (·.1.step)), s.1.2.2.2.stored.map fun y => (y.1, y.2.1)) z.1)
        { s.1.1 with links := s.1.1.links.set c { l with isOpen := false } } (z.2.1, S1, s.2.2) z.2.2
      Wired.Shut c y.1.2 (match endOut x (commonL X p.H x common) (badOf X l p.H x) M with
        | .error ee => .done (.error ee) (lo ee) | .ok _ => o) ∧ (l.n ≠ 0 → y.1.1 = some [] → Wired.Tags X common l p.H x) := by
    intro M z y
    have hSx := same_after X hS (Or.inl htries) x common s.1.1 s.2.1 h
    have hlist : (commonL X p.H x common).list = (commonW X l x common s.1.1 s.2.1).list := by
      rw [commonL_eq X hS x common s.1.1 s.2.1]
    obtain ⟨hhear, -⟩ := heard_join (X := X) ar M x (commonW X l x common s.1.1 s.2.1) (commonL X p.H x common) (badOf X l p.H x)
      (privOf (linkW X l x common s.1.1 s.2.1) x (badOf X l p.H x) named) L
      hwait hy0 hEI.party (hecho.trans (hereL_keep X p.H x common h).1.symm)
      (hlists.trans (hereL_keep X p.H x common h).2.1.symm) (hspread.trans (hereL_keep X p.H x common h).2.2.1.symm) hlast rfl
      (by show (linkW X l x common s.1.1 s.2.1).received x false = _; rw [received_same hSx x]; rfl) hlist
    rw [← hlist] at hhear
    have other (said) (hs : ∀ b, said ≠ .sent b) (hq : ar.heard (commonW X l x common s.1.1 s.2.1)
        (privOf (linkW X l x common s.1.1 s.2.1) x (badOf X l p.H x) named) = some (.inl said)) :
        LinkAt c (·.isOpen = false) y.1.2 ∧ ∀ j, said = .complaint j → y.1.1 ≠ some [] := by
      simp only [y, z]
      rw [coreAt_reply_inl X ch e _ _ _ v _ f0 ar said ha hq]
      exact ⟨(tail_closed _ _ _ said hs _ _ _ closed).1, fun j e a => by
        subst e; cases (replyTail_other k X ch c l.task _ _ (.complaint j) hs _ (_, S1, s.2.2) _).symm.trans a⟩
    have eM (h0 : l.n ≠ 0) : M.echo = p.H.echo ∧ M.l.party = p.H.l.party ∧ (M.lists ∧ (if M.spread then M.l.received x false else
        (commonL X p.H x common).list) M.l.party ≠ M.l.last.entry M.l.party ↔ headT2 X common p.H x) := by
      simp only [M]
      rw [hereL_ne X p.H x common h (hS.n ▸ h0)]
      exact ⟨rfl, rfl, .rfl⟩
    unfold endOut
    by_cases t2 : M.lists ∧ (if M.spread then M.l.received x false else (commonL X p.H x common).list) M.l.party ≠ M.l.last.entry M.l.party
    · rw [if_pos t2] at hhear
      exact ⟨fun _ _ => (other .quiet nofun hhear).1, fun h0 _ => .inl ((eM h0).2.2.1 t2)⟩
    rw [if_neg t2] at hhear ⊢
    rcases hmin : ((M.echo.erase M.l.party).filter (· ∈ badOf X l p.H x)).min with _ | j <;> rw [hmin] at hhear
    swap
    · exact ⟨fun _ _ => (other (.complaint j) nofun hhear).1, fun _ a => absurd a ((other (.complaint j) nofun hhear).2 j rfl)⟩
    refine ⟨?_, fun h0 _ => .inr (by rw [← (eM h0).1, ← (eM h0).2.1]; exact hmin)⟩
    rcases ho with ho | rfl
    · exact ho.shut
    have hkf : ∀ lst, kf (commonL X p.H x common) lst = kf (commonW X l x common s.1.1 s.2.1) lst := by
      intro lst
      rw [commonL_eq X hS x common s.1.1 s.2.1]
      by_cases hn0 : l.n = 0
      · exact hblind hn0 _ _ _
      · rw [← commonW_nonces X l x common s.1.1 s.2.1 hn0]
    rw [hkf, ← (hereL_keep X p.H x common h).2.2.1]
    refine flow_shut closed ha hhear ?_ (hS.attempts.symm.trans htries) hp hE hL
    show NoLast p.H.l.task p.H.l.party (p.H.l.n + 1) _
    rw [← hS.t, ← hS.party, ← hS.n]; exact (hNP _ _).1
  suffices a : Wired.Shut c (runW k X ch (l.reply k c common private') s.1.1 (s.1.2.2, s.2) f).1.2
      (next X (Run.prog (Here.take k.K common private' >>= fun y => early k.K (kf y.1 y.2) >>= rest) p.H)
        (stepLine h)) ∧ ∀ x, l.cut common private' = some x → l.n ≠ 0 →
      (runW k X ch (l.reply k c common private') s.1.1 (s.1.2.2, s.2) f).1.1 = some [] → Wired.Tags X common l p.H x from
    fine_all_of (fun q => paused_reply_early k p kf lock rest hEarly common q n) hl hS hopen hbare (hS.t ▸ hOk) hent hk a.1
      fun x hx h2 _ => a.2 x hx (by have := hS.n; omega)
  by_cases hwd : l.n = 22 ∧ isMake p.H.l.task = true
  · obtain ⟨v, u, hf⟩ : ∃ v u, f.u = v :: u := by
      rcases hfu : f.u with _ | ⟨v, u⟩
      · rw [hfu] at hfeed; simp at hfeed
      · exact ⟨v, u, rfl⟩
    rcases take_join_wide' (X := X) k ch l p.H c e common private' s.1.1 (s.1.2.2, s.2) f h (stepLine h) v u
        ⟨rfl, rfl, rfl⟩ hopen hS hbare hent hk hat hwd.1 hwd.2 hf (fun y => early k.K (kf y.1 y.2) >>= rest) with
      ⟨more, L', hw1, -⟩ | ⟨x, hx, hw1, hgood, hsrc⟩ <;> rw [hw1]
    · exact ⟨fun _ _ => closed, fun _ _ _ => nofun⟩
    simp only [vaultAt_look]
    by_cases hG : h.Gives ∧ zeroL X h = false
    · rw [hgood hG.1 hG.2]
      have := core x [] [] (wideL X h) 22 (wideW X (safeW k X l x common s.2.1 s.2.2) v) ⟨u, f.i⟩
        (wideSafe X (safeW k X l x common s.2.1 s.2.2) v) (lineW (stepLine h) h) rfl hwd.1 _ (.inr rfl) fun _ => endLine x
          (commonL X p.H x common) (badOf X l p.H x) (midHere 22 x (commonL X p.H x common) (hereL X p.H x common h) [] [] (wideL X h))
          (stepLine h)
      rw [hereL_ne X p.H x common h (by have := hS.n; omega)] at this ⊢
      exact ⟨this.1, fun _ e => Option.some.inj (hx.symm.trans e) ▸ this.2⟩
    · obtain ⟨L'', hL''⟩ := hsrc hG
      rw [hL'']
      have := core x [] [] (wideL X h) 22 (wideW X (safeW k X l x common s.2.1 s.2.2) v) ⟨u, f.i⟩
        (wideSafe X (safeW k X l x common s.2.1 s.2.2) v) (stepLine h) rfl hwd.1 (.done (.error .source) L'') (.inl nofun) fun _ => endLine x
          (commonL X p.H x common) (badOf X l p.H x) (midHere 22 x (commonL X p.H x common) (hereL X p.H x common h) [] [] (wideL X h))
          (stepLine h)
      exact ⟨this.1, fun _ e => Option.some.inj (hx.symm.trans e) ▸ this.2⟩
  have hsec : ∀ x, l.cut common private' = some x → ¬ (l.n = 0 ∧ ¬ ∀ z ∈ x.ps, k.K.ct z.2) →
      Secrets (safeW k X l x common (s.1.2.2, s.2).2.1 (s.1.2.2, s.2).2.2) (linkW X l x common s.1.1 (s.1.2.2, s.2).2.1)
        (hereL X p.H x common h) := by
    intro x hx hc
    refine secrets_after k X hS hSec hX.K h (by rw [hS.party]; exact hH.seed) x common s.1.1 (cover_first hx · htries hseatIn)
      (fun h0 z hz => ?_) (partners_other l.task l.party hnd) (fun _ => hseedlen)
    obtain ⟨hfd, hsrc⟩ := cut_ps_src hx z hz
    rw [first_fields_keygen l h0 htries] at hfd
    have hmem := sources_targets_first l.task hnd l.party z.1.2 z.1.1 hfd hsrc
    rw [← first_fields_keygen l h0 htries] at hmem
    exact hkemT h0 z.1.2 hmem
  rcases take_join_plain' (X := X) k ch l p.H c e common private' s.1.1 (s.1.2.2, s.2) f h (stepLine h)
    ⟨rfl, rfl, rfl⟩ hopen hS hbare hent hk hat (Or.inl htries) hnd hwd hsec (fun y => early k.K (kf y.1 y.2) >>= rest) with
    ⟨more, ee, L', hw1, -⟩ | ⟨x, named, dd, hx, -, hw1, hl1⟩ <;> rw [hw1]
  · exact ⟨fun _ _ => closed, fun _ _ _ => nofun⟩
  simp only [vaultAt_look]
  have := core x named dd (hereL X p.H x common h).wide l.n 0 f (safeW k X l x common s.2.1 s.2.2) (lineL X h (stepLine h) p.H x)
    (by unfold lineL; split_ifs <;> rfl) rfl _ (.inr rfl) fun _ => endLine x (commonL X p.H x common) (badOf X l p.H x)
      (midHere l.n x (commonL X p.H x common) (hereL X p.H x common h) named dd (hereL X p.H x common h).wide) (stepLine h)
  refine ⟨?_, fun _ e => Option.some.inj (hx.symm.trans e) ▸ this.2⟩
  rw [hl1]
  convert this.1 using 1
  rw [← (hereL_keep X p.H x common h).2.2.1]
  rcases eo : endOut x (commonL X p.H x common) (badOf X l p.H x)
    (midHere l.n x (commonL X p.H x common) (hereL X p.H x common h) named dd (hereL X p.H x common h).wide) with ee | ⟨y, M⟩
  · rfl
  · obtain ⟨rfl, rfl⟩ := endOut_ok eo
    rfl
theorem reply_early_fine' (hX : Fits k X) {s : OnState G} {c : ℕ} {p : Paused G β} {rest : Last (PrepResult G) → Run G β}
    (hM : MirrorE k.K s c p rest) {share : Vals} {d : Duty G} {tail : OutputShares → Last (Option ReadyBatch) → Run G β}
    (hE : EndsK k.K p.H.l.task share d rest tail) (hshare : (s.1.2.2.2.share p.H.l.task p.H.l.party).getD 0 = share)
    (out : β → Option Bytes) (hL : ∀ keep, EndsL out PartySteps.done (tail keep)) (common private' : Bytes) (n : ℕ) (h : Host)
    (f : Feed) (hH : HostIs k h p.H.l.party (s.1.2.2, s.2) f) (hfeed : f.u.length = 3)
    (hcalls : h.calls + 4 < 2 ^ 64) (hw0 : s.1.2.2.1.tables = [] ∧ ∀ x ∈ s.1.2.2.1.committed, x.2 = 0) (hk0 : p.H.l.task.slots = 0) :
    Fine X c p common private' n h (wireAt k X ch (.reply c common private') s.1.1 (s.1.2.2, s.2) f) :=
  fine_of_fineAll hk0 (reply_early_fineAll' k X ch hX hM hE hshare out hL common private' n h f hH hfeed hcalls hw0)
theorem reply_early_fine_packed' (hX : Fits k X) {s : OnState G} {c : ℕ} {p : Paused G β} {rest : Last (PrepResult G) → Run G β}
    (hM : MirrorE k.K s c p rest) {share : Vals} {d : Duty G} {tail : OutputShares → Last (Option ReadyBatch) → Run G β}
    (hE : EndsK k.K p.H.l.task share d rest tail) (hshare : (s.1.2.2.2.share p.H.l.task p.H.l.party).getD 0 = share)
    (out : β → Option Bytes) (hL : ∀ keep, EndsL out PartySteps.done (tail keep)) (common private' : Bytes) (n : ℕ) (h : Host)
    (f : Feed) (hH : HostIs k h p.H.l.party (s.1.2.2, s.2) f) (hfeed : f.u.length = 3)
    (hcalls : h.calls + 4 < 2 ^ 64) (hw0 : s.1.2.2.1.tables = [] ∧ ∀ x ∈ s.1.2.2.1.committed, x.2 = 0) (_hk : p.H.l.task.slots ≠ 0) :
    FineAll X c p common private' n h (wireAt k X ch (.reply c common private') s.1.1 (s.1.2.2, s.2) f) :=
  reply_early_fineAll' k X ch hX hM hE hshare out hL common private' n h f hH hfeed hcalls hw0
end Refine.MoulinMajorityFull
