import Refine.MoulinMajorityFull.Proof.JoinPlanWireHold
import Refine.MoulinMajorityFull.Proof.JoinPlanWireLocal
import Refine.MoulinMajorityFull.Proof.JoinSettleLateReply
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Common Refine.MoulinMajorityFull.Msg Refine.MoulinMajorityFull.Wired
variable {G : Setup} {β : Type} (k : Kit G) (X : Tables) (ch : Pick)

namespace Wired
def Shut (c : ℕ) (w : Wires G) (e : Next (Except Halt β)) : Prop :=
  ∀ l', e = .done (.error .fail) l' → LinkAt c (·.isOpen = false) w
theorem NotFail.shut {c} {w : Wires G} {e : Next (Except Halt β)} (h : NotFail e) : Shut c w e := fun l' a => absurd a (h l')
variable {k X ch}
def Tags (X : Tables) (common : Bytes) (l : Link G) (H : Here G) (x : Cut G) : Prop :=
  headT2 X common H x ∨ ((H.echo.erase H.l.party).filter (· ∈ badOf X l H x)).min = ⊤
theorem fine_of {c} {p : Paused G β} {common private' φ h} {g : Broadcast G × (Party G → Vals) → Run G (β)} {w b f l}
    (hp : ∀ q, p.prog (some (common, q, φ)) = Run.prog (Here.take k.K common q >>= g) p.H) (hl : w.links[c]? = some l)
    (hS : Same l p.H.l) (hopen : l.isOpen = true) (hbare : p.H.bare = false) (hk0 : p.H.l.task.slots = 0)
    (hent : ∀ fd ∈ l.fields, l.party ∈ fd.senders l.task → Msg.Alike k X ch { w with links := w.links.set c { l with isOpen := false } }
      b f (stepLine h) (l.entry l.last fd) (p.H.entry l.last fd))
    (hk : ∀ x, l.cut common private' = some x → ∀ y ∈ x.ps, TagsIn y.1.1 → b.2.1.pairs.getD (l.keys y.1.2) [] = p.H.keys y.1.2)
    (shut : Shut c (runW k X ch (l.reply k c common private') w b f).1.2
      (next X (Run.prog (Here.take k.K common private' >>= g) p.H) (stepLine h)))
    (tags : ∀ x, l.cut common private' = some x → 2 ≤ p.H.l.n → p.H.l.n ≠ 22 →
      (runW k X ch (l.reply k c common private') w b f).1.1 = some [] → Tags X common l p.H x) :
    Fine X c p common private' φ h (wireAt k X ch (.reply c common private') w b f) := by
  rw [wire_reply k X ch c common private' w b f l hl]
  refine ⟨fun l' e => ?_, fun l' e o => ?_⟩
  swap
  · rw [← hS.t, ← hS.party, ← hS.attempts, ← hS.n]; exact reply_moves l c common private' w b f hl (by rw [hS.t]; exact hk0) l' e o
  rw [hp] at e ⊢
  refine ⟨shut l' e, fun e0 => ?_⟩
  have e1 : (runW k X ch (l.reply k c common private') w b f).1.1 = some [] := e0
  rcases tests_ends (X := X) hS hbare common private' (stepLine h) with t | ⟨x, hx, t⟩
  · rcases tests_join l p.H c common private' (wRest k l common (replyPost c)) (fun H x bad => pure (H, x, bad)) w b f
      (stepLine h) rfl hopen hS hbare hent hk with ⟨a, -⟩ | ⟨x, -, -, a⟩
    · rw [reply_pre_post, replyPre_eq, a] at e1; cases e1
    · cases t.2.symm.trans a
  refine ⟨viewed_of t, fun _ h2 h22 ⟨_, _, _, hf⟩ q v l'' => ?_⟩
  rw [hp]
  exact echo_fails hS hbare hk0 h2 h22 hf hx t (tags x hx h2 h22 e1) e v l''
theorem attempts_zero_k {t : MoulinMajority.Task G} (ok : t.Ok) (z : t.attempts = 0) : t.slots = 0 := by
  rcases t with ρ | ⟨S, key, ⟨K, k, w⟩⟩ | ⟨S, key, ρ⟩
  · rfl
  · have : 4 ≤ K := ok.2.2.2.1; have : K = 0 := z; omega
  · rfl
theorem fine_all_of {c} {p : Paused G β} {common private' φ h} {g : Broadcast G × (Party G → Vals) → Run G (β)} {w b f l}
    (hp : ∀ q, p.prog (some (common, q, φ)) = Run.prog (Here.take k.K common q >>= g) p.H) (hl : w.links[c]? = some l)
    (hS : Same l p.H.l) (hopen : l.isOpen = true) (hbare : p.H.bare = false) (hOk : p.H.l.task.Ok)
    (hent : ∀ fd ∈ l.fields, l.party ∈ fd.senders l.task → Msg.Alike k X ch { w with links := w.links.set c { l with isOpen := false } }
      b f (stepLine h) (l.entry l.last fd) (p.H.entry l.last fd))
    (hk : ∀ x, l.cut common private' = some x → ∀ y ∈ x.ps, TagsIn y.1.1 → b.2.1.pairs.getD (l.keys y.1.2) [] = p.H.keys y.1.2)
    (shut : Shut c (runW k X ch (l.reply k c common private') w b f).1.2
      (next X (Run.prog (Here.take k.K common private' >>= g) p.H) (stepLine h)))
    (tags : ∀ x, l.cut common private' = some x → 2 ≤ p.H.l.n → p.H.l.n ≠ 22 →
      (runW k X ch (l.reply k c common private') w b f).1.1 = some [] → Tags X common l p.H x) :
    FineAll X c p common private' φ h (wireAt k X ch (.reply c common private') w b f) := by
  rw [wire_reply k X ch c common private' w b f l hl]
  refine ⟨fun l' e => ?_, fun l' e o => ?_⟩
  swap
  · rw [← hS.t, ← hS.party, ← hS.attempts, ← hS.n]; exact reply_moves_all l c common private' w b f hl l' e o
  rw [hp] at e ⊢
  refine ⟨shut l' e, fun e0 => ?_⟩
  have e1 : (runW k X ch (l.reply k c common private') w b f).1.1 = some [] := e0
  rcases tests_ends (X := X) hS hbare common private' (stepLine h) with t | ⟨x, hx, t⟩
  · rcases tests_join l p.H c common private' (wRest k l common (replyPost c)) (fun H x bad => pure (H, x, bad)) w b f
      (stepLine h) rfl hopen hS hbare hent hk with ⟨a, -⟩ | ⟨x, -, -, a⟩
    · rw [reply_pre_post, replyPre_eq, a] at e1; cases e1
    · cases t.2.symm.trans a
  refine ⟨viewed_of t, fun tz h2 h22 ⟨_, _, _, hf⟩ q v l'' => ?_⟩
  rw [hp]
  exact echo_fails hS hbare (attempts_zero_k hOk tz) h2 h22 hf hx t (tags x hx h2 h22 e1) e v l''
theorem entries_alike {l : Link G} {H : Here G} {b : GameState G × Safe G × KemState G} (hS : Same l H.l) (hSec : Secrets b.2.1 l H) {w f L} :
    ∀ fd ∈ l.fields, l.party ∈ fd.senders l.task → Msg.Alike k X ch w b f L (l.entry l.last fd) (H.entry l.last fd) := by
  intro fd hfd hse
  refine Msg.alike_entry l H fd hS (fun j => (hSec.sent j).1) hSec.seeds (fun h1 j hj => hSec.runs (by omega) j hj) ?_ l.last
  intro by' hb hn c hc
  subst hb
  have hr := Msg.octets_late l by' hfd hn
  exact hSec.audited (by rw [hr] at hse; simpa [Field.senders, Finset.mem_sort] using hse) c hc

theorem late_pass_shut {c e : ℕ} {l1 : Link G} {t x r bad w1 b1 f} (he : l1.runBelow = .inr e) {ar : OnlineRun G} (ha : b1.1.2.runs[e]? = some ar)
    {γ : Type} (F : PostCommit G γ) {fin : γ → PostCommit G (Option ReadyBatch)}
    (hq : ar.heard r ⟨fun _ => none, l1.received x, bad⟩ = some (.inr (F >>= fin))) (H : Here G) (h : Host) (keep : OutputShares)
    (d : Duty G) {rest : Last γ → Run G β} {out} (hL : EndsL out fin rest) :
    Shut c (runW k X ch (replyPost c t l1 x r bad) w1 b1 f).1.2
      (next X (Run.prog (late k.K keep (serve d keep) F >>= rest) H) (stepLine h)) := by
  have hel : e < b1.1.2.runs.length := (List.getElem?_eq_some_iff.1 ha).1
  set ar1 : OnlineRun G := { ar with wait := none, transcript := ⟨ar.transcript.task, r :: ar.transcript.past⟩ } with har1
  set s1 : State G := { b1.1.2 with runs := b1.1.2.runs.set e ar1 } with hs1
  have ha1 : s1.runs[e]? = some ar1 := by simp [hs1, hel]
  rw [post_gen k X ch c t l1 x r bad w1 b1 f e he _ _ (coreAt_next X ch e r _ b1.1 f ar (F >>= fin) ha hq)
    (by rw [settle_runs_length]; simp)]
  rw [settle_head X e ar1 (F >>= fin) s1 ha1, lateHead_bind]
  rcases late_local_head X k.K d keep (store_ok X d) rest ar1 F s1 H (stepLine h) rfl rfl with
    ⟨rep, l', hnx, hp', -, -⟩ | ⟨l', hnx⟩ | ⟨l', hnx⟩ <;> rw [hnx]
  · rcases hhd : lateHead X ar1 F s1 with ⟨hd, s2⟩
    cases hd with
    | send m k' => exact (late_send_ok k.K keep _ m k' hL _ l' hp').shut
    | done b0 =>
      obtain ⟨v, H', hrun, -⟩ := hL.2 (.done b0) { H with report := rep }
      refine NotFail.shut fun l'' a => ?_
      rw [show late k.K keep (serve d keep) (.done b0 : PostCommit G γ) = pure (.done b0) from rfl, pure_bind, Run.prog, hrun] at a
      cases a
    | fail =>
      simp only [State.settle, ev_pure']
      rw [runW_put_other k X ch _ c .quiet (fun _ h => nomatch h)]
      exact fun _ _ => linkAt_set rfl
    | ask y k' => exact absurd hhd (lateHead_not_ask X ar1 F s1 y k' s2)
  all_goals exact NotFail.shut nofun
end Wired

theorem reply_late_fine' (hX : Fits k X) {s : OnState G} {c : ℕ} {p : Paused G β} {keep : OutputShares} {d : Duty G} {γ : Type}
    {fin : γ → PostCommit G (Option ReadyBatch)} {rest : Last γ → Run G β} (hM : MirrorL k.K s c p keep (serve d keep) fin rest)
    (out : β → Option Bytes) (hL : EndsL out fin rest) (common private' : Bytes) (n : ℕ) (h : Host)
    (f : Feed) (hH : HostIs k h p.H.l.party (s.1.2.2, s.2) f) (hk0 : p.H.l.task.slots = 0) :
    Fine X c p common private' n h (wireAt k X ch (.reply c common private') s.1.1 (s.1.2.2, s.2) f) := by
  have _ := And.intro hX hH
  obtain ⟨l, e, ar, kf, lock, hl, hS, hSec, hat, ha, hLI, hwait, hLate, -, hOk, hopen, hn2, hn23, hbare, -⟩ := hM
  have hk := fun x hx => cut_keys l p.H s.2.1 hSec (ok_disjoint l.task hOk) (by omega) common private' x hx
  have hent := entries_alike (k := k) (X := X) (ch := ch) (b := (s.1.2.2, s.2)) hS hSec
    (w := { s.1.1 with links := s.1.1.links.set c { l with isOpen := false } }) (f := f) (L := stepLine h)
  suffices a : Wired.Shut c (runW k X ch (l.reply k c common private') s.1.1 (s.1.2.2, s.2) f).1.2
      (next X (Run.prog (Here.take k.K common private' >>= fun y => late k.K keep (serve d keep) (kf y.1 y.2) >>= rest) p.H)
        (stepLine h)) ∧ ∀ x, l.cut common private' = some x →
      (runW k X ch (l.reply k c common private') s.1.1 (s.1.2.2, s.2) f).1.1 = some [] → Wired.Tags X common l p.H x from
    fine_of (fun q => paused_reply k p lock keep (serve d keep) kf rest hLate common q n) hl hS hopen hbare hk0 hent hk a.1
      fun x hx _ _ => a.2 x hx
  rw [reply_pre_post, replyPre_eq, take_eq, LawfulMonad.bind_assoc, lTests_bind]
  rcases tests_join l p.H c common private' _ _ s.1.1 (s.1.2.2, s.2) f (stepLine h) rfl hopen hS hbare hent hk with
    ⟨hw, -⟩ | ⟨x, hx, hw, hloc⟩
  · rw [hw]; exact ⟨fun _ _ => linkAt_set rfl, fun _ _ => nofun⟩
  have hn0 : l.n ≠ 0 := by omega
  obtain ⟨hw2, -⟩ := (rest_join k X ch l p.H common x _ (replyPost c) takeRest s.1.1 _ (s.1.2.2, s.2) f h
    (stepLine h) ⟨rfl, rfl, rfl⟩ hS hbare).2 fun h0 => hn0 h0.1
  rw [hw, hw2, hloc, commonW_eq X hS x common s.1.1 s.2.1 hn0]
  dsimp only
  have hl1 : (linkW X l x common s.1.1 s.2.1).runBelow = .inr e := by
    rw [← hat]; unfold linkW keyedW; split <;> rfl
  have hand : (linkW X l x common s.1.1 s.2.1).received x = (headLink X common p.H x).received x := by
    rw [linkW_of_ne X l x common s.1.1 s.2.1 hn0]
    funext b j; simp only [Link.received, headLink, hS.party, hS.last, hS.t]
  obtain ⟨⟨sn, bd⟩, hhead, hecho, hlists, hspread, hlast⟩ := hLI.sent
  dsimp only at hecho hlists hspread hlast
  have hheard := heard_eq ar (commonL X p.H x common) ⟨fun _ => none, (linkW X l x common s.1.1 s.2.1).received x, badOf X l p.H x⟩ hwait hhead
  rw [hecho, hlists, hspread, hlast, hLI.party] at hheard
  simp only [hand] at hheard
  have other (said) (hs : ∀ b, said ≠ .sent b) (hq : ar.heard (commonL X p.H x common)
      ⟨fun _ => none, (linkW X l x common s.1.1 s.2.1).received x, badOf X l p.H x⟩ = some (.inl said)) (w b2) :=
    (post_gen k X ch c l.task _ x _ _ w (s.1.2.2, b2) f e hl1 said _ (coreAt_next_inl X ch e _ _ s.1.2.2 f ar said ha hq) (by simp)).trans
      (runW_put_other k X ch _ c said hs _ _ _)
  by_cases t2 : headT2 X common p.H x
  · rw [other .quiet nofun (by rw [hand, hheard]; exact congrArg some (if_pos t2))]
    exact ⟨fun _ _ => linkAt_set rfl, fun _ e _ => Option.some.inj (hx.symm.trans e) ▸ .inl t2⟩
  replace hheard := hheard.trans (congrArg some (if_neg t2))
  rcases hm : ((p.H.echo.erase p.H.l.party).filter (· ∈ badOf X l p.H x)).min with _ | j <;> rw [hm, ← hand] at hheard
  · refine ⟨?_, fun _ e _ => Option.some.inj (hx.symm.trans e) ▸ .inr hm⟩
    rw [head_ok X common p.H x _ _ _ _ _ _ (headOut_ok X common p.H x _ _ t2 hm), next_run_bind_ok X (tail_late X k.K _ _ _ (hk := by exact hk0)
      (hS.n ▸ hn2) fun a => by have := hn23 (hS.t ▸ a.2); have := hS.n; have := a.1; dsimp only at this; omega)]
    refine late_pass_shut hl1 ha _ (hheard.trans ?_) _ h keep d hL
    rw [hand]; rfl
  · rw [other (.complaint j) nofun hheard]
    exact ⟨fun _ _ => linkAt_set rfl, fun _ _ => nofun⟩
end Refine.MoulinMajorityFull
