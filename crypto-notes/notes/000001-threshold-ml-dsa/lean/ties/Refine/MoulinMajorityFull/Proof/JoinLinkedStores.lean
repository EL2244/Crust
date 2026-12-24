import Refine.MoulinMajorityFull.Proof.JoinLinkedActs
import Refine.MoulinMajorityFull.Proof.JoinLinkedFiles
import Refine.MoulinMajorityFull.Proof.JoinPlanWireLate
import Refine.MoulinMajorityFull.Proof.JoinPointsMirror
open Rust MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull.Filing
open Classical Finset Shared.Games Moulin.Proof Common Refine.MoulinMajorityFull.Msg Refine.MoulinMajorityFull.Wired
variable {G : Setup} {β γ : Type} {k : Kit G} {X : Tables} {ch : Pick} {K : Kem} {d : Duty G} {keep : OutputShares}
  {fin : γ → PostCommit G (Option ReadyBatch)} {rest : Last γ → Run G β} {out : β → Option Bytes}

theorem send_line (hL : EndsL out fin rest) (m : Outgoing G OutputShares) (k') (H : Here G) {L : Line} (hp : L.past = []) :
    (next X (Run.prog (late K keep (serve d keep) (.send m k') >>= rest) H) L).line = some L := by
  obtain ⟨msg, hm⟩ := gives_message (X := X) (H.staged m.step) (m.body keep)
  rw [late_send_next X K keep _ m k' rest H L hp msg (hm L).1]
  split
  · obtain ⟨v, H', e, -⟩ := hL.2 (.last msg) _
    rw [Run.prog, e]; rfl
  · rfl
theorem head_files (hL : EndsL out fin rest) {t : MoulinMajority.Task G} {e : ℕ} {a : OnlineRun G} (ha' : a.own.2 = keep) (H : Here G) {h : Host}
    (made left) (F : PostCommit G γ) (hF : Tidy t (F >>= fin)) (s : State G) (ha : s.runs[e]? = some a) :
    let z := (Tables.ev X.ora (State.settle realHooks e (F >>= fin) s)).2
    let y := next X (Run.prog (late K keep (serve d keep) F >>= rest) H) ⟨[], some h, made, none, left, false⟩
    (z.stored = s.stored ∧ y.line = some ⟨[], some h, made, none, left, false⟩) ∨ ∃ key share, z.stored = (a.party, key, share) :: s.stored ∧
      newHome t = some key.committee ∧ let r := storedAt X d key share H
      if h.Refuses r.rh then ∃ L, y = .done (.error .disk) L
      else ∃ L ∈ y.line, L.host = some { h with files := Function.update h.files (fix 64 r.rh) (some r.keyShare) } := by
  induction F generalizing s with
  | done b =>
    obtain ⟨v, H', u, -⟩ := hL.2 (.done b) H
    refine .inl ⟨?_, by rw [show late K keep (serve d keep) (.done b : PostCommit G γ) = pure (.done b) from rfl, pure_bind, Run.prog, u]; rfl⟩
    rcases hL.1 b with ⟨x, w⟩ | w <;> rw [show (PartySteps.done b >>= fin) = fin b from rfl, w] <;> rfl
  | fail => exact .inl ⟨rfl, rfl⟩
  | send m k' _ => exact .inl ⟨by rw [show (PartySteps.send m k' >>= fin) = .send m _ from rfl, settle_send X e m _ s a ha], send_line hL m k' H rfl⟩
  | ask x k' ih =>
    have e1 : Run.prog (late K keep (serve d keep) (.ask x k') >>= rest) H =
        Run.prog (serve d keep x >>= fun y => late K keep (serve d keep) (k' y) >>= rest) H := by
      show Run.prog ((serve d keep x >>= fun y => late K keep (serve d keep) (k' y)) >>= rest) H = _
      rw [LawfulMonad.bind_assoc (m := StateT (Here G) Prg)]
    have e2 : Tables.ev X.ora (State.settle realHooks e (PartySteps.ask x k' >>= fin) s) = Tables.ev X.ora (State.settle realHooks e
        (k' (Tables.ev X.ora (s.serve a x)).1 >>= fin) (Tables.ev X.ora (s.serve a x)).2) := by
      rw [show (PartySteps.ask x k' >>= fin) = .ask x fun y => k' y >>= fin from rfl]
      simp only [State.settle, ha, Option.elim]
      rw [ev_bind]; rfl
    rw [e1, next_run_bind, e2]
    by_cases hx : ∀ key sh, x ≠ .store key sh
    · rw [(serve_ends X d keep s a x hx H _).2]
      have same : (Tables.ev X.ora (s.serve a x)).2.stored = s.stored := by
        cases x <;> first | exact absurd rfl (hx _ _) | simp only [State.serve, ev_map', ev_pure']
      rw [← same]
      exact ih _ (hF.2.1 _) _ (by rw [serve_runs]; exact ha)
    push Not at hx
    obtain ⟨key, sh, rfl⟩ := hx
    obtain ⟨home, fl⟩ := hF.1 key sh rfl
    obtain ⟨m, k₂, u, -⟩ := fl ()
    obtain ⟨k₃, v⟩ : ∃ k₃, k' () = .send m k₃ := by
      change k' () >>= fin = _ at u
      generalize k' () = q at u
      cases q
      case send => cases u; exact ⟨_, rfl⟩
      case done b => rcases hL.1 b with ⟨x, w⟩ | w <;> exact nomatch w.symm.trans u
      all_goals cases u
    refine .inr ⟨key, sh keep, ?_, home, ?_⟩
    · rw [show k' _ >>= fin = _ from u, settle_send X e m _ _ a (by rw [serve_runs]; exact ha), ← ha']; rfl
    rw [show serve d keep (.store key sh) = store d key (sh keep) from rfl, store_next]
    dsimp only
    generalize storedAt X d key (sh keep) H = r
    simp only [Line.lacks, Line.create, Line.onHost, Bool.false_eq_true, if_false, Host.Refuses]
    cases c0 : h.lacks (fix 64 r.rh)
    · exact (if_pos (.inl rfl)).mpr ⟨_, rfl⟩
    have free : (h.files (fix 64 r.rh)).isNone := by simp only [Host.lacks, Bool.and_eq_true] at c0; exact c0.1
    cases c1 : h.fault 1
    · simp [Host.create, c1]
    cases c2 : h.fault 2
    · simp [Host.create, c1, c2, free, Next.line]
    · simp only [Host.create, c1, c2, free, and_self, if_true, reduceCtorEq, or_self, if_false, v]
      exact ⟨_, send_line hL m k₃ _ rfl, rfl⟩

theorem put_recs (l : Link G) (c said w b f) : (runW k X ch (l.put c said) w b f).1.2.stored = w.stored := by
  have : Wired.Still k X ch (·.stored = w.stored) (l.put c said) := by
    cases said
    case sent b => exact still_bind (still_modify fun _ h => h) fun _ => still_message _ _
    all_goals exact still_bind (still_modify fun _ h => h) fun _ => hold_pure trivial
  exact (this w b f rfl).1
theorem early_recs (l : Link G) {e} (he : l.runBelow = .inl e) (c common private' w b f) :
    (runW k X ch (l.reply k c common private') w b f).1.2.stored = w.stored := by
  refine (?_ : Wired.Still k X ch (·.stored = w.stored) _) w b f rfl |>.1
  rw [reply_pre_post, replyPre_eq]
  unfold wTests
  have post (l₁ : Link G) (x r bad) (h : l₁.runBelow = l.runBelow) : Wired.Still k X ch (·.stored = w.stored) (replyPost c l.task l₁ x r bad) := by
    intro w b f hw
    refine ⟨?_, fun _ _ => trivial⟩
    have := (Cored.lt_down (k := k) (X := X) (ch := ch) (.step l₁ r ⟨fun _ => none, l₁.received x, bad⟩)
      (fun ⟨_, u⟩ => by rw [h, he] at u; cases u) w b f).1
    unfold replyPost
    rw [runW_bind, runW_down, vaultAt_look]; dsimp only
    rw [runW_bind, runW_down] at *; dsimp only at *
    rw [runW_bind, runW_down, vaultAt_look]; dsimp only
    rw [this, if_neg (lt_irrefl _), put_recs, hw]
  have keyed (l₁ : Link G) (x s) : Hold k X ch (·.stored = w.stored) (l₁.keyed k x s) fun l' => l'.runBelow = l₁.runBelow :=
    fun w' b f hw => ⟨(hold_keyed (P := (·.stored = w.stored)) l₁ x s _ b f hw).1, (Cored.lv_keyed l₁ x s w' b f).2⟩
  have rest (w₀ x bad) : Wired.Still k X ch (·.stored = w.stored) (wRest k l common (replyPost c) w₀ x bad) := by
    unfold wRest
    dsimp only
    repeat' first
      | (with_reducible refine post _ _ _ _ ?_); first | exact rfl | assumption
      | rw [pure_bind] | with_reducible refine hold_bind (keyed _ _ _) fun _ _ => ?_
      | with_reducible refine still_bind (still_down _) fun _ => ?_
      | with_reducible refine still_bind (still_hash _ _) fun _ => ?_ | split
  refine still_bind (fun _ _ _ h => ⟨h, fun _ _ => trivial⟩) fun _ => still_bind (still_need _) fun _ =>
    still_bind (still_modify fun _ h => h) fun _ => ?_
  split
  · split
    · exact still_bind (still_entry _ _ _) fun _ => still_bind (still_need _) fun _ => still_bind (still_spoiled _ _) fun _ => rest _ _ _
    · exact still_bind (still_spoiled _ _) fun _ => rest _ _ _
  · exact hold_fail

variable {s : OnState G} {c : ℕ} {p : Paused G β} (common private' : Bytes) (n : ℕ) (h : Host) (f : Feed) (a : Option (Option Bytes))
theorem early_filed0 {rest : Last (PrepResult G) → Run G β} (hM : MirrorE0 k.K s c p rest) (q : RestQuiet rest) :
    Filed X d s (joined (wireAt k X ch (.reply c common private') s.1.1 (s.1.2.2, s.2) f).2.1) c p common h
      (next X (p.prog (some (common, private', n))) ⟨[], some h, [], none, a, false⟩) := by
  obtain ⟨l, e, _, kf, lock, hl, -, -, hat, -, -, -, hE, -⟩ := hM
  refine .inl ⟨Cored.wire_same s _ f fun ⟨_, _, u, v⟩ => (by rw [hl] at u; cases u; rw [hat] at v; cases v), ?_, fun L hL => ?_⟩
  · rw [wire_reply k X ch c common private' s.1.1 _ f l hl]; exact early_recs l hat ..
  · rw [paused_reply_early k p kf lock rest hE] at hL
    exact ((take k.K common private').then ⟨rfl, h, rfl, rfl⟩ (fun y _ _ o => (early k.K _).then o fun e H L o L' u => by
      rw [(q X e H L o.1).2] at u; exact Option.some.inj u ▸ o) L hL).2
theorem early_filed {rest : Last (PrepResult G) → Run G β} (hM : MirrorE k.K s c p rest) (q : RestQuiet rest) :
    Filed X d s (joined (wireAt k X ch (.reply c common private') s.1.1 (s.1.2.2, s.2) f).2.1) c p common h
      (next X (p.prog (some (common, private', n))) ⟨[], some h, [], none, a, false⟩) :=
  early_filed0 common private' n h f a hM.zero q
theorem late_filed (hM : MirrorL k.K s c p keep (serve d keep) fin rest) (hL : EndsL out fin rest)
    (tidy : ∀ a ∈ s.1.2.2.2.runs, ∀ k ∈ a.wait, ∀ r l, Tidy a.transcript.task (k r l)) :
    Filed X d s (joined (wireAt k X ch (.reply c common private') s.1.1 (s.1.2.2, s.2) f).2.1) c p common h
      (next X (p.prog (some (common, private', n))) ⟨[], some h, [], none, a, false⟩) := by
  obtain ⟨l, e, ar, kf, lock, hl, hS, hSec, hat, ha, hLI, hwait, hLate, -, hOk, hopen, hn2, hn23, hbare, htaken, -⟩ := hM
  rw [wire_reply k X ch c common private' s.1.1 _ f l hl, paused_reply k p lock keep (serve d keep) kf rest hLate common private' n,
    reply_pre_post, replyPre_eq, take_eq, LawfulMonad.bind_assoc, lTests_bind]
  rcases tests_join l p.H c common private' _ _ s.1.1 (s.1.2.2, s.2) f ⟨[], some h, [], none, a, false⟩ rfl hopen hS hbare
      (entries_alike hS hSec) (fun x hx => cut_keys l p.H s.2.1 hSec (ok_disjoint l.task hOk) (by omega) common private' x hx) with
    ⟨hw, hloc⟩ | ⟨x, hx, hw, hloc⟩
  · rw [hw, hloc]; exact .inl ⟨rfl, rfl, fun _ u => Option.some.inj u ▸ ⟨h, rfl, rfl⟩⟩
  have hn0 : l.n ≠ 0 := by omega
  have hnH : p.H.l.n ≠ 0 := hS.n ▸ hn0
  obtain ⟨hw2, -⟩ := (rest_join k X ch l p.H common x _ (replyPost c) takeRest s.1.1 _ (s.1.2.2, s.2) f h
    ⟨[], some h, [], none, a, false⟩ ⟨rfl, rfl, rfl⟩ hS hbare).2 fun h0 => hn0 h0.1
  rw [hw, hw2, hloc, rest_late X k.K common p.H x _ h _ _ (hS.n ▸ hn2) (fun u => by
    have := hn23 (hS.t ▸ u.2); have := hS.n; have := u.1; omega) hLI.k0, commonW_eq X hS x common s.1.1 s.2.1 hn0]
  have hSx := same_after X hS (Or.inr htaken) x common s.1.1 s.2.1 h
  have hl1 : (linkW X l x common s.1.1 s.2.1).runBelow = .inr e := by rw [← hat]; unfold linkW keyedW; split <;> rfl
  have keys : (linkW X l x common s.1.1 s.2.1).keys = l.keys := by rw [linkW_of_ne X l x common s.1.1 s.2.1 hn0]
  have hH : let H := hereL X p.H x common h
      H.l.party = p.H.l.party ∧ H.keys = p.H.keys ∧ H.l.digest = List.ofFn (X.hashOf "view" [p.H.l.digest, common]) ∧ H.l.task = p.H.l.task ∧
      H.lists = p.H.lists ∧ H.spread = p.H.spread ∧ H.echo = p.H.echo ∧ H.l.last = p.H.l.last := by
    rw [hereL_of_ne X p.H x common h hnH]
    exact ⟨rfl, rfl, by simp only [dgOf]; rw [if_neg hnH]; rfl, rfl, rfl, rfl, rfl, rfl⟩
  generalize hereL X p.H x common h = H at hSx hH ⊢
  generalize linkW X l x common s.1.1 s.2.1 = l1 at hSx hl1 keys ⊢
  generalize commonL X p.H x common = r
  generalize ((x.ps.filter (tagFails X l p.H x)).map (·.1.2)).toFinset = bad
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := hH
  obtain ⟨⟨sn, bd⟩, hhead, hecho, hlists, hspread, hlast⟩ := hLI.sent
  dsimp only at hecho hlists hspread hlast
  have hheard := heard_eq ar r ⟨fun _ => none, l1.received x, bad⟩ hwait hhead
  rw [hecho, hlists, hspread, hlast, hLI.party, ← e1, ← e5, ← e6, ← e7, ← e8, received_same hSx x] at hheard
  have hte := (takeEnd_ends (X := X) x r bad (lateMid r H) ⟨[], some h, [], none, a, false⟩).2
  have other (said) (hs : ∀ b, said ≠ .sent b) (hq : ar.heard r ⟨fun _ => none, l1.received x, bad⟩ = some (.inl said)) (w b2) :=
    (post_gen k X ch c l.task l1 x r bad w (s.1.2.2, b2) f e hl1 said _ (coreAt_next_inl X ch e _ _ s.1.2.2 f ar said ha hq) (by simp)).trans
      (runW_put_other k X ch _ c said hs _ _ _)
  rw [← received_same hSx x] at hheard
  rw [next_run_bind, hte]
  have hand : (lateMid r H).l.received x = l1.received x := (received_same hSx x).symm
  rw [hand]
  dsimp only at hheard
  by_cases t2 : (lateMid r H).lists ∧ (if (lateMid r H).spread then l1.received x false else r.list) (lateMid r H).l.party ≠
    (lateMid r H).l.last.entry (lateMid r H).l.party
  · rw [other .quiet nofun (hheard.trans (congrArg some (if_pos t2))), if_pos t2, if_pos t2]
    exact .inl ⟨rfl, by simp [joined], fun _ u => Option.some.inj u ▸ ⟨h, rfl, rfl⟩⟩
  rw [if_neg t2, if_neg t2]
  replace hheard := hheard.trans (congrArg some (if_neg t2))
  rcases hm : (((lateMid r H).echo.erase (lateMid r H).l.party).filter (· ∈ bad)).min with _ | j <;>
    rw [show ((H.echo.erase H.l.party).filter (· ∈ bad)).min = _ from hm] at hheard
  swap
  · rw [other (.complaint j) nofun hheard]
    refine .inl ⟨rfl, by simp [joined], fun _ u => ?_⟩
    dsimp only at u
    by_cases z : (lateMid r H).l.task.attempts = 0 <;> simp only [z, if_true, if_false] at u <;> exact Option.some.inj u ▸ ⟨h, rfl, rfl⟩
  have hel : e < s.1.2.2.2.runs.length := (List.getElem?_eq_some_iff.1 ha).1
  rw [post_gen k X ch c l.task l1 x r bad _ (s.1.2.2, _) f e hl1 _ _ (coreAt_next X ch e r _ s.1.2.2 f ar _ ha hheard)
    (by rw [settle_runs_length]; simp)]
  have T := tidy ar (List.mem_of_getElem? ha) _ hwait r (if H.spread then l1.received x false else r.list)
  have := head_files (X := X) (K := k.K) (d := d) hL (e := e) (a := { ar with wait := none, transcript := ⟨ar.transcript.task, r :: ar.transcript.past⟩ })
    hLI.keep (lateMid r H) (h := h) [] a _ T { s.1.2.2.2 with runs := s.1.2.2.2.runs.set e _ } (List.getElem?_set_self hel)
  unfold Filed joined
  dsimp only at this ⊢
  rw [put_recs, (Cored.lt_put _ _ _ _ _ _).1]
  rcases this with ⟨u, v⟩ | ⟨key, share, u, v, w⟩
  · exact .inl ⟨u, by rw [u, if_neg (lt_irrefl _)], fun _ z => Option.some.inj (v.symm.trans z) ▸ ⟨h, rfl, rfl⟩⟩
  · refine .inr ⟨key, share, l, lateMid r H, hl, hLI.party ▸ u, ?_, hLI.task ▸ v, e1, e2, e3, w⟩
    rw [u, if_pos (by simp), hSx.party, hSx.dg, keys, e1]; rfl
end Refine.MoulinMajorityFull.Filing
