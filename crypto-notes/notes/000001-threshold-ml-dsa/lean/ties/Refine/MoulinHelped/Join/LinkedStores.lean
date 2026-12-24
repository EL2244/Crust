import Refine.MoulinHelped.Join.LinkedActs
import Refine.MoulinHelped.Join.LinkedSpec
import Refine.MoulinHelped.Join.LinkedUnkept
import Refine.MoulinHelped.Join.SettleLateReply
open MoulinMajority MoulinHelped
/-! # The record that a reply adds to the game is the share that the session stores -/
noncomputable section
namespace Refine.Helped.Filing
open Classical Finset Shared.Games Moulin.Proof Common Refine.Helped.Msg Refine.Helped.Wired
variable {G : Setup} {β γ δ : Type} {k : Kit G} {X : Tables} {ch : Pick} {K : Kem} {keep : OutputShares}
  {fin : γ → PostCommit G (Option ReadyBatch)} {ready : δ → Option (OutputShares × ReadyBatch × Bytes)}

theorem gives_message (H : Here G) (b : Message G) : ∃ m, ∀ L, EndsP X (H.message b) L (.ok m) L := by
  refine gives_map X _ (gives_mapM X fun f => ?_)
  obtain ⟨x, hx⟩ := gives_entry X H b f
  have tags (w : String) (y : Party G → Bytes) : GivesP X ((x ++ ·.flatten) <$>
      (f.targets H.l.task H.l.party).mapM fun j => H.tag j w H.l.party j (y j)) :=
    gives_map X _ (gives_mapM X fun _ => gives_map X _ (gives_fn X _))
  cases f
  case echo w _ _ _ _ => exact let ⟨z, u⟩ := tags w fun _ => x; ⟨z, fun L => endsP_bind_ok (hx L) (u L)⟩
  case batched w _ => exact let ⟨z, u⟩ := tags w _; ⟨z, fun L => endsP_bind_ok (hx L) (u L)⟩
  all_goals exact ⟨x, fun L => endsP_bind_ok (hx L) (endsP_pure _ _)⟩
theorem send_line {rest : Last γ → Run G β} (hL : ∀ m H, ∃ v H', Yields X (rest (.last m)) H v H') (m : Outgoing G OutputShares) (k') (H : Here G) (L : Line) :
    (next X (Run.prog (late K keep (serve keep) (.send m k') >>= rest) H) L).line = L := by
  obtain ⟨msg, hm⟩ := gives_message (X := X) (H.staged m.step) (m.body keep)
  rw [late_send_next X K keep _ m k' rest H L rfl msg (hm L).1]
  split
  · obtain ⟨v, H', e⟩ := hL msg _
    rw [Run.prog, e]; rfl
  · rfl
theorem settle_reports (e : ℕ) (F : PostCommit G (Option ReadyBatch)) : ∀ (s : State G), ∀ y ∈ s.reports,
    y ∈ (Tables.valueOf X.ora (State.settle realHooks e F s)).2.reports := by
  induction F with
  | done b => exact fun s y h => h
  | fail => exact fun s y h => h
  | send m k' _ => intro s y h; simp only [State.settle]; cases s.runs[e]? <;> exact h
  | ask x k' ih =>
    intro s y h
    simp only [State.settle]
    rcases s.runs[e]? with _ | a
    · exact h
    simp only [Option.elim]
    rw [ev_bind]
    refine ih _ _ y ?_
    cases x <;> simp only [State.serve, realHooks, id, ev_map', ev_pure'] <;> first | exact h | exact List.mem_cons_of_mem _ h
/-- The steps up to their next round, in the game and in the session. -/
theorem head_files {rest : Last γ → Run G (Last δ)} {t : MoulinHelped.Task G} (hL : EndsBy ready t keep fin rest) {P : KeyInfo → Prop} {e : ℕ}
    {a : OnlineRun G} (ha' : a.own.2 = keep) (H : Here G) (L : Line) (F : PostCommit G γ) (hF : Tidy t P (Poolless t) (F >>= fin)) (s : State G)
    (ha : s.runs[e]? = some a) :
    let z := (Tables.valueOf X.ora (State.settle realHooks e (F >>= fin) s)).2
    let y := next X (Run.prog (late K keep (serve keep) F >>= rest) H) L
    ((z.stored = s.stored ∧ y.line = L) ∨ ∃ key share, z.stored = (a.party, key, share) :: s.stored ∧ newHome t = some key.committee ∧
      (KeepsOf t key ∧ P key) ∧ cut (5912, 2608) share = share ∧ (∃ a' k, z.runs[e]? = some a' ∧ a'.wait = some k ∧ Reports key k) ∧
      y.line = { L with stored := some ⟨H.l.digest, key.rho, key.t, share, H.stores⟩ }) ∧
    ((∀ a', z.runs[e]? = some a' → a.result = none → a'.result = none) ∨ ∃ v H' L', y = .done (.ok (.done v, H')) L' ∧ ready v ≠ none) := by
  have hel : e < s.runs.length := (List.getElem?_eq_some_iff.1 ha).1
  have flies (m : Outgoing G OutputShares) (k₂) (s : State G) (ha : s.runs[e]? = some a) : ∃ a', (Tables.valueOf X.ora
      (State.settle realHooks e (.send m k₂) s)).2.runs[e]? = some a' ∧ a'.wait = some k₂ ∧ a'.result = a.result := by
    rw [settle_send X e m _ s a ha]
    exact ⟨_, List.getElem?_set_self (List.getElem?_eq_some_iff.1 ha).1, rfl, rfl⟩
  induction F generalizing s with
  | done b =>
    have e0 : Run.prog (late K keep (serve keep) (.done b : PostCommit G γ) >>= rest) H = ((rest (.done b)).run H).run := rfl
    obtain ⟨v, H', u, -⟩ := hL.1.1.2 X (.done b) H
    refine ⟨.inl ⟨?_, by rw [e0, u]; rfl⟩, ?_⟩
    · rcases hL.1.1.1 b with ⟨x, w⟩ | w <;> rw [show (PartySteps.done b >>= fin) = fin b from rfl, w] <;> rfl
    rw [show (PartySteps.done b >>= fin) = fin b from rfl]
    rcases hL.1.1.1 b with ⟨_ | y, w⟩ | w
    · refine .inl fun a' u _ => ?_
      rw [w] at u
      simp only [State.settle, ev_pure', List.getElem?_modify, ha] at u
      simp at u; rw [← u]; rfl
    · have ht : newHome t = none := by
        by_contra n
        have : Tidy t P (Poolless t) (fin b) := hF
        rw [w] at this; cases this n
      obtain ⟨v, u, r⟩ := hL.2.2 X b y H ht w
      exact .inr ⟨v, H, L, by rw [e0, u], r⟩
    · refine .inl fun a' u v => ?_
      rw [w] at u
      cases ha.symm.trans u; exact v
  | fail => exact ⟨.inl ⟨rfl, rfl⟩, .inl fun a' u v => by cases ha.symm.trans u; exact v⟩
  | send m k' _ =>
    refine ⟨.inl ⟨by rw [show (PartySteps.send m k' >>= fin) = .send m _ from rfl, settle_send X e m _ s a ha], send_line (fun _ _ => let ⟨v, H', a, _⟩ := hL.1.1.2 X _ _; ⟨v, H', a⟩) m k' H L⟩,
      .inl fun a' u v => ?_⟩
    obtain ⟨a'', w, -, z⟩ := flies m (fun r l => k' r l >>= fin) s ha
    cases w.symm.trans u; exact z.trans v
  | ask x k' ih =>
    have e1 : Run.prog (late K keep (serve keep) (.ask x k') >>= rest) H =
        Run.prog (serve keep x >>= fun y => late K keep (serve keep) (k' y) >>= rest) H := by
      show Run.prog ((serve keep x >>= fun y => late K keep (serve keep) (k' y)) >>= rest) H = _
      rw [LawfulMonad.bind_assoc (m := StateT (Here G) Prg)]
    have e2 : Tables.valueOf X.ora (State.settle realHooks e (PartySteps.ask x k' >>= fin) s) = Tables.valueOf X.ora (State.settle realHooks e
        (k' (Tables.valueOf X.ora (s.serve a x)).1 >>= fin) (Tables.valueOf X.ora (s.serve a x)).2) := by
      rw [show (PartySteps.ask x k' >>= fin) = .ask x fun y => k' y >>= fin from rfl]
      simp only [State.settle, ha, Option.elim]
      rw [ev_bind]; rfl
    rw [e1, next_run_bind, e2]
    by_cases hx : ∀ key sh, x ≠ .store key sh
    · rw [(serve_ends X keep s a x hx H _).2]
      have same : (Tables.valueOf X.ora (s.serve a x)).2.stored = s.stored := by
        cases x <;> first | exact absurd rfl (hx _ _) | simp only [State.serve, ev_map', ev_pure']
      rw [← same]
      exact ih _ (hF.2.1 _) _ (by rw [serve_runs]; exact ha) (by rw [serve_runs]; exact hel)
    push Not at hx
    obtain ⟨key, sh, rfl⟩ := hx
    obtain ⟨home, fl⟩ := hF.1 key sh rfl
    obtain ⟨m, k₂, u, rep, kp, ct⟩ := fl ()
    obtain ⟨k₃, v⟩ : ∃ k₃, k' () = .send m k₃ := by
      change k' () >>= fin = _ at u
      generalize k' () = q at u
      cases q
      case send => cases u; exact ⟨_, rfl⟩
      case done b => rcases hL.1.1.1 b with ⟨x, w⟩ | w <;> exact nomatch w.symm.trans u
      all_goals cases u
    have ha2 : (Tables.valueOf X.ora (s.serve a (.store key sh))).2.runs[e]? = some a := by rw [serve_runs]; exact ha
    obtain ⟨a', w1, w2, w3⟩ := flies m k₂ _ ha2
    rw [show k' _ >>= fin = _ from u]
    refine ⟨.inr ⟨key, sh keep, ?_, home, kp, ct keep, ⟨a', k₂, w1, w2, rep⟩, ?_⟩, .inl fun b z n => ?_⟩
    · rw [settle_send X e m _ _ a ha2, ← ha']; rfl
    · show (next X (Run.prog (late K keep (serve keep) (k' ()) >>= rest) H) _).line = _
      rw [v]; exact send_line (fun _ _ => let ⟨v, H', a, _⟩ := hL.1.1.2 X _ _; ⟨v, H', a⟩) m k₃ H _
    · cases w1.symm.trans z; exact w3.trans n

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
  have rest (w₀ x bad) : Wired.Still k X ch (·.stored = w.stored) (wRest k l common (replyOwe c) w₀ x bad) := by
    unfold wRest
    dsimp only
    repeat' first
      | (with_reducible refine still_owe fun _ _ _ => post _ _ _ _ ?_); first | exact rfl | assumption
      | rw [pure_bind] | with_reducible refine hold_bind (keyed _ _ _) fun _ _ => ?_
      | with_reducible refine still_bind (still_down _) fun _ => ?_
      | with_reducible refine still_bind (still_facts _ _ _ _) fun _ => ?_
      | with_reducible refine still_bind (still_hash _ _) fun _ => ?_ | split
  refine still_bind (fun _ _ _ h => ⟨h, fun _ _ => trivial⟩) fun _ => still_bind (still_need _) fun _ =>
    still_bind (still_modify fun _ h => h) fun _ => ?_
  split
  · split
    · exact still_bind (still_entry _ _ _) fun _ => still_bind (still_need _) fun _ => still_bind (still_spoiled _ _) fun _ => rest _ _ _
    · exact still_bind (still_spoiled _ _) fun _ => rest _ _ _
  · exact hold_fail

theorem entries_alike {l : Link G} {H : Here G} {b : GameState G × Safe G × KemState G} (hS : Same l H.l) (hSec : Secrets b.2.1 l H) {w f L} :
    ∀ fd ∈ l.fields, l.party ∈ fd.senders l.task → Msg.Alike k X ch w b f L (l.entry l.last fd) (H.entry l.last fd) := by
  intro fd hfd hse
  refine Msg.alike_entry l H fd hS (fun j => (hSec.sent j).1) hSec.seeds (fun h1 j hj => hSec.runs (by omega) j hj) ?_ l.last
  intro by' hb hn c hc
  subst hb
  have hr := Msg.octets_late l by' hfd hn
  exact hSec.audited (by rw [hr] at hse; simpa [Field.senders, Finset.mem_sort] using hse) c hc

variable {s : OnState G} {c : ℕ} {p : Paused G (Last δ)} (common private' : Bytes) (h : Host) (f : Feed) (a : Option (Option Bytes))
theorem ite_line {α : Type} {P : Prop} [Decidable P] {x : Next α} {m k L} (h : x.line = L) : (if P then x else .wait m k L).line = L := by
  split; exacts [h, rfl]
theorem early_line {rest : Last (PrepResult G) → Run G (Last δ)} (q : RestQuiet rest) (F : PreCommit G (PrepResult G)) (H : Here G) (L : Line) :
    (next X (Run.prog (early K F >>= rest) H) L).line = L := by
  cases F with
  | done κ => exact q.1 X _ H L
  | fail => rfl
  | ask x => exact x.elim
  | send m k' =>
    obtain ⟨msg, hm⟩ := gives_message (X := X) (H.staged m.step) (m.body H.own)
    rw [early_send_next X K m k' rest H L rfl msg (hm L).1]
    exact ite_line (q.1 X _ _ L)
/-- A reply before the commit point adds no record, and the session stores nothing. -/
theorem early_booked {rest : Last (PrepResult G) → Run G (Last δ)} {l : Link G} {n : ℕ} (hl : s.1.1.links[c]? = some l) (hat : l.runBelow = .inl n)
    (q : RestQuiet rest) (kf : Broadcast G → (Party G → Vals) → PreCommit G (PrepResult G)) {e}
    (he : (∃ L', e = .done (.error .spent) L' ∧ L'.stored = none) ∨ e = next X (Run.prog (Here.take0 k.K common private' >>= fun y =>
      early k.K (kf y.1 y.2) >>= rest) p.H) ⟨h, a, none⟩) :
    Booked ready s (joined (wireAt k X ch (.reply c common private') s.1.1 (s.1.2.2, s.2) f).2.1) c p e := by
  have none : e.line.stored = none := by
    rcases he with ⟨L', rfl, u⟩ | rfl
    · exact u
    rcases (take0_leads (X := X) k.K (H := p.H) common private').then _ ⟨h, a, none⟩ with ⟨_, L', u, v⟩ | ⟨y, H', L', -, v, u⟩ <;> rw [u]
    · exact v
    · rw [early_line q]; exact v
  refine ⟨?_, fun _ => .inl (Cored.early_unkept hl hat common private' f), fun key ⟨_, _, _, _, u, v, _⟩ => ?_⟩
  · unfold Filed; rw [none]
    refine ⟨Cored.wire_same s _ f fun ⟨_, _, u, v⟩ => (by rw [hl] at u; cases u; rw [hat] at v; cases v), ?_⟩
    rw [wire_reply k X ch c common private' s.1.1 _ f l hl]; exact early_recs l hat ..
  · rw [hl] at u; cases u; rw [hat] at v; cases v
theorem put_core (l : Link G) (c said w b f) : (runW k X ch (l.put c said) w b f).2.1.1 = b.1 := Cored.put_core l c said w b f
/-- A reply past the commit point, on the take without the audit's test. -/
theorem late_booked0 {rest : Last γ → Run G (Last δ)} {l : Link G} {e : ℕ} {ar : OnlineRun G}
    {kf : Broadcast G → (Party G → Vals) → PostCommit G γ}
    (hl : s.1.1.links[c]? = some l) (hS : Same l p.H.l) (hSec : Secrets s.2.1 l p.H) (hat : l.runBelow = .inr e)
    (ha : s.1.2.2.2.runs[e]? = some ar) (hLI : LateIs ar p.H keep) (hwait : ar.wait = some fun r lst => kf r lst >>= fin)
    (hOk : l.task.Ok) (hopen : l.isOpen = true) (hn2 : 2 ≤ l.n) (hn23 : l.task matches .keygen _ → 23 ≤ l.n) (htaken : l.taken = p.H.l.taken)
    (hL : EndsBy ready p.H.l.task keep fin rest) (tidy : Tidied s.1.2.2.1.committed s.1.2.2.2) :
    Booked ready s (joined (wireAt k X ch (.reply c common private') s.1.1 (s.1.2.2, s.2) f).2.1) c p
      (next X (Run.prog (Here.take0 k.K common private' >>= fun y => late k.K keep (serve keep) (kf y.1 y.2) >>= rest) p.H) ⟨h, a, none⟩) := by
  have hbare : p.H.bare = false := rfl
  have hc : c < s.1.1.links.length := (List.getElem?_eq_some_iff.1 hl).1
  have hel : e < s.1.2.2.2.runs.length := (List.getElem?_eq_some_iff.1 ha).1
  -- a halt, where the records stand and the link points at steps that keep what they kept
  have halted {s' : OnState G} {ee L} (r1 : s'.1.2.2.2.stored = s.1.2.2.2.stored) (r2 : s'.1.1.stored = s.1.1.stored) (r3 : L.stored = none)
      (r4 : LinkAt c (·.runBelow = .inr e) s'.1.1) (r5 : ∀ a', s'.1.2.2.2.runs[e]? = some a' → a'.result = ar.result) :
      Booked ready s s' c p (.done (.error ee) L) := by
    refine ⟨?_, fun u => .inl fun l' n a' x y z => ?_, fun _ _ ⟨_, _, u⟩ => nomatch u⟩
    · unfold Filed; rw [show (Next.done (.error ee) L : Next (Except Halt (Last δ × Here G))).line.stored = none from r3]; exact ⟨r1, r2⟩
    · cases (r4 l' x).symm.trans y; rw [r5 a' z]; exact u l e ar hl hat ha
  rw [wire_reply k X ch c common private' s.1.1 _ f l hl, reply_pre_post, replyPre_eq, take_eq, LawfulMonad.bind_assoc, lTests_bind]
  rcases tests_join l p.H c common private' _ _ s.1.1 (s.1.2.2, s.2) f ⟨h, a, none⟩ rfl hopen hS hbare
      (entries_alike hS hSec) (fun x hx => cut_keys l p.H s.2.1 hSec (ok_disjoint l.task hOk) (by omega) common private' x hx) with
    ⟨hw, ee, -, hloc⟩ | ⟨x, hx, hw, hloc⟩
  · rw [hw, hloc]; exact halted rfl rfl rfl (linkAt_set hat) fun _ u => by cases ha.symm.trans u; rfl
  have hn0 : l.n ≠ 0 := by omega
  have hnH : p.H.l.n ≠ 0 := hS.n ▸ hn0
  obtain ⟨hw2, -⟩ := (rest_join k X ch l p.H common x _ (replyOwe c) takeRest s.1.1 _ (s.1.2.2, s.2) f h
    ⟨h, a, none⟩ ⟨rfl, rfl, rfl⟩ hS (.inl (hS.short.trans hLI.long))).2 fun h0 => hn0 h0.1
  rw [hw, hw2, hloc, rest_late X k.K common p.H x _ h _ _ (hS.n ▸ hn2) (fun u => by
    have := hn23 (hS.t ▸ u.2); have := hS.n; have := u.1; omega) hLI.k0, commonW_eq X hS x common s.1.1 s.2.1 hn0]
  have hSx := same_after X hS (Or.inr htaken) x common s.1.1 s.2.1 h
  have hl1 : (linkW X l x common s.1.1 s.2.1).runBelow = .inr e := by rw [← hat]; unfold linkW keyedW; split <;> rfl
  have long : (linkW X l x common s.1.1 s.2.1).fast = false := (linkW_short X l x common _ _).trans (hS.short.trans hLI.long)
  have keys : (linkW X l x common s.1.1 s.2.1).keys = l.keys := by rw [linkW_of_ne X l x common s.1.1 s.2.1 hn0]
  have hH : let H := hereL X p.H x common h
      H.l.party = p.H.l.party ∧ H.keys = p.H.keys ∧ True ∧ H.l.task = p.H.l.task ∧
      H.lists = p.H.lists ∧ H.spread = p.H.spread ∧ H.echo = p.H.echo ∧ H.l.last = p.H.l.last := by
    rw [hereL_of_ne X p.H x common h hnH]
    exact ⟨rfl, rfl, trivial, rfl, rfl, rfl, rfl, rfl⟩
  generalize hereL X p.H x common h = H at hSx hH ⊢
  generalize linkW X l x common s.1.1 s.2.1 = l1 at hSx hl1 keys long ⊢
  generalize commonL X p.H x common = r
  generalize ((x.ps.filter (tagFails X l p.H x)).map (·.1.2)).toFinset = bad
  obtain ⟨y₀, ow, o1⟩ := owe_any k X ch (b := (s.1.2.2, safeW k X l x common s.2.1 s.2.2, s.2.2)) (f := f) (.inl long) c l.task x r bad
    { s.1.1 with links := s.1.1.links.set c { l with isOpen := false } }
  rw [o1]
  replace hSx := hSx.owed y₀ ow
  replace hl1 : ({ l1 with ctx := y₀, owed := ow } : Link G).runBelow = .inr e := hl1
  replace keys : ({ l1 with ctx := y₀, owed := ow } : Link G).keys = l.keys := keys
  replace long : ({ l1 with ctx := y₀, owed := ow } : Link G).fast = false := long
  generalize ({ l1 with ctx := y₀, owed := ow } : Link G) = l1 at hSx hl1 keys long ⊢
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := hH
  obtain ⟨⟨sn, bd⟩, hhead, hecho, hlists, hspread, hlast⟩ := hLI.sent
  dsimp only at hecho hlists hspread hlast
  have hheard := heard_eq ar r ⟨fun _ => none, l1.received x, bad⟩ hwait hhead
  rw [hecho, hlists, hspread, hlast, hLI.party, ← e1, ← e5, ← e6, ← e7, ← e8, handed_same hSx x] at hheard
  have hte := (takeEnd_ends (X := X) x r bad (lateMid r H) ⟨h, a, none⟩).2
  have other (said) (hs : ∀ b, said ≠ .sent b) (hq : ar.heard r ⟨fun _ => none, l1.received x, bad⟩ = some (.inl said)) (w b2) :=
    (post_gen k X ch c l.task l1 x r bad w (s.1.2.2, b2) f e hl1 long said _ (coreAt_next_inl X ch e _ _ s.1.2.2 f ar said ha hq) (by simp)).trans
      ((congrArg (fun y => runW k X ch (Link.put _ c y) _ _ _) (show l1.deposits said = said by cases said <;> first | rfl | exact absurd rfl (hs _))).trans
        (runW_put_other k X ch _ c said hs _ _ _))
  have quiet : ∀ a', (s.1.2.2.2.runs.set e { ar with wait := none, transcript := ⟨ar.transcript.task, r :: ar.transcript.past⟩ })[e]? = some a' → a'.result = ar.result := fun _ u => by
    rw [List.getElem?_set_self hel] at u; cases u; rfl
  rw [← handed_same hSx x] at hheard
  rw [next_run_bind, hte]
  have hand : (lateMid r H).l.received x = l1.received x := (handed_same hSx x).symm
  rw [hand]
  dsimp only at hheard
  by_cases t2 : (lateMid r H).lists ∧ (if (lateMid r H).spread then l1.received x false else r.list) (lateMid r H).l.party ≠
    (lateMid r H).l.last.entry (lateMid r H).l.party
  · rw [other .quiet nofun (hheard.trans (congrArg some (if_pos t2))), if_pos t2, if_pos t2]
    exact halted rfl (by simp [joined]) rfl (linkAt_set hl1) quiet
  rw [if_neg t2, if_neg t2]
  replace hheard := hheard.trans (congrArg some (if_neg t2))
  rcases hm : (((lateMid r H).echo.erase (lateMid r H).l.party).filter (· ∈ bad)).min with _ | j <;>
    rw [show ((H.echo.erase H.l.party).filter (· ∈ bad)).min = _ from hm] at hheard
  swap
  · rw [other (.complaint j) nofun hheard]
    by_cases z : (lateMid r H).l.task.attempts = 0 <;> simp only [z, if_true, if_false] <;>
      exact halted rfl (by simp [joined]) rfl (linkAt_set hl1) quiet
  rw [post_gen k X ch c l.task l1 x r bad _ (s.1.2.2, _) f e hl1 long _ _ (coreAt_next X ch e r _ s.1.2.2 f ar _ ha hheard)
    (by rw [settle_runs_length]; simp)]
  have T := tidy ar (List.mem_of_getElem? ha) _ hwait r (if H.spread then l1.received x false else r.list)
  have := head_files (X := X) (K := k.K) (hLI.task ▸ hL) (e := e) (a := { ar with wait := none, transcript := ⟨ar.transcript.task, r :: ar.transcript.past⟩ })
    hLI.keep (lateMid r H) ⟨h, a, none⟩ _ T { s.1.2.2.2 with runs := s.1.2.2.2.runs.set e _ } (List.getElem?_set_self hel)
  unfold Booked Filed Unkept Reporting joined
  dsimp only at this ⊢
  rw [put_recs, put_core]
  generalize hw' : (runW k X ch (Link.put _ c _) _ _ f).1.2 = w'
  have link : LinkAt c (·.runBelow = .inr e) w' := hw' ▸ fun l' u => (Cored.put_link _ _ _ _ _ _ l' u).trans hl1
  have here : ∃ l', w'.links[c]? = some l' := by
    have : w'.links.length = s.1.1.links.length := by
      rw [← hw', Cored.put_length, apply_ite Wires.links, ite_self]; exact List.length_set
    exact ⟨_, List.getElem?_eq_getElem (this ▸ hc)⟩
  refine ⟨?_, fun u => this.2.imp (fun v l' n a' x y z => ?_) .inr, fun key ⟨l₀, n, a₀, k₀, x₁, x₂, x₃, x₄, x₅⟩ _ => ?_⟩
  · rcases this.1 with ⟨u, v⟩ | ⟨key, share, u, v, w, ct, ⟨a', k', y₁, y₂, y₃⟩, z⟩
    · erw [v]; exact ⟨u, by rw [u, if_neg (lt_irrefl _)]⟩
    · erw [z]
      obtain ⟨l', hl'⟩ := here
      refine ⟨key, l, e, ar, hl, hat, ha, hLI.party ▸ u, ?_, rfl, rfl, hLI.task ▸ v, hLI.task ▸ w.1, hLI.task ▸ hLI.party ▸ w.2,
        ⟨l', e, a', k', hl', link l' hl', y₁, y₂, y₃⟩, ct, ?_, fun i hi hne => hSec.keys i (hS.t ▸ hi) (hS.party ▸ hne) (.inl (by omega))⟩
      · rw [u, if_pos (by simp), hSx.party, hSx.dg, keys, e1]; rfl
      · funext n; show H.stores n = _; unfold Here.stores; rw [e1, e2]
  · cases (link l' x).symm.trans y; exact v a' z (u l e ar hl hat ha)
  · cases hl.symm.trans x₁; cases hat.symm.trans x₂; cases ha.symm.trans x₃; cases hwait.symm.trans x₄
    obtain ⟨k', u⟩ := x₅ r (if H.spread then l1.received x false else r.list)
    dsimp only at u
    rw [u]
    simp only [State.settle, List.getElem?_set_self hel, Option.elim]
    rw [ev_bind]
    exact settle_reports e _ _ _ (by rw [← hLI.party]; exact List.mem_cons_self)
/-- A reply past the commit point adds to the records what the session stores. -/
theorem late_booked {rest : Last γ → Run G (Last δ)} (hM : MirrorL k.K s c p keep (serve keep) fin rest) (hL : EndsBy ready p.H.l.task keep fin rest)
    (tidy : Tidied s.1.2.2.1.committed s.1.2.2.2) :
    Booked ready s (joined (wireAt k X ch (.reply c common private') s.1.1 (s.1.2.2, s.2) f).2.1) c p
      (next X (p.prog (some (common, private'))) ⟨h, a, none⟩) := by
  obtain ⟨l, e, ar, kf, lock, hl, hS, hSec, hat, ha, hLI, hwait, hLate, -, hOk, hopen, hn2, hn23, -, htaken, -⟩ := hM
  have B := late_booked0 (k := k) (X := X) (ch := ch) common private' h f a hl hS hSec hat ha hLI hwait hOk hopen hn2 hn23 htaken hL tidy
  rw [paused_reply k p lock keep (serve keep) kf rest hLate common private']
  rcases take_spent_where X k.K common private' _ p.H ⟨h, a, none⟩ with ⟨u, -, t⟩ | u <;> rw [u]
  swap
  · exact B
  refine ⟨?_, fun _ => .inr (.inl ⟨_, rfl⟩), fun _ _ ⟨_, _, v⟩ => nomatch v⟩
  have := B.1
  unfold Filed at this ⊢
  split at this
  · exact this
  · obtain ⟨key, _, _, _, _, _, _, _, _, _, _, v, -⟩ := this
    revert v t; cases p.H.l.task <;> simp [newHome, Task.attempts]
end Refine.Helped.Filing
