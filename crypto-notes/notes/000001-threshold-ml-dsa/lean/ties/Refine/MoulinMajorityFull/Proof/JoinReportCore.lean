import Refine.MoulinMajorityFull.Proof.JoinFrameQuiet
import Refine.MoulinMajorityFull.Proof.JoinLinkedSpec
import Refine.MoulinMajorityFull.Proof.JoinLinkedWire
import Refine.MoulinMajorityFull.Proof.JoinOnlineJoin
import Refine.MoulinMajorityFull.Proof.JoinPlanWireLate
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull.Reporting
open Classical Finset Shared.Games Moulin.Proof Common Refine.MoulinMajorityFull.Msg Refine.MoulinMajorityFull.Wired
variable {G : Setup} {β γ : Type} {k : Kit G} {X : Tables} {ch : Pick}

theorem settle_ask {e : ℕ} {a : OnlineRun G} {s : State G} (ha : s.runs[e]? = some a) (x k') :
    Tables.ev X.ora (State.settle realHooks e (PartySteps.ask x k') s) = Tables.ev X.ora (State.settle realHooks e
      (k' (Tables.ev X.ora (s.serve a x)).1) (Tables.ev X.ora (s.serve a x)).2) := by
  simp only [State.settle, ha, Option.elim]
  rw [ev_bind]; rfl
theorem settle_keeps {e : ℕ} {a : OnlineRun G} (F : PostCommit G (Option ReadyBatch)) (s : State G) (ha : s.runs[e]? = some a) {y}
    (hy : y ∈ s.reports) : y ∈ (Tables.ev X.ora (State.settle realHooks e F s)).2.reports := by
  induction F generalizing s with
  | done b => exact hy
  | fail => exact hy
  | send m k' _ => rw [settle_send X e m _ s a ha]; exact hy
  | ask x k' ih =>
    rw [settle_ask ha]
    refine ih _ _ (by rw [serve_runs]; exact ha) ?_
    cases x <;> simp only [State.serve, ev_map', ev_pure'] <;> first | exact hy | exact List.mem_cons_of_mem _ hy
theorem settle_reports {e : ℕ} {a : OnlineRun G} {s : State G} (ha : s.runs[e]? = some a) (key k') :
    (a.party, key) ∈ (Tables.ev X.ora (State.settle realHooks e (.ask (.report key) k') s)).2.reports := by
  rw [settle_ask ha]
  exact settle_keeps _ _ (by rw [serve_runs]; exact ha) List.mem_cons_self
theorem settle_stored {t : MoulinMajority.Task G} {e : ℕ} {a : OnlineRun G} (F : PostCommit G (Option ReadyBatch)) (hF : Tidy t F) (s : State G)
    (ha : s.runs[e]? = some a) {j key sh} :
    let z := (Tables.ev X.ora (State.settle realHooks e F s)).2
    z.stored = (j, key, sh) :: s.stored → (KeepsOf t key ∧ cut (2944, 1280) sh = sh) ∧ ∃ a' k', z.runs[e]? = some a' ∧ a'.wait = some k' ∧ Reports key k' := by
  induction F generalizing s with
  | done b => exact fun u => absurd u.symm (List.cons_ne_self _ _)
  | fail => exact fun u => absurd u.symm (List.cons_ne_self _ _)
  | send m k' _ => rw [settle_send X e m _ s a ha]; exact fun u => absurd u.symm (List.cons_ne_self _ _)
  | ask x k' ih =>
    rw [settle_ask ha]
    have ha' : (Tables.ev X.ora (s.serve a x)).2.runs[e]? = some a := by rw [serve_runs]; exact ha
    by_cases hx : ∀ key sh, x ≠ .store key sh
    · have same : (Tables.ev X.ora (s.serve a x)).2.stored = s.stored := by
        cases x <;> first | exact absurd rfl (hx _ _) | simp only [State.serve, ev_map', ev_pure']
      rw [← same]
      exact ih _ (hF.2.1 _) _ ha'
    push Not at hx
    obtain ⟨key', sh', rfl⟩ := hx
    obtain ⟨m, k₂, u, v, w⟩ := (hF.1 key' sh' rfl).2 ()
    rw [show k' _ = _ from u, settle_send X e m _ _ a ha']
    intro _ z
    obtain rfl : key' = key := congrArg (fun y : Party G × KeyInfo × Vals => y.2.1) (List.cons.inj z).1
    obtain rfl : sh' a.own.2 = sh := congrArg (fun y : Party G × KeyInfo × Vals => y.2.2) (List.cons.inj z).1
    exact ⟨⟨w.1, w.2 _⟩, _, k₂, List.getElem?_set_self (List.getElem?_eq_some_iff.1 ha').1, rfl, v⟩
variable (k X ch) in
def Off {α : Type} (x : W G α) : Prop := ∀ w b f, (runW k X ch x w b f).2.1.1 = b.1
theorem Off.bind {α : Type} {x : W G α} {g : α → W G β} (hx : Off k X ch x) (hg : ∀ a, Off k X ch (g a)) : Off k X ch (x >>= g) := by
  intro w b f
  have := hx w b f
  rw [runW_bind]
  rcases e : runW k X ch x w b f with ⟨⟨_ | a, w'⟩, b', f'⟩ <;> rw [e] at this
  exacts [this, (hg a w' b' f').trans this]
theorem off_pure {a : β} : Off k X ch (pure a) := fun _ _ _ => rfl
theorem Off.map {x : W G β} (g : β → γ) (hx : Off k X ch x) : Off k X ch (g <$> x) := by
  rw [map_eq_pure_bind]; exact hx.bind fun _ => off_pure
theorem off_mapM {l : List β} {g : β → W G γ} (hg : ∀ x, Off k X ch (g x)) : Off k X ch (l.mapM g) := by
  induction l with
  | nil => exact off_pure
  | cons a l ih => rw [List.mapM_cons]; exact (hg a).bind fun _ => ih.bind fun _ => off_pure
theorem off_sec (x h) : Off k X ch (MoulinMajority.down (.sec x h)) := fun _ _ _ => rfl
theorem off_audit (l b) : Off k X ch (MoulinMajority.down (.audit l b)) := fun _ z f => by
  have : Cored.Asks (fun q : StepCall G ⊕ SecretCall G => q.isRight = true) (Vault.answer false (.audit l b)) :=
    (Cored.asks_mapM (fun _ => by exact .ask rfl fun _ => .ret) _).map _
  show (vaultAt k X ch (.audit l b) z f).2.1.1 = z.1
  refine this.keeps (I := fun b' : Cored.Under G => b'.1 = z.1) ?_ z f rfl
  rintro (x | x) s f a i
  · cases a
  · exact i
theorem off_message (l : Link G) (b : Message G) : Off k X ch (l.message b) := by
  refine .map _ (off_mapM fun f => .bind ?_ fun x => ?_)
  · cases f <;> try exact off_pure
    simp only [Link.entry]
    split
    exacts [.map _ (off_mapM fun _ => off_sec _ _), .map _ (off_mapM fun _ => off_sec _ _), off_audit _ _]
  · split
    exacts [.map _ (off_mapM fun _ => off_sec _ _), .map _ (off_mapM fun _ => off_sec _ _), off_pure]
theorem put_link (l : Link G) (c said w b f) :
    ∃ l', (runW k X ch (l.put c said) w b f).1.2.links = w.links.set c l' ∧ l'.runBelow = l.runBelow ∧
      (runW k X ch (l.put c said) w b f).2.1.1 = b.1 := by
  by_cases hs : ∃ B, said = .sent B
  · obtain ⟨B, rfl⟩ := hs
    rw [online_runW_put_sent]
    have keep (w' : Wires G) := Frame.Quiet.message (k := k) (X := X) (ch := ch) l B w' b f
    exact ⟨_, congrArg Wires.links (keep _).1, rfl, off_message l B _ b f⟩
  · rw [runW_put_other k X ch l c said fun B e => hs ⟨B, e⟩]; exact ⟨_, rfl, rfl, rfl⟩
variable {s : OnState G} {c : ℕ} {p : Paused G β} {d : Duty G} {keep : OutputShares} {fin : γ → PostCommit G (Option ReadyBatch)} {rest : Last γ → Run G β}
def Cases (X : Tables) (s s' : OnState G) (c : ℕ) (p : Paused G β) (y : Next (Except Halt (β × Here G))) : Prop :=
  (s'.1.2.2.2.stored = s.1.2.2.2.stored ∧ ∀ v L, y ≠ .done (.ok v) L) ∨
  ∃ l e ar kf r lst l', s.1.1.links[c]? = some l ∧ l.runBelow = .inr e ∧ s.1.2.2.2.runs[e]? = some ar ∧ ar.wait = some kf ∧
    ar.party = p.H.l.party ∧ ar.transcript.task = p.H.l.task ∧ s'.1.1.links[c]? = some l' ∧ l'.runBelow = .inr e ∧
    s'.1.2.2.2 = (Tables.ev X.ora (State.settle realHooks e (kf r lst) { s.1.2.2.2 with
      runs := s.1.2.2.2.runs.set e { ar with wait := none, transcript := ⟨ar.transcript.task, r :: ar.transcript.past⟩ } })).2
theorem late_cases (hM : MirrorL k.K s c p keep (serve d keep) fin rest) (common private' : Bytes) (n : ℕ) (h : Host) (f : Feed)
    (a : Option (Option Bytes)) :
    Cases X s (joined (wireAt k X ch (.reply c common private') s.1.1 (s.1.2.2, s.2) f).2.1) c p
      (next X (p.prog (some (common, private', n))) ⟨[], some h, [], none, a, false⟩) := by
  obtain ⟨l, e, ar, kf, lock, hl, hS, hSec, hat, ha, hLI, hwait, hLate, -, hOk, hopen, hn2, hn23, hbare, htaken, -⟩ := hM
  rw [wire_reply k X ch c common private' s.1.1 _ f l hl, paused_reply k p lock keep (serve d keep) kf rest hLate common private' n,
    reply_pre_post, replyPre_eq, take_eq, LawfulMonad.bind_assoc, lTests_bind]
  rcases tests_join l p.H c common private' _ _ s.1.1 (s.1.2.2, s.2) f ⟨[], some h, [], none, a, false⟩ rfl hopen hS hbare
      (entries_alike hS hSec) (fun x hx => cut_keys l p.H s.2.1 hSec (ok_disjoint l.task hOk) (by omega) common private' x hx) with
    ⟨hw, hloc⟩ | ⟨x, hx, hw, hloc⟩
  · rw [hw, hloc]; exact .inl ⟨rfl, fun _ _ u => by cases u⟩
  have hn0 : l.n ≠ 0 := by omega
  have hnH : p.H.l.n ≠ 0 := hS.n ▸ hn0
  obtain ⟨hw2, -⟩ := (rest_join k X ch l p.H common x _ (replyPost c) takeRest s.1.1 _ (s.1.2.2, s.2) f h
    ⟨[], some h, [], none, a, false⟩ ⟨rfl, rfl, rfl⟩ hS hbare).2 fun h0 => hn0 h0.1
  rw [hw, hw2, hloc, rest_late X k.K common p.H x _ h _ _ (hS.n ▸ hn2) (fun u => by
    have := hn23 (hS.t ▸ u.2); have := hS.n; have := u.1; omega) hLI.k0, commonW_eq X hS x common s.1.1 s.2.1 hn0]
  have hSx := same_after X hS (Or.inr htaken) x common s.1.1 s.2.1 h
  have hl1 : (linkW X l x common s.1.1 s.2.1).runBelow = .inr e := by rw [← hat]; unfold linkW keyedW; split <;> rfl
  have hH : let H := hereL X p.H x common h
      H.l.party = p.H.l.party ∧ H.keys = p.H.keys ∧ H.l.digest = List.ofFn (X.hashOf "view" [p.H.l.digest, common]) ∧ H.l.task = p.H.l.task ∧
      H.lists = p.H.lists ∧ H.spread = p.H.spread ∧ H.echo = p.H.echo ∧ H.l.last = p.H.l.last := by
    rw [hereL_of_ne X p.H x common h hnH]
    exact ⟨rfl, rfl, by simp only [dgOf]; rw [if_neg hnH]; rfl, rfl, rfl, rfl, rfl, rfl⟩
  generalize hereL X p.H x common h = H at hSx hH ⊢
  generalize linkW X l x common s.1.1 s.2.1 = l1 at hSx hl1 ⊢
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
    exact .inl ⟨rfl, fun _ _ u => by cases u⟩
  rw [if_neg t2, if_neg t2]
  replace hheard := hheard.trans (congrArg some (if_neg t2))
  rcases hm : (((lateMid r H).echo.erase (lateMid r H).l.party).filter (· ∈ bad)).min with _ | j <;>
    rw [show ((H.echo.erase H.l.party).filter (· ∈ bad)).min = _ from hm] at hheard
  swap
  · rw [other (.complaint j) nofun hheard]
    refine .inl ⟨rfl, fun _ _ u => ?_⟩
    dsimp only at u
    by_cases z : (lateMid r H).l.task.attempts = 0 <;> simp only [z, if_true, if_false] at u <;> cases u
  have hel : e < s.1.2.2.2.runs.length := (List.getElem?_eq_some_iff.1 ha).1
  rw [post_gen k X ch c l.task l1 x r bad _ (s.1.2.2, _) f e hl1 _ _ (coreAt_next X ch e r _ s.1.2.2 f ar _ ha hheard)
    (by rw [settle_runs_length]; simp)]
  have lt : c < s.1.1.links.length := (List.getElem?_eq_some_iff.1 hl).1
  have fin' (l₂ : Link G) (said) (w₂ : Wires G) (z b₂ y lst) (e₂ : l₂.runBelow = .inr e) (len : w₂.links.length = s.1.1.links.length)
      (hz : z.2 = (Tables.ev X.ora (State.settle realHooks e (kf r lst >>= fin) { s.1.2.2.2 with
        runs := s.1.2.2.2.runs.set e { ar with wait := none, transcript := ⟨ar.transcript.task, r :: ar.transcript.past⟩ } })).2) :
      Cases X s (joined ((runW k X ch (l₂.put c said) w₂ (z, b₂) f).1.2, (runW k X ch (l₂.put c said) w₂ (z, b₂) f).2.1)) c p y := by
    obtain ⟨l', u, v, o⟩ := put_link (k := k) (X := X) (ch := ch) l₂ c said w₂ (z, b₂) f
    exact .inr ⟨l, e, ar, _, r, lst, l', hl, hat, ha, hwait, hLI.party, hLI.task, (congrArg (·[c]?) u).trans
      (List.getElem?_set_self (len ▸ lt)), v.trans e₂, (congrArg Prod.snd o).trans hz⟩
  dsimp only
  refine fin' _ _ _ _ _ _ _ hl1 ?_ rfl
  exact (congrArg List.length (apply_ite Wires.links ..)).trans (by rw [ite_self]; exact List.length_set)
end Refine.MoulinMajorityFull.Reporting
