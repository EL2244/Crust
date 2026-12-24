import Refine.MoulinHelped.Join.BriefMild
import Refine.MoulinHelped.Join.Helper
import Refine.MoulinHelped.Join.LinkedSeam
import Refine.MoulinHelped.Join.LinkedTidy
import Refine.MoulinHelped.Join.SettleEarly
import Refine.MoulinHelped.Join.StartHelper
import Refine.MoulinHelped.Join.StopLate
open Refine.Helped.Seamed MoulinMajority MoulinHelped
/-! # Joined holds at the first message of a session, and each reply carries it on -/
noncomputable section
namespace Refine.Helped
open Classical Finset Shared.Games Moulin.Proof Common Refine.Helped.Msg Refine.Helped.Wired
variable {G : Setup} {β δ : Type} (k : Kit G) (X : Tables) (ch : Pick)

omit X ch in
theorem Agree.lift {k : Kit G} {out out' : β → Option Bytes} {c M M' D D' g e} (a : Agree k out c M D g e)
    (ho : ∀ v, (out' v).getD [] = (out v).getD []) (hM : ∀ p, M (joined g.2.1) p → M' (joined g.2.1) p)
    (hD : ∀ v H, D (joined g.2.1) v H → D' (joined g.2.1) v H) : Agree k out' c M' D' g e := by
  rcases e with ⟨_ | ⟨v, H⟩, l⟩ | ⟨m, k', l⟩
  · exact a
  · exact ⟨ho v ▸ a.1, hD _ _ a.2.1, a.2.2⟩
  · exact ⟨a.1, let ⟨p, u, v, w⟩ := a.2; ⟨p, u, hM p v, w⟩⟩

theorem coreBare_init {s : OnState G} (h : s.1.2.2 = GameState.init) : CoreBare s := by
  unfold CoreBare; rw [h]; exact ⟨⟨rfl, nofun⟩, nofun, nofun⟩
theorem coreBare_wire {s : OnState G} (h : CoreBare s) (x : ByteMove G) (f : Feed) :
    CoreBare (joined (wireAt k X ch x s.1.1 (s.1.2.2, s.2) f).2.1) := ⟨Cored.wire_bare x _ _ f h.1, Cored.wire_tidy x _ _ f h.2.1, Cored.wire_waited x _ _ f h.2.2⟩
theorem wire_recs (s : OnState G) (x : ByteMove G) (f : Feed) : ∃ new,
    (wireAt k X ch x s.1.1 (s.1.2.2, s.2) f).2.1.2.1.2.stored = new ++ s.1.2.2.2.stored ∧ (¬ LateReply s x → new = []) := by
  obtain ⟨new, e, -⟩ := Cored.wire_more (k := k) (X := X) (ch := ch) x s.1.1 (s.1.2.2, s.2) f
  exact ⟨new, e, fun h => List.append_left_eq_self.1 (e.symm.trans (Cored.wire_same s x f h))⟩
theorem share_grows {z z' : State G} {new} (e : z'.stored = new ++ z.stored) {t j v} (h : z.share t j = some v)
    (fresh : ∀ y ∈ new, ∀ y' ∈ z.stored, y.1 = j → y'.1 = j → y.2.1 ≠ y'.2.1) : z'.share t j = some v := by
  have key (key : KeyInfo) (h : (z.stored.find? fun y => y.1 = j ∧ y.2.1 = key).map (·.2.2) = some v) :
      (z'.stored.find? fun y => y.1 = j ∧ y.2.1 = key).map (·.2.2) = some v := by
    obtain ⟨y', hy, -⟩ := Option.map_eq_some_iff.1 h
    have m := List.find?_some hy
    simp only [decide_eq_true_eq] at m
    rw [e, List.find?_append, List.find?_eq_none.2 fun y hy' u => ?_, Option.none_or, h]
    simp only [decide_eq_true_eq] at u
    exact fresh y hy' y' (List.mem_of_find?_eq_some hy) u.1 m.1 (u.2.trans m.2.symm)
  cases t <;> simp only [State.share] at h ⊢
  · exact h
  all_goals split at h <;> rename_i c <;> simp only [c, if_true, if_false] <;> first | exact key _ h | exact h

theorem Wired.still_openRest (s : Wires G) (j parts t keys) : Wired.Still k X ch
    (LinkAt s.links.length fun l => l.task = t ∧ l.party = j ∧ l.attempts = 0 ∧ l.n = 0) (openRest k s j parts t keys) := by
  unfold openRest
  refine still_bind (still_down _) fun c => still_bind (still_down _) fun said => ?_
  split
  swap
  · exact hold_fail
  refine still_bind (still_down _) fun _ => still_bind (still_mapM fun i => still_bind (still_need _) fun _ =>
    still_bind (still_down _) fun y => by split; exacts [hold_pure trivial, hold_fail]) fun sent => ?_
  dsimp only
  split
  on_goal 1 => refine still_bind (still_down _) fun _ => ?_
  all_goals
    refine still_bind (still_down _) fun _ => still_bind (still_mapM fun _ => still_down _) fun _ => ?_
    refine still_bind (still_modify fun _ h => ?_) fun _ => ?_
    · exact linkAt_add h ⟨rfl, rfl, rfl, rfl⟩
    · refine still_put _ _ fun _ _ => ?_
      exact ⟨rfl, rfl, rfl, rfl⟩
theorem start_link {s : OnState G} {j data parts t keys} (hT : testsOf X s.1.1 j data = some (parts, t, keys)) (f : Feed) {l}
    (e : (wireAt k X ch (.start j data) s.1.1 (s.1.2.2, s.2) f).2.1.1.links[s.1.1.links.length]? = some l) :
    l.task = t ∧ l.party = j ∧ l.attempts = 0 ∧ l.n = 0 := by
  have e0 : wireAt k X ch (.start j data) s.1.1 (s.1.2.2, s.2) f =
      (let y := runW k X ch (act k (.start j data)) s.1.1 (s.1.2.2, s.2) f; (y.1.1, (y.1.2, y.2.1), y.2.2)) := rfl
  have e1 : act k (.start j data) = MoulinHelped.startRun k j data := rfl
  have e2 : runW k X ch (MoulinHelped.startRun k j data) s.1.1 (s.1.2.2, s.2) f =
      runW k X ch (openWith s.1.1 j data (openRest k s.1.1 j)) s.1.1 (s.1.2.2, s.2) f := by
    rw [opening_eq, runW_bind]
    rfl
  rw [e0, e1, e2, open_tests, hT] at e
  exact (still_openRest k X ch s.1.1 j parts t keys s.1.1 (s.1.2.2, s.2) f fun _ e => by simp at e).1 l e

theorem key_seam (K : Kem) (ρ : ℕ) : Seam K (fun _ => none) (.keygen ρ : MoulinHelped.Task G) 0 (keyRest K) := Seamed.key_seam K ρ
theorem batch_seam (K : Kem) (d : Duty G) (S key z) : Seam K some (.batch S key z) d.share (batchRest K d key) :=
  Seamed.batch_seam K d S key z
theorem reshare_seam (K : Kem) (d : Duty G) (S key ρ) : Seam K (fun _ => none) (.reshare S key ρ) d.share (reshareRest K d key ρ) :=
  Seamed.reshare_seam K d S key ρ
theorem RestQuiet.last {ready : δ → Option (OutputShares × ReadyBatch × Bytes)} {rest : Last (PrepResult G) → Run G (Last δ)} (q : RestQuiet rest) (m) (H : Here G) :
    ∃ v H', ((rest (.last m)).run H).run = pure (.ok (v, H')) ∧ (shown ready v).getD [] = m := ⟨.last m, H, by rw [q.2]; rfl, rfl⟩

variable {ready : δ → Option (OutputShares × ReadyBatch × Bytes)}
/-- A start that passes the game's tests shows the session's first message, and the new link is joined to the session. -/
theorem start_joined {s : OnState G} {j : Party G} {data parts t keys} (hT : testsOf X s.1.1 j data = some (parts, t, keys))
    {d : Duty G} (hO : OpensAt k s j t keys d) {share rest} (hS : Seam k.K ready t share rest)
    (hs : s.1.2.2.2.share t j = some share) (h : Host) (f : Feed) (hH : HostIs k h j (s.1.2.2, s.2) f) (hG : G.Ok)
    (hf : 2 ≤ f.u.length) :
    Agree k (shown ready) s.1.1.links.length (fun s' p' => Joined k.K ready s' s.1.1.links.length p') (fun _ _ _ => True)
      (wireAt k X ch (.start j data) s.1.1 (s.1.2.2, s.2) f)
      (next X (((startRun k.K d rest).run (Here.begin j t parts)).run) ⟨h, none, none⟩) := by
  by_cases hh : Linking.Leaver t j
  · refine (start_join_helper k X ch hT hO rest _ h f hH hG hf hh).lift (fun _ => rfl)
      (fun p' m => .inr (.inr (.inl ⟨rest, share, ?_⟩))) fun _ _ _ => trivial
    obtain ⟨l, _, _, _, _, hl, e, -⟩ := id m
    obtain ⟨e1, e2, -⟩ := start_link k X ch hT f hl
    exact ⟨by rwa [← e.t, ← e.party, e1, e2], m, by rwa [← e.t, e1]⟩
  refine (start_join k X ch hT hO rest _ h f hH hG hf hh).lift (fun _ => rfl) (fun p' m => .inl ⟨rest, share, m, ?_⟩)
    fun _ _ _ => trivial
  obtain ⟨l, _, _, _, _, hl, e, -⟩ := m
  obtain ⟨e1, e2, -⟩ := start_link k X ch hT f hl
  obtain ⟨new, u, v⟩ := wire_recs k X ch s (.start j data) f
  rw [← e.t, ← e.party, e1, e2]
  exact ⟨share_grows u hs (by rw [v id]; nofun), hS⟩
/-- The same for an online phase on a ready batch. -/
theorem online_joined {s : OnState G} {c : ℕ} {H : Here G} {keep : OutputShares} {pool : ReadyBatch}
    (hR : EndedL s c H keep (some pool)) {data : Bytes} {ts : List ℕ} {msg : Bytes} {kind : Fin 256} (hW : OnlineOk s H pool data ts msg kind)
    (hk : kind = 1 ∧ H.l.party ∈ H.l.task.signers ∨ kind = 2)
    (hbatch : ∃ S key K, H.l.task = .batch S key K) (hold : H.l.party ∈ H.l.task.parties) (h3 : 3 ≤ H.l.n)
    (low : ∀ τ, pool.image τ ≠ none → τ < H.l.task.attempts) (h : Host) (f : Feed) (hH : HostIs k h H.l.party (s.1.2.2, s.2) f) :
    Agree k (shown fun _ => none) s.1.1.links.length (fun s' p' => Joined k.K (fun _ => none) s' s.1.1.links.length p') (fun _ _ _ => True)
      (wireAt k X ch (.sign c data) s.1.1 (s.1.2.2, s.2) f)
      (next X (((onlineRun k.K keep pool data).run H).run) ⟨h, none, none⟩) := by
  obtain ⟨rfl, hj⟩ | rfl := hk
  swap
  · exact (online_join k X ch hR hW hbatch hold h f hH).lift (fun v => by cases v <;> rfl)
      (fun _ ⟨o, m⟩ => .inr (.inl ⟨_, o, _, _, m, online_ends _ _⟩)) fun _ _ _ => trivial
  · exact (brief_join k X ch hR hW hbatch hj h3 low h f hH).lift (fun v => by cases v <;> rfl)
      (fun _ m => .inr (.inr (.inr ⟨rfl, keep, rfl, m⟩))) fun _ _ _ => trivial

variable {s : OnState G} {c : ℕ} {p : Paused G (Last δ)}
theorem Joined.link {K : Kem} (h : Joined K ready s c p) :
    ∃ l, s.1.1.links[c]? = some l ∧ Like l p.H.l ∧ l.isOpen = true ∧ l.task.Ok := by
  rcases h with ⟨_, _, ⟨l, _, _, _, _, a, b, m⟩, -⟩ | ⟨_, _, _, _, ⟨l, _, _, _, _, a, b, m⟩, -⟩ | ⟨_, _, -, ⟨l, _, _, _, _, a, b, m⟩, -⟩ |
    ⟨rfl, _, -, l, _, _, _, a, b, -, -, -, -, -, -, m, -⟩
  exacts [⟨l, a, b.like, m.2.2.2.2.2.2.2.2.2.2.1, m.2.2.2.2.2.2.2.2.2.1⟩, ⟨l, a, b.like, m.2.2.2.2.2.2.2.2.1, m.2.2.2.2.2.2.2.1⟩,
    ⟨l, a, b.like, m.2.2.2.2.2.2.2.2.2.2.1, m.2.2.2.2.2.2.2.2.2.1⟩, ⟨l, a, b, m.2.1, m.2.2.1⟩]
/-- A joined link of a short phase. -/
theorem Joined.brief {K : Kem} (h : Joined K ready s c p) {l} (hl : s.1.1.links[c]? = some l) (hs : l.fast = true) :
    ∃ (e : δ = Bool) (keep : OutputShares), MirrorS K s c (e ▸ p) keep := by
  rcases h with ⟨_, _, ⟨_, _, _, _, _, a, b, -, -, -, m, -⟩, -⟩ | ⟨_, _, _, _, ⟨_, _, _, _, _, a, b, -, -, -, m, -⟩, -⟩ |
    ⟨_, _, -, ⟨_, _, _, _, _, a, b, -, -, -, m, -⟩, -⟩ | h
  iterate 3 cases hl.symm.trans a; cases hs.symm.trans (b.short.trans m.long)
  exact let ⟨e, keep, _, m⟩ := h; ⟨e, keep, m⟩
theorem Joined.frame {K : Kem} (h : Joined K ready s c p) {s' : OnState G}
    (hE : ∀ rest, MirrorE K s c p rest → MirrorE K s' c p rest) (hH : ∀ rest, MirrorEH K s c p rest → MirrorEH K s' c p rest)
    (hL : ∀ (γ : Type) keep serve (fin : γ → PostCommit G (Option ReadyBatch)) rest, MirrorL K s c p keep serve fin rest →
      MirrorL K s' c p keep serve fin rest)
    (hB : ∀ (p : Paused G (Last Bool)) keep, MirrorS K s c p keep → MirrorS K s' c p keep)
    (hs : ∀ v, s.1.2.2.2.share p.H.l.task p.H.l.party = some v → s'.1.2.2.2.share p.H.l.task p.H.l.party = some v) :
    Joined K ready s' c p :=
  h.imp (fun ⟨r, v, m, e, x⟩ => ⟨r, v, hE r m, hs v e, x⟩) fun h => h.imp
    (fun ⟨γ, keep, fin, r, m, x⟩ => ⟨γ, keep, fin, r, hL _ _ _ _ _ m, x⟩) fun h => h.imp (fun ⟨r, v, a, m, q⟩ => ⟨r, v, a, hH r m, q⟩)
      fun ⟨e, keep, a, m⟩ => ⟨e, keep, a, hB _ _ m⟩
theorem EndsBy.task {γ : Type} {t t' : MoulinHelped.Task G} {keep} {fin : γ → PostCommit G (Option ReadyBatch)} {rest : Last γ → Run G (Last δ)}
    (h : EndsBy ready t keep fin rest) (e : newHome t' = none → newHome t = none) : EndsBy ready t' keep fin rest :=
  ⟨h.1, h.2.1, fun X b y H u => h.2.2 X b y H (e u)⟩
theorem newHome_after {t : MoulinHelped.Task G} (h : newHome t.afterCommit = none) : newHome t = none := by
  rcases t with _ | ⟨_, _, _, _ | _, _, _⟩ | _ <;> first | rfl | exact h
/-- How a link that stays open moves on a reply. -/
theorem Joined.moves {K : Kem} (hL : Joined K ready s c p) (common private' : Bytes) (f : Feed) {l : Link G}
    (hl : (wireAt k X ch (.reply c common private') s.1.1 (s.1.2.2, s.2) f).2.1.1.links[c]? = some l) (ho : l.isOpen = true) :
    l.party = p.H.l.party ∧ l.attempts = p.H.l.attempts ∧ (l.task = p.H.l.task ∧ l.n = p.H.l.n + 1 ∨
      p.H.l.task.slots ≠ 0 ∧ l.task = p.H.l.task.afterCommit ∧ l.n = 17 ∧ l.runBelow.isRight = true) := by
  obtain ⟨l₀, h₀, hS, -⟩ := hL.link
  rw [wire_reply k X ch c common private' _ _ f l₀ h₀] at hl
  rw [← hS.t, ← hS.party, ← hS.attempts, ← hS.n]
  exact reply_moves_all l₀ c common private' _ _ f h₀ l hl ho
/-- The request to end a session. -/
theorem Joined.stop (hX : Fits k X) (hL : Joined k.K ready s c p) (h : Host) (a : Option (Option Bytes)) (f : Feed) :
    ∃ e L, next X (p.prog none) ⟨h, a, none⟩ = .done (.error e) L ∧ (e = .shown ∨ e = .over) ∧
      Shows (wireAt k X ch (.abort c) s.1.1 (s.1.2.2, s.2) f).1 L e := by
  rcases hL with ⟨_, _, m, -⟩ | ⟨_, _, _, _, m, -⟩ | ⟨_, _, -, m, -⟩ | ⟨rfl, _, -, m⟩
  rotate_right
  · exact ⟨_, _, brief_over m _ rfl, .inr rfl, brief_stop k X ch m f⟩
  · have := stop_early' k X ch hX m h a f
    revert this
    rcases next X (p.prog none) ⟨h, a, none⟩ with ⟨e | _, L⟩ | _ <;> try exact False.elim
    cases e <;> first | exact False.elim | exact fun u => ⟨_, L, rfl, by simp, u⟩
  · obtain ⟨u, v⟩ := stop_late' k X ch m h a f
    exact ⟨_, _, u, .inr rfl, v⟩
  · have := stop_early_helper k X ch hX m h a f
    revert this
    rcases next X (p.prog none) ⟨h, a, none⟩ with ⟨e | _, L⟩ | _ <;> try exact False.elim
    cases e <;> first | exact False.elim | exact fun u => ⟨_, L, rfl, by simp, u⟩

variable (hX : Fits k X) (hL : Joined k.K ready s c p) (h0 : CoreBare s) (common private' : Bytes) (h : Host) (f : Feed)
  (a : Option (Option Bytes))
include hL h0 in
/-- What a reply does to the game's records, batches and reports. -/
theorem Joined.booked : Booked ready s (joined (wireAt k X ch (.reply c common private') s.1.1 (s.1.2.2, s.2) f).2.1) c p
    (next X (p.prog (some (common, private'))) ⟨h, a, none⟩) := by
  have early {rest : Last (PrepResult G) → Run G (Last δ)} {l n kf lock} (hl : s.1.1.links[c]? = some l) (hat : l.runBelow = .inl n)
      (hp : p.Early k.K kf lock rest) (q : RestQuiet rest) : Booked ready s
        (joined (wireAt k X ch (.reply c common private') s.1.1 (s.1.2.2, s.2) f).2.1) c p
        (next X (p.prog (some (common, private'))) ⟨h, a, none⟩) := by
    refine Filing.early_booked common private' h f a hl hat q kf ?_
    rw [paused_reply_early k p kf lock rest hp]
    exact (take_spent_where X k.K common private' _ p.H _).imp_left fun u => ⟨_, u.1, rfl⟩
  rcases hL with ⟨_, _, ⟨_, _, _, _, _, hl, -, -, hat, -, -, -, hp, -⟩, -, q, -⟩ | ⟨_, _, _, _, m, y⟩ |
    ⟨_, _, -, ⟨_, _, _, _, _, hl, -, -, hat, -, -, -, hp, -⟩, q, -⟩ | ⟨rfl, _, rfl, m⟩
  exacts [early hl hat hp q, Filing.late_booked common private' h f a m y h0.2.1, early hl hat hp q, brief_booked m common private' h a f]

variable (hH : HostIs k h p.H.l.party (s.1.2.2, s.2) f) (hfeed : 1 ≤ f.u.length)
/-- The steps g after the take of a reply show no message of one byte where the next link is long, and halt only on a failed
step. -/
def Mild (ready : δ → Option (OutputShares × ReadyBatch × Bytes)) (K : Kem) (X : Tables) (p : Paused G (Last δ)) (g : Broadcast G × (Party G → Vals) → Run G (Last δ)) : Prop :=
  (∀ c q, p.prog (some (c, q)) = Run.prog (Here.take K c q >>= g) p.H) ∧ ∀ y (H : Here G) L, H.l.task = p.H.l.task →
    (H.l.attempts = 0 → Long H.l → Long H.crossed.l → Plainly (shown ready) (next X (Run.prog (g y) H) L)) ∧
      ∀ e L', next X (Run.prog (g y) H) L = .done (.error e) L' → ∃ w, e = .failed w
include hX hL h0 hH hfeed in
/-- A reply on the take without the audit's test carries Joined to the next message, or ends both sides alike. -/
theorem Joined.reply0 : ∃ g, Mild ready k.K X p g ∧ Agree k (shown ready) c (fun s' p' => Joined k.K ready s' c p') (ReadyAt ready c)
    (wireAt k X ch (.reply c common private') s.1.1 (s.1.2.2, s.2) f)
    (next X (Run.prog (Here.take0 k.K common private' >>= g) p.H) ⟨h, a, none⟩) := by
  have isReady {γ : Type} {t} {fin : γ → PostCommit G (Option ReadyBatch)} {rest keep s' v H'} (y : EndsBy ready t keep fin rest)
      (e : EndsAt fin rest c keep s' v H') : ReadyAt ready c s' v H' := fun u kp z m hv hz => by
    subst hv
    obtain ⟨X', e0, Hb, a, b⟩ := e
    obtain ⟨rfl, w, i, j⟩ := y.2.1 _ _ _ _ _ a
    obtain ⟨rfl, t⟩ := j kp z m hz
    exact b w _ i t
  have hF := @Joined.moves _ _ k X ch _ _ _ _ _ hL common private' f
  rcases hL with ⟨rest, share, m, e, q, tail, x, y⟩ | ⟨_, keep, fin, rest, m, y⟩ | ⟨rest, share, hh, m, q, tail, x, y⟩ | ⟨rfl, keep, rfl, m⟩
  rotate_right
  · have A := brief_reply k X ch hX m common private' h a f hH
    obtain ⟨l, _, _, kf, -, hS, -, -, -, -, -, hp, r, -⟩ := m
    refine ⟨_, ⟨paused_brief hp, fun z H L _ => hX.K ▸ ⟨fun u v _ => (brief_mild _ H L).1 u v, fun e L' u => absurd u ((brief_mild _ H L).2 e L')⟩⟩, ?_⟩
    rw [paused_brief hp, (take_spent_where X k.K common private' _ p.H _).resolve_left fun u => by
      have : l.n = p.H.l.n := hS.n
      have := u.2.1; omega] at A
    exact A.lift (fun v => by cases v <;> rfl) (fun _ m => .inr (.inr (.inr ⟨rfl, keep, rfl, m⟩))) fun _ _ _ _ _ _ _ _ u => nomatch u
  · obtain ⟨kf, lock, hp, A⟩ := reply_early0 k X ch hX m x (by rw [e]; rfl) _ (fun u => (y u).1.1) common private' h a f hH hfeed h0.1
    refine ⟨_, ⟨paused_reply_early k p kf lock rest hp, fun z H L ht => seam_mild q x (fun u => (y u).1) _ ht L⟩, A.lift (fun _ => rfl)
      (fun p' m' => m'.imp (fun m' => ⟨rest, share, m', ?_⟩) fun ⟨keep, m'⟩ => .inl ⟨_, keep, _, _, m', (y keep).task ?_⟩)
      fun _ _ ⟨_, u⟩ => isReady (y _) u⟩
    · obtain ⟨l, _, _, _, _, hl, hS, r⟩ := m'
      obtain ⟨e2, -, ⟨e1, -⟩ | ⟨-, -, -, hright⟩⟩ := hF hl r.2.2.2.2.2.2.2.2.2.2.1
      · obtain ⟨new, u, v⟩ := wire_recs k X ch s (.reply c common private') f
        obtain ⟨l₀, _, _, _, _, hl₀, -, -, at', -⟩ := m
        rw [← hS.t, ← hS.party, e1, e2]
        exact ⟨share_grows u e (by rw [v fun ⟨_, _, a, b⟩ => by rw [hl₀] at a; cases a; rw [at'] at b; cases b]; nofun), q, tail, x, y⟩
      · simp [r.2.1] at hright
    · obtain ⟨l, _, _, _, _, hl, hS, r⟩ := m'
      obtain ⟨-, -, ⟨e1, -⟩ | ⟨-, e1, -⟩⟩ := hF hl r.2.2.2.2.2.2.2.2.1 <;> rw [← hS.t, e1]
      exacts [id, newHome_after]
  · obtain ⟨kf, lock, hp, A⟩ := reply_late0 k X ch hX m _ y.1.1 common private' h a f hH
    refine ⟨_, ⟨paused_reply k p lock keep _ kf rest hp, fun z H L _ => ⟨fun u v _ => late_plainly (y.1.2 X) _ u v L, late_mild y.1.1.yields _ H L⟩⟩,
      A.lift (fun _ => rfl) (fun p' m' => .inr (.inl ⟨_, keep, _, _, m', y.task ?_⟩)) fun _ _ u => isReady y u⟩
    obtain ⟨l, _, _, _, _, hl, hS, r⟩ := m'
    obtain ⟨-, -, ⟨e1, -⟩ | ⟨-, e1, -⟩⟩ := hF hl r.2.2.2.2.2.2.2.2.1 <;> rw [← hS.t, e1]
    exacts [id, newHome_after]
  · obtain ⟨kf, lock, hp, A⟩ := reply_early_helper0 k X ch hX m hh _ q.last common private' h a f hH hfeed h0.1
    refine ⟨_, ⟨paused_reply_early k p kf lock rest hp, fun z H L ht => seam_mild q x (fun u => (y u).1) _ ht L⟩, ?_⟩
    have none : ∀ u H L, next X (Run.prog (Here.take0 k.K common private' >>= fun y => early k.K (kf y.1 y.2) >>= rest) p.H)
        ⟨h, a, none⟩ ≠ .done (.ok (.done u, H)) L := fun u H L => by
      rcases (Filing.take0_leads (X := X) k.K (H := p.H) common private').then _ ⟨h, a, none⟩ with ⟨_, _, v, -⟩ | ⟨_, _, _, w, -, v⟩ <;> rw [v]
      exacts [nofun, seam_last q x y _ w.t _ _ _ _]
    revert A none
    generalize next X _ _ = e
    intro A none
    rcases e with ⟨_ | ⟨v, H⟩, L⟩ | ⟨m₁, k', L⟩
    · exact A
    · exact ⟨A.1, fun u _ _ _ hv _ => absurd (hv ▸ rfl) (none u H L), A.2.2⟩
    · obtain ⟨a₁, p', a₂, m', a₃⟩ := A
      refine ⟨a₁, p', a₂, .inr (.inr (.inl ⟨rest, share, ?_⟩)), a₃⟩
      obtain ⟨l, _, _, _, _, hl, hS, r⟩ := id m'
      obtain ⟨e2, -, ⟨e1, -⟩ | ⟨-, -, -, hright⟩⟩ := hF hl r.2.2.2.2.2.2.2.2.2.2.1
      · rw [← hS.t, ← hS.party, e1, e2]; exact ⟨hh, m', q, tail, x, y⟩
      · simp [r.2.1] at hright
include hX hL h0 hH hfeed in
/-- A reply carries Joined to the next message, or ends both sides alike. -/
theorem Joined.reply : Agree k (shown ready) c (fun s' p' => Joined k.K ready s' c p') (ReadyAt ready c)
    (wireAt k X ch (.reply c common private') s.1.1 (s.1.2.2, s.2) f) (next X (p.prog (some (common, private'))) ⟨h, a, none⟩) := by
  obtain ⟨g, m, A⟩ := Joined.reply0 k X ch hX hL h0 common private' h f a hH hfeed
  rw [m.1]
  rcases take_spent X k.K common private' g p.H ⟨h, a, none⟩ with ⟨L, u⟩ | u <;> rw [u]
  exacts [agree_spent _ _, A]
include hX hL h0 hH hfeed in
/-- Where the audit's draw is spent, the game shows a message, and no complaint. -/
theorem Joined.spent (hS : SpentAt X p.H common private') (htr : p.H.l.attempts = 0) (hold : p.H.l.party ∈ p.H.l.task.partyList) :
    ∃ m, (wireAt k X ch (.reply c common private') s.1.1 (s.1.2.2, s.2) f).1 = some m ∧ m.length ≠ 1 := by
  obtain ⟨g, m, A⟩ := Joined.reply0 k X ch hX hL h0 common private' h f none hH hfeed
  obtain ⟨l, -, same, -, ok⟩ := hL.link
  obtain ⟨hn, ht, -, y, H₁, head⟩ := hS
  have took : Filing.Took p.H H₁ := by
    obtain ⟨_, _, u, -, v⟩ := Filing.head0_leads (X := X) (H := p.H) common private' ⟨h, none, none⟩
    rw [head] at u; cases u; exact v _ _ rfl
  have land : y.n = 2 := by
    obtain ⟨_, _, u, -, v⟩ := Filing.head0_count (X := X) (H := p.H) common private' ⟨h, none, none⟩
    rw [head] at u; cases u; exact (v _ _ rfl).trans hn
  obtain ⟨z, H₂, tail, tk, e₂⟩ := Filing.tail_third (X := X) k.K y H₁ land ⟨h, none, none⟩
  unfold Here.take0 at A
  rw [LawfulMonad.bind_assoc, next_run_bind, head] at A
  dsimp only at A
  rw [next_run_bind, tail] at A
  dsimp only at A
  have t₂ : H₂.l.task = p.H.l.task := by rw [e₂]; exact took.t
  have r₂ : H₂.l.attempts = 0 := by rw [e₂]; exact took.attempts.trans htr
  have long : Long H₂.l := long_fourth (t₂ ▸ ht) (t₂ ▸ same.t ▸ ok) r₂ (by rw [e₂]; exact took.n.trans (by rw [hn]))
    (by rw [t₂, e₂]; exact took.party ▸ hold)
  obtain ⟨u, v⟩ := m.2 z H₂ ⟨h, none, none⟩ t₂
  replace u := u r₂ long (long_passed r₂ long)
  generalize next X _ _ = e at A u v
  rcases e with ⟨e | ⟨b, H⟩, L⟩ | ⟨m₁, k', L⟩
  · obtain ⟨w, rfl⟩ := v e L rfl
    exact ⟨[], A.1, by simp⟩
  · exact ⟨_, A.1, u⟩
  · exact ⟨_, A.1, u⟩
/-- Where the audit's draw finds no byte and yet is not the cause of the halt, a test of the reply has failed before it. -/
theorem unserved_halts {K : Kem} (hn : p.H.l.n = 2) (ht : p.H.l.task.attempts ≠ 0)
    (hu : ¬ Served (X.gOf "audit" [p.H.l.sid, common.drop (common.length - 64)]) p.H.l.task.audits p.H.l.task.candidates 0)
    (hS : ¬ SpentAt X p.H common private') (g : Broadcast G × (Party G → Vals) → Run G (Last δ)) (L : Line) :
    ∃ e L', next X (Run.prog (Here.take0 K common private' >>= g) p.H) L = .done (.error e) L' ∧
      (Mute e ∨ e = .failed .inconsistent ∨ e = .blame ∧ ∃ b, L'.left = some (some [b])) := head_halts X K p.H common private' ht
        (fun u => hS ⟨hn, ht, hu, u⟩) g L
include ch hX hL h0 hH hfeed in
/-- In key generation and resharing no message has the length of a complaint. -/
theorem Joined.keying (ht : p.H.l.task.attempts = 0) (htr : p.H.l.attempts = 0) :
    Plainly (shown ready) (next X (p.prog (some (common, private'))) ⟨h, a, none⟩) := by
  obtain ⟨g, m, -⟩ := Joined.reply0 k X ch hX hL h0 common private' h f a hH hfeed
  obtain ⟨l, -, same, -, ok⟩ := hL.link
  rw [m.1]
  refine take_plainly _ _ _ (fun y H took L => ?_) _
  have long : Long H.l := long_keying (took.t ▸ ht) (took.t ▸ same.t ▸ ok) (took.attempts.trans htr) (by rw [took.n]; omega)
  exact (m.2 y H L took.t).1 (took.attempts.trans htr) long (long_passed (took.attempts.trans htr) long)
end Refine.Helped
