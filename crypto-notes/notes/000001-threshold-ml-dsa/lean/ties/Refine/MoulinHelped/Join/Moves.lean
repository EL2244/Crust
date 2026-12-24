import Refine.MoulinHelped.Join.LinkedUnkept
import Refine.MoulinHelped.Join.OnlineWire
import Refine.MoulinHelped.Join.Shape
import Refine.MoulinHelped.Join.SoundWire
import Refine.MoulinHelped.Join.StartOpenTests
open Moulin.Proof.Box MoulinHelped
/-! # The state of the game on bytes after each kind of move -/
noncomputable section
namespace Refine.Helped
open Classical Finset Shared.Games Moulin.Proof Common Refine.Helped.Msg
variable {G : Setup} {α β : Type} (k : Kit G) (X : Tables) (ch : Pick) (w : Wires G) (b : Cored.Under G) (f : Feed)

theorem wire_act (x : ByteMove G) (hx : ¬ x.isOra) : ∃ h : x.Reply = Option Bytes, h ▸ (wireAt k X ch x w b f).1 = (runW k X ch (act k x) w b f).1.1 ∧
    (wireAt k X ch x w b f).2 = (((runW k X ch (act k x) w b f).1.2, (runW k X ch (act k x) w b f).2.1), (runW k X ch (act k x) w b f).2.2) := by
  cases x <;> first | exact absurd rfl hx | exact ⟨rfl, rfl, rfl⟩
theorem wire_ora (z) : wireAt k X ch (.ora z) w b f = (X.ora z, (w, b), f) := rfl
theorem wire_fn (g : Fun) : wireAt k X ch (.fn g) w b f = (X.call g, (w, b), f) := by
  cases g
  case g s y =>
    show (let y := runC ch (vaultAt k X ch) ((·, w) <$> callFun (.g s y)) b f; (y.1.1, (y.1.2, y.2.1), y.2.2)) = _
    simp only [callFun, Tables.call]
    split <;> rfl
  all_goals rfl
theorem wire_hedge (y n) : wireAt k X ch (.hedge y n) w b f = (some [], (w, b.1, { b.2.1 with hedge := (y, n) }, b.2.2), f) := rfl
theorem wire_committee (ρ data) : wireAt k X ch (.committee ρ data) w b f = let y := List.ofFn (X.hashOf "cohort" [data])
    let n := #(G.members ρ); let key (p : ℕ) := (data.drop (4 + 1568 * p)).take 1568
    if data.take 4 = [G.threshold ρ, n, Up.most (G.params ρ) + 40, G.f ρ].map (.ofNat 256) ∧ data.length = 4 + 1568 * n + 96 ∧
      ((List.range n).map key).Nodup ∧ y ∉ w.barred ∧ (∀ x ∈ w.committees, x.1 ≠ ρ ∧ x.2.1 ≠ data) ∧ ∀ j ∈ G.members ρ,
        if j ∈ G.corrupt then ∀ i, key (G.point j - 1) ≠ w.pk (k.host i) else key (G.point j - 1) = w.pk (k.host j) then
      (some [], ({ w with committees := (ρ, data, y) :: w.committees }, b), f) else (none, (w, b), f) := by
  show (let y := runW k X ch (act k (.committee ρ data)) w b f; (y.1.1, (y.1.2, y.2.1), y.2.2)) = _
  simp only [act]
  rw [runW_bind, runW_get]; dsimp only
  rw [runW_bind, Start.runW_hash]; dsimp only
  rw [runW_bind, runW_need]
  split_ifs <;> rfl
/-- A closed link takes no reply and no request to end. -/
theorem wire_closed_reply {c} (h : ShutAt c w) (x y) : wireAt k X ch (.reply c x y) w b f = (none, (w, b), f) := by
  show (let y := runW k X ch (act k (.reply c x y)) w b f; (y.1.1, (y.1.2, y.2.1), y.2.2)) = _
  simp only [act]
  rw [runW_bind, runW_get]; dsimp only
  rcases e : w.links[c]? with _ | l
  · rfl
  · dsimp only
    rw [reply_pre_post, replyPre_eq]; unfold wTests
    rw [runW_bind, runW_get]; dsimp only
    rw [runW_bind, runW_need, if_neg (by simp [h l e])]
theorem wire_closed_stop {c} (h : ShutAt c w) : wireAt k X ch (.abort c) w b f = (none, (w, b), f) := by
  show (let y := runW k X ch (act k (.abort c)) w b f; (y.1.1, (y.1.2, y.2.1), y.2.2)) = _
  simp only [act]
  rw [runW_bind, runW_get]; dsimp only
  rcases e : w.links[c]? with _ | l
  · rfl
  · dsimp only
    rw [runW_bind, runW_need, if_neg (by simp [h l e])]
/-- A task that fails a test of the wire or of the steps changes nothing. -/
theorem wire_start_refused {j data} (h : ∀ parts t keys, testsOf X w j data = some (parts, t, keys) → ¬ (t.Ok ∧ j ∈ t.parties ∪ t.receivers)) :
    wireAt k X ch (.start j data) w b f = (none, (w, b), f) := by
  show (let y := runW k X ch (MoulinHelped.startRun k j data) w b f; (y.1.1, (y.1.2, y.2.1), y.2.2)) = _
  rw [opening_eq, runW_bind, runW_get]; dsimp only
  rw [open_tests]
  rcases e : testsOf X w j data with _ | ⟨parts, t, keys⟩
  · rfl
  dsimp only
  unfold openRest
  rw [runW_bind, runW_count]; dsimp only
  have v : vaultAt k X ch (.start j t) b f = (.quiet, b, f) := by
    obtain ⟨⟨z, st⟩, sb⟩ := b
    have e : coreAt X ch (.move (.start j t)) (z, st) f = (.quiet, (z, st), f) := by
      have a : (MoulinHelped.answer Task.plan (mode realHooks fun _ _ _ => pure 0) (.start j t) z).run st = (pure ((.quiet, z), st) : Box.X _) := by
        simp only [MoulinHelped.answer, mode, StateT.run_bind]
        show (pure ((st.share t j).isSome, st) >>= _ : Box.X _) = _
        rw [LawfulMonad.pure_bind]
        simp only
        rw [if_neg fun c => h _ _ _ e ⟨c.1, (Finset.mem_sdiff.1 c.2.1).1⟩]; rfl
      unfold coreAt
      simp only [StepCall.answer, host, a]
      rfl
    unfold vaultAt
    simp only [Vault.answer, bare]
    show (let w := coreAt X ch (.move (.start j t)) (z, st) f; (w.1, (w.2.1, sb), w.2.2)) = _
    rw [e]
  rw [runW_bind, runW_down, v]; rfl
/-- The pad of a short phase changes nothing below the wire. -/
theorem pads_idle (l : Link G) : (runC ch (lowAt k X ch) (l.pads false) b f).2 = (b, f) := by
  let I {γ : Type} (p : Low G γ) : Prop := (runC ch (lowAt k X ch) p b f).2 = (b, f)
  have bind {γ δ : Type} {p : Low G γ} {g : γ → Low G δ} (h : I p) (hg : ∀ a, I (g a)) : I (p >>= g) := by
    show (runC ch _ (p >>= g) b f).2 = _
    rw [runC_bind]; dsimp only
    rw [show (runC ch (lowAt k X ch) p b f).2.1 = b from congrArg (·.1) h, show (runC ch (lowAt k X ch) p b f).2.2 = f from congrArg (·.2) h]
    exact hg _
  have all {γ δ : Type} {g : γ → Low G δ} (h : ∀ a, I (g a)) (u : List γ) : I (u.mapM g) := by
    induction u with
    | nil => rfl
    | cons a u ih => rw [List.mapM_cons]; exact bind (h a) fun _ => bind ih fun _ => rfl
  unfold Link.pads
  rw [map_eq_pure_bind]
  refine bind (all (fun j => ?_) _) fun _ => rfl
  dsimp only
  rw [seq_eq_bind_map, map_eq_pure_bind]
  exact bind (bind rfl fun _ => rfl) fun _ => by rw [map_eq_pure_bind]; exact bind rfl fun _ => rfl
/-- A request that fails a test, or names a link with no ready batch, changes nothing. -/
theorem wire_online_fails {c data} (h : ∀ l e a pool sid ts msg kind, w.links[c]? = some l → l.runBelow = .inr e → b.1.2.runs[e]? = some a →
      a.result = some (some pool) → decodeParts data = some [sid, ts, msg, [kind]] →
      sid = l.sid ∧ ts = counted (ts.tail.map (·.val)) ∧ (kind = 1 ∨ kind = 2) ∧ l.attempts = 0 ∧ ts.tail.length ∈ Icc 1 32 →
      ¬ (ts.tail.map (·.val) ≠ [] ∧ (ts.tail.map (·.val)).Pairwise (· < ·) ∧ (∀ τ ∈ ts.tail.map (·.val), pool.image τ ≠ none) ∧
        (kind = 1 → a.party ∈ a.transcript.task.signers))) : wireAt k X ch (.sign c data) w b f = (none, (w, b), f) := by
  rw [wireAt_online]
  by_cases q : ∃ l e sid ts msg kind, w.links[c]? = some l ∧ l.runBelow = .inr e ∧ decodeParts data = some [sid, ts, msg, [kind]] ∧
      sid = l.sid ∧ ts = counted (ts.tail.map (·.val)) ∧ (kind = 1 ∨ kind = 2) ∧ l.attempts = 0 ∧ ts.tail.length ∈ Icc 1 32
  swap
  · simp only [act]
    rw [runW_bind, runW_get]; dsimp only
    rcases hl : w.links[c]? with _ | l
    · rfl
    dsimp only
    split
    swap
    · rfl
    rename_i sid ts msg kind e u
    rw [runW_bind, runW_need, if_neg fun t => q ⟨l, e, sid, ts, msg, kind, hl, (Prod.mk.inj u).2, (Prod.mk.inj u).1, t⟩]
  obtain ⟨l, e, sid, ts, msg, kind, hl, he, hd, t⟩ := q
  obtain ⟨l', e'⟩ : ∃ l', l' = _ := ⟨_, rfl⟩
  rw [runW_online k X ch c data w b f l e sid ts msg kind hl hd he t l' e']
  clear e'
  obtain ⟨⟨z, st⟩, sb⟩ := b
  by_cases c1 : kind = 1
  · have v (x) : coreAt X ch (.fastSign e (ts.tail.map (·.val)) msg x) (z, st) f = (.quiet, (z, st), f) := by
      unfold coreAt
      simp only [StepCall.answer, State.answer]
      split
      · split
        · rename_i a ha _ pool hp
          rw [if_neg fun u => h l e a pool sid ts msg kind hl he ha hp hd t ⟨u.1, u.2.1, u.2.2.1, fun _ => u.2.2.2.2⟩]; rfl
        · rfl
      · rfl
    have u (l : Link G) : vaultAt k X ch (.fastSign l e (ts.tail.map (·.val)) msg) ((z, st), sb) f = (.quiet, ((z, st), sb), f) := by
      show runC ch (lowAt k X ch) (l.pads false >>= fun x => bare (.fastSign e _ msg x)) _ f = _
      have := pads_idle k X ch ((z, st), sb) f l
      rw [runC_bind]; dsimp only
      rw [show (runC ch (lowAt k X ch) (l.pads false) ((z, st), sb) f).2.1 = _ from congrArg (·.1) this,
        show (runC ch (lowAt k X ch) (l.pads false) ((z, st), sb) f).2.2 = _ from congrArg (·.2) this]
      show (let y := coreAt X ch (.fastSign e _ msg _) (z, st) f; (y.1, (y.2.1, sb), y.2.2)) = _
      rw [v]
    rw [if_pos c1, u]
  have v : coreAt X ch (.move (.online (.sign e (ts.tail.map (·.val)) msg))) (z, st) f = (.quiet, (z, st), f) := by
    have e1 : (StepCall.move (.online (.sign e (ts.tail.map (·.val)) msg))).answer (z, st) =
        (fun r => (r.1, z, r.2)) <$> State.answer realHooks (.sign e (ts.tail.map (·.val)) msg) st := by
      simp only [StepCall.answer, host, MoulinHelped.answer, mode, StateT.run, StateT.map, Functor.map]
      exact Law.bind_assoc ..
    unfold coreAt
    rw [e1]
    simp only [State.answer]
    split
    · split
      · rename_i a ha _ pool hp
        rw [if_neg fun u => h l e a pool sid ts msg kind hl he ha hp hd t ⟨u.1, u.2.1, u.2.2.1, fun u => absurd u c1⟩]; rfl
      · rfl
    · rfl
  rw [if_neg c1, vaultAt_online, v]

theorem wire_online_refused {c data} (h : ∀ l e a pool, w.links[c]? = some l → l.runBelow = .inr e → b.1.2.runs[e]? = some a → a.result = some (some pool) →
    a.party = l.party ∧ a.transcript.task = l.task ∧ ¬ OnlinePasses { l := l } pool data) : wireAt k X ch (.sign c data) w b f = (none, (w, b), f) :=
  wire_online_fails k X ch w b f fun l e a pool sid ts msg kind hl he ha hp hd t u => let ⟨e1, e2, no⟩ := h l e a pool hl he ha hp
    no ⟨sid, ts, msg, kind, hd, t.1, t.2.1, t.2.2.1, by simpa using t.2.2.2.2, u.2.1, u.2.2.1, fun c => e1 ▸ e2 ▸ u.2.2.2 c⟩
/-- A move that is no online phase, and no reply at the link of a short phase, leaves what the steps keep of short phases. -/
theorem wire_side (s : OnState G) (x : ByteMove G) (f : Feed) (hx : ¬ x matches .sign ..)
    (h : ∀ c a b, x = .reply c a b → ∀ l, s.1.1.links[c]? = some l → l.fast = false) :
    (joined (wireAt k X ch x s.1.1 (s.1.2.2, s.2) f).2.1).1.2.2.2.fast = s.1.2.2.2.fast :=
  Cored.wire_side x hx _ (fun c a b l e u => h c a b e l u) _ f

/-! ## The link after a reply -/
/-- The early run of link l ends its steps on some reply. -/
def Passing (z : GameState G) (l : Link G) : Prop :=
  ∀ e, l.runBelow = .inl e → ∃ a kf r lst κ, z.1.runs[e]? = some a ∧ a.wait = some kf ∧ kf r lst = .done κ
open Refine.Helped.Cored in
theorem step_grows (l : Link G) (r p) (h : b.1.2.runs.length < (vaultAt k X ch (.step l r p) b f).2.1.1.2.runs.length) : Passing b.1 l := by
  intro e he
  let P (z z' : GameState G) : Prop := z.2.runs.length < z'.2.runs.length → ∃ a kf r lst κ, z.1.runs[e]? = some a ∧ a.wait = some kf ∧ kf r lst = .done κ
  let Once {γ : Type} (q : Low G γ) : Prop := ∀ b f, P b.1 (runC ch (lowAt k X ch) q b f).2.1.1
  have pre {γ δ : Type} {q : Low G γ} {g : γ → Low G δ} (hq : Asks (·.isRight) q) (hg : ∀ a, Once (g a)) : Once (q >>= g) := fun b f => by
    have : (runC ch (lowAt k X ch) q b f).2.1.1 = b.1 :=
      hq.keeps (I := fun b' : Cored.Under G => b'.1 = b.1) (by rintro (_ | _) s f a i; exacts [Bool.noConfusion a, i]) b f rfl
    rw [runC_bind, ← this]; exact hg _ _ _
  have sec (x : SecretCall G) : Asks (·.isRight) (safely x) := .ask rfl fun _ => .ret
  have arc (o i j) : Asks (·.isRight) (l.streamsFor o i j) := by
    refine (asks_mapM (fun u => Asks.seq (Asks.map ?_ _) ?_) _).bind fun _ => .ret <;> dsimp only <;> split_ifs <;> first | exact sec _ | exact .ret
  have last (p d v) : Once (bare (.reply e r p d v)) := fun b f => by
    refine All.run (V := fun y : Response G × GameState G => P b.1 y.2) (p := (StepCall.reply e r p d v).answer b.1) ?_ ch (fun (q : Ora) (_ : Unit) (f : Feed) => (X.ora q, (), f)) () f
    obtain ⟨⟨w, s⟩, -⟩ := b
    simp only [StepCall.answer]
    split
    swap
    · exact .ret fun h => absurd h (lt_irrefl _)
    next a ha =>
    split
    swap
    · exact .ret fun h => absurd h (lt_irrefl _)
    next F hy =>
    cases F
    case done κ =>
      refine (all_true _).map fun _ _ _ => ?_
      simp only [Run.heard, Run.take, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hy
      obtain ⟨kf, hk, ⟨m, b⟩, -, u⟩ := hy
      dsimp only at u
      generalize (if m.spread = true then p.received false else r.list) = lst at u
      split at u
      · cases u
      · generalize Finset.min (α := Party G) _ = o at u
        cases o
        exacts [⟨a, kf, r, lst, κ, ha, hk, Sum.inr.inj u⟩, nomatch u]
    all_goals exact .ret fun h => absurd h (lt_irrefl _)
  have all : Once ((Vault.step l r p).answer false) := by
    simp only [Vault.answer, he]
    refine pre (asks_mapM (fun j => ((arc ..).map _).seq (arc ..)) _) fun _ => ?_
    split_ifs <;> refine pre (by first | exact .ret | exact asks_mapM (fun _ => by apply sec) _) fun _ =>
      pre (by first | exact .ret | exact sec _) fun _ => last _ _ _
  exact all b f h
open Refine.Helped.Cored in
/-- A step past the commit point adds no run. -/
theorem step_length (l : Link G) {e} (he : l.runBelow = .inr e) (r p) : (vaultAt k X ch (.step l r p) b f).2.1.1.2.runs.length = b.1.2.runs.length := by
  let A : StepCall G ⊕ SecretCall G → Prop := Sum.elim (· matches .next .. | .fastNext ..) fun _ => True
  have asks : Asks A ((Vault.step l r p).answer false) := by
    simp only [Vault.answer, he, Sum.elim]
    split
    exacts [(asks_pads (A := A) (fun _ _ _ => trivial) l).bind fun _ => .ask rfl fun _ => .ret, .ask rfl fun _ => .ret]
  refine asks.keeps (I := fun b' : Cored.Under G => b'.1.2.runs.length = b.1.2.runs.length) ?_ b f rfl
  rintro (x | x) ⟨⟨w, s⟩, sb⟩ f a i
  swap
  · exact i
  refine (All.run (V := fun y : x.Reply × GameState G => y.2.2.runs.length = s.runs.length) (p := x.answer (w, s)) ?_ ch
    (fun (q : Ora) (_ : Unit) (f : Feed) => (X.ora q, (), f)) () f).trans i
  cases x <;> try cases a
  · simp only [StepCall.answer]
    repeat' split
    all_goals try exact .ret rfl
    next y _ =>
    refine All.map (V := fun y => y.2.runs.length = s.runs.length) ?_ fun _ h => h
    cases y
    exacts [.ret List.length_set, (Cored.settle_side (fun _ => drawWideMask) _ _ _).mono fun _ h => h.2.trans List.length_set]
  · refine (onward_core _ _ _ w s).mono ?_
    rintro ⟨_, _, _⟩ ⟨-, rfl | ⟨a, -, g⟩⟩
    · rfl
    rcases g.runs with u | ⟨_, _, -, u⟩ <;> exact (congrArg List.length u).trans (by simp [Cored.takes])
variable {k X ch} in
/-- From the steps z, where x gives a value, the wire that it leaves meets Q. -/
def Arrives (z : GameState G) (x : W G α) (Q : Wires G → Prop) : Prop :=
  ∀ w b f, b.1 = z → (runW k X ch x w b f).1.1 ≠ none → Q (runW k X ch x w b f).1.2
variable {k X ch} in
theorem arrives_bind {z} {x : W G α} {g : α → W G β} {Q} {V : α → Prop} (hx : Wired.Hold k X ch (fun _ => True) x V)
    (hg : ∀ a, V a → Arrives (k := k) (X := X) (ch := ch) z (g a) Q) (ha : Cored.Aside k X ch x) : Arrives (k := k) (X := X) (ch := ch) z (x >>= g) Q := by
  intro w b f hz
  have := (hx w b f trivial).2
  have q := ha w b f
  rw [runW_bind]
  rcases e : runW k X ch x w b f with ⟨⟨_ | a, w'⟩, b', f'⟩ <;> rw [e] at this q
  exacts [fun h => absurd rfl h, hg _ (this _ rfl) w' b' f' (q.trans hz)]
variable {k X ch} in
theorem aside_of_quiet {x : W G α} (h : Cored.Obeys (fun v => v matches .sec .. | .audit ..) x) : Cored.Aside k X ch x := fun w b f => by
  refine (h w).keeps (I := fun b' : Cored.Under G => b'.1 = b.1) (fun v s f a i => ?_) b f rfl
  cases v <;> try cases a
  case sec => exact i
  case audit l B => exact (congrArg (·.2.1.1) (runW_audit k X ch l B w s f)).trans i
open Refine.Helped.Wired in
/-- A link that answers a reply has taken it: it keeps its party, parts and count of attempts, and holds its identifier. -/
theorem reply_facts {c} {l : Link G} (hl : w.links[c]? = some l) (common private' : Bytes)
    (h : (wireAt k X ch (.reply c common private') w b f).1 ≠ none) :
    LinkAt c (fun l' => l'.party = l.party ∧ l'.parts = l.parts ∧ l'.attempts = l.attempts ∧
      (l'.fast = l.fast ∧ l'.start = l.start ∧ ∀ e, l.runBelow = .inr e → l'.runBelow = l.runBelow) ∧ ∃ x, l.cut common private' = some x ∧ l'.sid = ridOf X l x ∧
        (l'.task = l.task ∧ l'.n = l.n + 1 ∨ l.task.slots ≠ 0 ∧ l'.task = l.task.afterCommit ∧ l'.n = 17 ∧ Passing b.1 l))
      (wireAt k X ch (.reply c common private') w b f).2.1.1 := by
  rw [wire_reply k X ch c common private' w b f l hl] at h ⊢
  refine (?_ : Arrives b.1 (l.reply k c common private') _) w b f rfl h
  generalize b.1 = z
  rw [reply_pre_post, replyPre_eq]
  unfold wTests
  have any {γ : Type} (x : W G γ) : Hold k X ch (fun _ => True) x fun _ => True := fun _ _ _ _ => ⟨trivial, fun _ _ => trivial⟩
  have sec (x : SecretCall G) (h) : Cored.Obeys (fun v : Vault G => v matches .sec .. | .audit ..) (MoulinHelped.down (.sec x h)) := Cored.ob_down _ rfl
  set F := fun l' : Link G => l'.party = l.party ∧ l'.parts = l.parts ∧ l'.attempts = l.attempts ∧
      (l'.fast = l.fast ∧ l'.start = l.start ∧ ∀ e, l.runBelow = .inr e → l'.runBelow = l.runBelow) ∧ ∃ x, l.cut common private' = some x ∧ l'.sid = ridOf X l x ∧
        (l'.task = l.task ∧ l'.n = l.n + 1 ∨ l.task.slots ≠ 0 ∧ l'.task = l.task.afterCommit ∧ l'.n = 17 ∧ Passing z l) with hF
  have put (l₁ : Link G) (said w b f) (h : ∀ b o, F { l₁ with last := b, isOpen := o }) : LinkAt c F (runW k X ch (l₁.put c said) w b f).1.2 := by
    cases said
    case sent b' => exact (still_message l₁ b' _ b f (linkAt_set (h ..))).1
    all_goals exact linkAt_set (h l₁.last false)
  have rest (w x bad) (hx : l.cut common private' = some x) : Arrives (k := k) (X := X) (ch := ch) z (wRest k l common (replyOwe c) w x bad) (LinkAt c F) := by
    have post (l₁ : Link G) (r) (h : l₁.task = l.task ∧ l₁.party = l.party ∧ l₁.attempts = l.attempts ∧ l₁.n = l.n + 1 ∧ l₁.parts = l.parts ∧ l₁.sid = ridOf X l x ∧ l₁.runBelow = l.runBelow ∧ l₁.fast = l.fast ∧ l₁.start = l.start) :
        Arrives (k := k) (X := X) (ch := ch) z (replyPost c l.task l₁ x r bad) (LinkAt c F) := by
      rintro w b f rfl -
      have grows := step_grows k X ch b f l₁ r ⟨fun _ => none, l₁.received x, bad⟩
      have same (e) (he : l₁.runBelow = .inr e) := step_length k X ch b f l₁ he r ⟨fun _ => none, l₁.received x, bad⟩
      unfold replyPost
      rw [runW_bind, runW_down, vaultAt_look]; dsimp only
      rw [runW_bind, runW_down]; dsimp only
      rw [runW_bind, runW_down, vaultAt_look]; dsimp only
      simp only [List.length_map]
      generalize (vaultAt k X ch (.step l₁ r ⟨fun _ => none, l₁.received x, bad⟩) b f) = y at grows same ⊢
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
      have late (u : b.1.2.runs.length < y.2.1.1.2.runs.length) (e) (he : l.runBelow = .inr e) : False := u.ne' (same e (h7.trans he))
      split
      all_goals
        try rw [runW_bind, runW_modify]
        refine put _ _ _ _ _ fun _ _ => ?_
        split_ifs with u1 u2
        all_goals first
          | exact ⟨h2, h5, h3, ⟨h8, h9, fun _ _ => h7⟩, x, hx, h6, .inl ⟨h1, h4⟩⟩
          | exact ⟨h2, h5, h3, ⟨h8, h9, fun e he => (late ‹_› e he).elim⟩, x, hx, h6, .inl ⟨h1, h4⟩⟩
          | exact ⟨h2, h5, h3, ⟨h8, h9, fun e he => (late u1.1 e he).elim⟩, x, hx, h6, .inr ⟨u1.2, rfl, rfl, fun e he => grows u1.1 e (h7.trans he)⟩⟩
          | exact absurd u1.1 u2
    have keyed (l₁ : Link G) : Hold k X ch (fun _ => True) (l₁.keyed k x w) fun l' => ∃ a a' a'', l' = { l₁ with keys := a, runs := a', apart := a'' } := by
      unfold Link.keyed
      dsimp only
      split <;> exact still_bind (any _) fun y => still_bind (any _) fun _ => still_bind (any _) fun _ => hold_pure ⟨_, _, _, rfl⟩
    have keyed' (l₁ : Link G) : Cored.Aside k X ch (l₁.keyed k x w) := aside_of_quiet (by
      unfold Link.keyed
      dsimp only
      split <;> refine Cored.ob_bind (by first | exact Cored.ob_pure | exact sec _ _) fun y =>
        Cored.ob_bind (Cored.ob_mapM fun ⟨⟨_, _⟩, _⟩ => Cored.ob_bind (Cored.ob_need _) fun _ => Cored.ob_map _ (sec _ _)) fun _ =>
          Cored.ob_bind (Cored.ob_mapM fun _ => Cored.ob_map _ (sec _ _)) fun _ => Cored.ob_pure)
    have sid : Hold k X ch (fun _ => True) (if l.n = 0 then Hash "rid" (l.parts ++ (l.task.partyList ++ l.task.receiverList).map x.bytes) else pure l.sid)
        (· = ridOf X l x) := by
      unfold ridOf; split
      exacts [fun _ _ _ h => ⟨h, fun _ e => (Option.some.inj e).symm⟩, hold_pure rfl]
    have owe (l₁ : Link G) (r) (h : l₁.task = l.task ∧ l₁.party = l.party ∧ l₁.attempts = l.attempts ∧ l₁.n = l.n + 1 ∧ l₁.parts = l.parts ∧ l₁.sid = ridOf X l x ∧
        l₁.runBelow = l.runBelow ∧ l₁.fast = l.fast ∧ l₁.start = l.start) : Arrives (k := k) (X := X) (ch := ch) z (replyOwe c l.task l₁ x r bad) (LinkAt c F) := fun w b f => by
      obtain ⟨_, _, _, u⟩ := owe_run k X ch w b f c l.task l₁ x r bad
      rw [u]; exact post _ r (by exact h) w b f
    have facts : Cored.Aside k X ch (l.facts x w common) := fun w' b f => by
      obtain ⟨_, e⟩ := facts_run k X ch w' b f l x w common
      rw [e]
    rw [wRest_eq]
    refine arrives_bind sid (fun _ u => arrives_bind (any _) (fun m _ => arrives_bind (any _) (fun dg _ => arrives_bind (V := fun l₁ => l₁.task = l.task ∧ l₁.party = l.party ∧
      l₁.attempts = l.attempts ∧ l₁.n = l.n + 1 ∧ l₁.parts = l.parts ∧ l₁.sid = ridOf X l x ∧ l₁.runBelow = l.runBelow ∧ l₁.fast = l.fast ∧ l₁.start = l.start) ?_
      (fun l₁ h => arrives_bind (any _) (fun _ _ => owe _ _ h) ?_) ?_) fun _ _ _ => rfl) facts) ?_
    · split
      · intro w' b f hw
        exact ⟨trivial, fun a e => by obtain ⟨_, _, _, rfl⟩ := (keyed _ w' b f hw).2 a e; exact ⟨rfl, rfl, rfl, rfl, rfl, u, rfl, rfl, rfl⟩⟩
      · exact hold_pure ⟨rfl, rfl, rfl, rfl, rfl, u, rfl, rfl, rfl⟩
    · split <;> exact fun _ _ _ => rfl
    · split
      exacts [keyed' _, fun _ _ _ => rfl]
    · split <;> exact fun _ _ _ => rfl
  have need (p : Prop) : Cored.Aside k X ch (need' p : W G Unit) := aside_of_quiet (Cored.ob_need p)
  have spoiled (x : Cut G) : Cored.Aside k X ch (l.spoiled x) := aside_of_quiet (Cored.ob_map _ (Cored.ob_filterM fun ⟨⟨f, j⟩, y⟩ => by
    dsimp only
    split
    exacts [Cored.ob_map _ (sec _ _), Cored.ob_map _ (sec _ _), Cored.ob_pure]))
  have entry (fd : MoulinHelped.Field G) : Cored.Aside k X ch (l.entry l.last fd) := aside_of_quiet (by
    cases fd <;> try exact Cored.ob_pure
    simp only [Link.entry]
    split
    exacts [Cored.ob_map _ (Cored.ob_mapM fun _ => sec _ _), Cored.ob_map _ (Cored.ob_mapM fun _ => sec _ _), Cored.ob_down _ rfl])
  refine arrives_bind (any _) (fun w _ => arrives_bind (any _) (fun _ _ => arrives_bind (any _) (fun _ _ => ?_) fun _ _ _ => rfl) (need _)) fun _ _ _ => rfl
  split
  · rename_i x hx
    split
    · exact arrives_bind (any _) (fun _ _ => arrives_bind (any _) (fun _ _ => arrives_bind (any _) (fun _ _ => rest _ _ _ hx) (spoiled _)) (need _)) (entry _)
    · exact arrives_bind (any _) (fun _ _ => rest _ _ _ hx) (spoiled _)
  · exact fun _ _ _ _ h => absurd rfl h
variable {c} {l : Link G} (hl : w.links[c]? = some l) (common private' : Bytes) (h : (wireAt k X ch (.reply c common private') w b f).1 ≠ none)
include hl h
theorem reply_link : Wired.LinkAt c (fun l' => l'.party = l.party ∧ l'.parts = l.parts ∧ l'.attempts = l.attempts ∧ ∃ x, l.cut common private' = some x ∧
    l'.sid = ridOf X l x ∧ (l'.task = l.task ∧ l'.n = l.n + 1 ∨ l.task.slots ≠ 0 ∧ l'.task = l.task.afterCommit ∧ l'.n = 17 ∧ Passing b.1 l))
    (wireAt k X ch (.reply c common private') w b f).2.1.1 :=
  fun l' e => let ⟨a1, a2, a3, _, a4⟩ := reply_facts k X ch w b f hl common private' h l' e; ⟨a1, a2, a3, a4⟩
theorem reply_short : Wired.LinkAt c (·.fast = l.fast) (wireAt k X ch (.reply c common private') w b f).2.1.1 :=
  fun l' e => (reply_facts k X ch w b f hl common private' h l' e).2.2.2.1.1
end Refine.Helped
