import Refine.MoulinMajority.Join.LinkedUnkept
import Refine.MoulinMajority.Join.SoundWire
import Refine.MoulinMajority.Join.StartOpenTests
import Refine.MoulinMajority.Join.Stop
import MoulinMajority.Proof.Simulation.ShapeDigest
open Moulin.Proof.Box MoulinMajority
/-! # The state of the game on bytes after each kind of move -/
noncomputable section
namespace Refine.Moulin
open Classical Finset Shared.Games Moulin.Proof Common Refine.Moulin.Msg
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
    let n := #(G.members ρ); let key (p : ℕ) := (data.drop (3 + 1568 * p)).take 1568
    if data.take 3 = [G.threshold ρ, n, Up.most (G.params ρ) + 65].map (.ofNat 256) ∧ data.length = 3 + 1568 * n + 96 ∧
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
  show (let y := runW k X ch (MoulinMajority.startRun k j data) w b f; (y.1.1, (y.1.2, y.2.1), y.2.2)) = _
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
      have a : (MoulinMajority.answer Task.plan (mode realHooks fun _ _ _ => pure 0) (.start j t) z).run st = (pure ((.quiet, z), st) : Box.X _) := by
        simp only [MoulinMajority.answer, mode, StateT.run_bind]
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
/-- A request that fails a test, or names a link with no ready batch, changes nothing. -/
theorem wire_online_refused {c data} (h : ∀ l e a pool sid ts msg, w.links[c]? = some l → l.runBelow = .inr e → b.1.2.runs[e]? = some a →
      a.result = some (some pool) → decodeParts data = some [sid, ts, msg] → sid = l.sid → ts = counted (ts.tail.map (·.val)) →
      ¬ (ts.tail.map (·.val) ≠ [] ∧ (ts.tail.map (·.val)).Pairwise (· < ·) ∧ ∀ τ ∈ ts.tail.map (·.val), pool.image τ ≠ none)) :
    wireAt k X ch (.sign c data) w b f = (none, (w, b), f) := by
  rw [wireAt_online]
  simp only [act]
  rw [runW_bind, runW_get]; dsimp only
  rcases hl : w.links[c]? with _ | l
  · rfl
  dsimp only
  split
  swap
  · rfl
  rename_i sid ts msg e q
  obtain ⟨hd, he⟩ := Prod.mk.inj q
  rw [runW_bind, runW_need]
  split_ifs with t
  swap
  · rfl
  dsimp only
  rw [runW_bind, runW_down, vaultAt_look]; dsimp only
  have v : coreAt X ch (.move (.online (.sign e (ts.tail.map (·.val)) msg))) b.1 f = (.quiet, b.1, f) := by
    obtain ⟨⟨z, st⟩, sb⟩ := b
    have e1 : (StepCall.move (.online (.sign e (ts.tail.map (·.val)) msg))).answer (z, st) =
        (fun r => (r.1, z, r.2)) <$> State.answer realHooks (.sign e (ts.tail.map (·.val)) msg) st := by
      simp only [StepCall.answer, host, MoulinMajority.answer, mode, StateT.run, StateT.map, Functor.map]
      exact Law.bind_assoc ..
    unfold coreAt
    rw [e1]
    simp only [State.answer]
    split
    · split
      · rename_i a ha _ pool hp
        rw [if_neg fun u => h l e a pool sid ts msg hl he ha hp hd t.1 t.2 ⟨u.1, u.2.1, u.2.2.1⟩]; rfl
      · rfl
    · rfl
  rw [runW_bind, runW_down, vaultAt_online, v]; rfl

/-! ## The link after a reply -/
/-- The early run of link l ends its steps on some reply. -/
def Passing (z : GameState G) (l : Link G) : Prop :=
  ∀ e, l.runBelow = .inl e → ∃ a kf r lst κ, z.1.runs[e]? = some a ∧ a.wait = some kf ∧ kf r lst = .done κ
open Refine.Moulin.Cored in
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
open Refine.Moulin.Wired in
/-- A link that answers a reply has taken it: it keeps its party, parts and count of attempts, and holds its identifier. -/
theorem reply_link {c} {l : Link G} (hl : w.links[c]? = some l) (common private' : Bytes)
    (h : (wireAt k X ch (.reply c common private') w b f).1 ≠ none) :
    LinkAt c (fun l' => l'.party = l.party ∧ l'.parts = l.parts ∧ l'.attempts = l.attempts ∧ ∃ x, l.cut common private' = some x ∧ l'.sid = ridOf X l x ∧
        (l'.task = l.task ∧ l'.n = l.n + 1 ∨ l.task.slots ≠ 0 ∧ l'.task = l.task.afterCommit ∧ l'.n = 17 ∧ Passing b.1 l))
      (wireAt k X ch (.reply c common private') w b f).2.1.1 := by
  rw [wire_reply k X ch c common private' w b f l hl] at h ⊢
  refine (?_ : Arrives b.1 (l.reply k c common private') _) w b f rfl h
  generalize b.1 = z
  rw [reply_pre_post, replyPre_eq]
  unfold wTests
  have any {γ : Type} (x : W G γ) : Hold k X ch (fun _ => True) x fun _ => True := fun _ _ _ _ => ⟨trivial, fun _ _ => trivial⟩
  have sec (x : SecretCall G) (h) : Cored.Obeys (fun v : Vault G => v matches .sec .. | .audit ..) (MoulinMajority.down (.sec x h)) := Cored.ob_down _ rfl
  set F := fun l' : Link G => l'.party = l.party ∧ l'.parts = l.parts ∧ l'.attempts = l.attempts ∧ ∃ x, l.cut common private' = some x ∧ l'.sid = ridOf X l x ∧
        (l'.task = l.task ∧ l'.n = l.n + 1 ∨ l.task.slots ≠ 0 ∧ l'.task = l.task.afterCommit ∧ l'.n = 17 ∧ Passing z l) with hF
  have put (l₁ : Link G) (said w b f) (h : ∀ b o, F { l₁ with last := b, isOpen := o }) : LinkAt c F (runW k X ch (l₁.put c said) w b f).1.2 := by
    cases said
    case sent b' => exact (still_message l₁ b' _ b f (linkAt_set (h ..))).1
    all_goals exact linkAt_set (h l₁.last false)
  have rest (w x bad) (hx : l.cut common private' = some x) : Arrives (k := k) (X := X) (ch := ch) z (wRest k l common (replyPost c) w x bad) (LinkAt c F) := by
    have post (l₁ : Link G) (r) (h : l₁.task = l.task ∧ l₁.party = l.party ∧ l₁.attempts = l.attempts ∧ l₁.n = l.n + 1 ∧ l₁.parts = l.parts ∧ l₁.sid = ridOf X l x ∧ l₁.runBelow = l.runBelow) :
        Arrives (k := k) (X := X) (ch := ch) z (replyPost c l.task l₁ x r bad) (LinkAt c F) := by
      rintro w b f rfl -
      have grows := step_grows k X ch b f l₁ r ⟨fun _ => none, l₁.received x, bad⟩
      unfold replyPost
      rw [runW_bind, runW_down, vaultAt_look]; dsimp only
      rw [runW_bind, runW_down]; dsimp only
      rw [runW_bind, runW_down, vaultAt_look]; dsimp only
      simp only [List.length_map]
      generalize (vaultAt k X ch (.step l₁ r ⟨fun _ => none, l₁.received x, bad⟩) b f) = y at grows ⊢
      obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
      split
      all_goals
        try rw [runW_bind, runW_modify]
        refine put _ _ _ _ _ fun _ _ => ?_
        split_ifs with u1 u2
        all_goals first
          | exact ⟨h2, h5, h3, x, hx, h6, .inl ⟨h1, h4⟩⟩
          | exact ⟨h2, h5, h3, x, hx, h6, .inr ⟨u1.2, rfl, rfl, fun e he => grows u1.1 e (h7.trans he)⟩⟩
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
    have e : wRest k l common (replyPost c) w x bad = (if l.n = 0 then Hash "rid" (l.parts ++ (l.task.partyList ++ l.task.receiverList).map x.bytes) else pure l.sid) >>= fun sid =>
        Hash "view" [if l.n = 0 then sid else l.digest, common] >>= fun dg =>
        (if l.n + 1 = 1 then Link.keyed k { l with sid := sid, n := l.n + 1, digest := dg } x w else pure { l with sid := sid, n := l.n + 1, digest := dg }) >>= fun l₁ =>
        (if l₁.n = 3 ∧ l.task.attempts ≠ 0 then MoulinMajority.down (.sec (.ask (.g (label "audit") (encode [sid, x.word])))) else pure 0) >>= fun a =>
        replyPost c l.task { l₁ with ditherSalt := if l₁.n = 2 then x.word else l₁.ditherSalt, audited := if l₁.n = 3 then (l₁.common x w a common).audited else l₁.audited }
          x (l₁.common x w a common) bad := by
      unfold wRest; dsimp only
      have ib {γ δ : Type} (p : Prop) [Decidable p] (a b : W G γ) (g : γ → W G δ) : (if p then a else b) >>= g = if p then a >>= g else b >>= g := by
        split <;> rfl
      simp only [ib]
    rw [e]
    refine arrives_bind sid (fun _ u => arrives_bind (any _) (fun dg _ => arrives_bind (V := fun l₁ => l₁.task = l.task ∧ l₁.party = l.party ∧
      l₁.attempts = l.attempts ∧ l₁.n = l.n + 1 ∧ l₁.parts = l.parts ∧ l₁.sid = ridOf X l x ∧ l₁.runBelow = l.runBelow) ?_
      (fun l₁ h => arrives_bind (any _) (fun _ _ => post _ _ h) ?_) ?_) fun _ _ _ => rfl) ?_
    · split
      · intro w' b f hw
        exact ⟨trivial, fun a e => by obtain ⟨_, _, _, rfl⟩ := (keyed _ w' b f hw).2 a e; exact ⟨rfl, rfl, rfl, rfl, rfl, u, rfl⟩⟩
      · exact hold_pure ⟨rfl, rfl, rfl, rfl, rfl, u, rfl⟩
    · split <;> exact fun _ _ _ => rfl
    · split
      exacts [keyed' _, fun _ _ _ => rfl]
    · split <;> exact fun _ _ _ => rfl
  have need (p : Prop) : Cored.Aside k X ch (need' p : W G Unit) := aside_of_quiet (Cored.ob_need p)
  have spoiled (x : Cut G) : Cored.Aside k X ch (l.spoiled x) := aside_of_quiet (Cored.ob_map _ (Cored.ob_filterM fun ⟨⟨f, j⟩, y⟩ => by
    dsimp only
    split
    exacts [Cored.ob_map _ (sec _ _), Cored.ob_map _ (sec _ _), Cored.ob_pure]))
  have entry (fd : MoulinMajority.Field G) : Cored.Aside k X ch (l.entry l.last fd) := aside_of_quiet (by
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
end Refine.Moulin
