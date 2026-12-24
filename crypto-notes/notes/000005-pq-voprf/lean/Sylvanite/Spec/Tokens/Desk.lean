import Sylvanite.Spec.Tokens.Visits
import Sylvanite.Spec.Loop
import Sylvanite.Gen.Tokens.Desk
/-!
The token client of the library: desk.rs over a store, a clock, a generator and the network. The adversary is issuer,
sites and network. It sets clients up, opens objects, starts visits, refills and forgetting at any time,
answers every step, makes store and generator fail, moves the time and publishes lists. It sees every step of every
object, but for the names, contents and deadlines of records and the calls of the generator. The game decides nothing
for the client. Its rules: clocks lead by a fixed amount of at most `D`, plus up to 300 seconds at each reading; only the
client writes its store; lists come from a `Feed`.
-/
open Aeneas Aeneas.Std ENNReal sylvanite_tokens
namespace Sylvanite.Tok.Desk
open Final hiding Bytes
open Final.Model machine Impl Impl.Tok Impl.Tok.Cl Engine Gate Tok.Ind
open Visits (reading heads Head)

/-- What comes of a step: the event from the network or the file; a fault of the store, after which the
write has happened or not; the number of the call in this step at which the generator fails; the error of the clock.
Only `carried` reads `other`. -/
structure Reply where
  ev : Event
  fault : Option Bool
  broken : Option ℕ
  jitter : ℕ
  other : Option Cl.V := none

/-- What can reach a client as a list at a time. `tick` tells the source that time has passed. -/
structure Feed (Λ : Keys.Lists) where
  tick : Option Λ.X
  file : Λ.H → ℕ → Cl.V → Prop

variable {Λ : Keys.Lists} (F : Feed Λ)

/-- The time moves forward, below `2 ^ 62`, or the adversary publishes. -/
def Feed.pass (x : ℕ ⊕ Λ.X) (p : ℕ × Λ.H) : ℕ × Λ.H :=
  x.elim (fun t => if p.1 < t ∧ t < 2 ^ 62 then (t, F.tick.elim p.2 (Λ.next · t p.2)) else p) fun x => (p.1, Λ.next x p.1 p.2)

def Feed.Admits (p : ℕ × Λ.H) (x : Reply) : Prop := ∀ y, x.ev = .Bytes y → F.file p.2 p.1 y

variable (Λ) in
/-- Objects have numbers of their own: `make` names the client, `start` and `go` only the object. -/
inductive Query
  | setup (n : ℕ) (c : accept.Config) (lead : Fin 3001)
  | make (n h : ℕ) (op : U8) (site : Cl.V)
  | start (h : ℕ) (field : Str) (jitter : ℕ)
  | go (h : ℕ) (x : Reply)
  | ask (x : ℕ ⊕ Λ.X)
  | look (n : ℕ)

/-- What shows of a step. Records are named by their kind; `left` is the time to the deadline. -/
inductive Out
  | read (r : ℕ) | swap (r : ℕ) | put (r : ℕ) | file
  | get (url : Bytes) (limit left : ℕ)
  | post (url : Bytes) (form : ℕ) (body : Bytes) (limit left : ℕ)
  | header (value : Bytes) | count (n : ℕ) | fail (e : Client.Err)

def Out.ends : Out → Bool | .header _ | .count _ | .fail _ => true | _ => false

def seen (now : U64) : desk.Io → Option Out
  | .Read x _ => some (.read ((vV x).headD 0).toNat)
  | .Swap x .. => some (.swap ((vV x).headD 0).toNat)
  | .Put x .. => some (.put ((vV x).headD 0).toNat)
  | .File => some .file
  | .Get u n last => some (.get (vV u) n.val (last.val - now.val))
  | .Post u f b n last => some (.post (vV u) f.val (vV b) n.val (last.val - now.val))
  | .Header h => some (.header (vV h))
  | .Count n => some (.count n.val)
  | .Fail e => some (.fail (errV e))
  | .Coins _ => none

/-- **All that a client keeps**, beside its settings, its open objects and a bundled list (which the adversary hands over): how far its clock leads; the cells tried in this period; whether it
has stored the newest key; for this period and the next, the number of tokens in each cell; the seconds for which a
refill excludes others. -/
structure Mem where
  lead : Fin 3001 := 0
  tried : Fin 16 → Bool := fun _ => false
  kept : Bool := false
  purse : Bool → Fin 16 → Fin 32 := fun _ _ => 0
  lease : Fin 4202 := 0

/-- The token key for the tokens of each period. -/
abbrev Issued := ℕ → Option Bytes

abbrev Query.Ans : Query Λ → Type
  | .setup .. | .make .. => Bool
  | .start .. | .go .. => Option Out
  | .ask _ => (ℕ × Λ.H) × Issued
  | .look _ => Option (accept.Config × Mem)

variable (l : Limits) (D P : ℕ) (k : Kind) (ok : accept.Config → Prop)

def typ : U16 := ⟨.ofNat 16 k.value⟩

/-- The period, counted 300 seconds late: until then a visit can still use the one before. -/
def era (t : ℕ) : ℕ := (t - 300) / P

/-- Operations start within the limits of the game, at all clocks. -/
def Within (t : ℕ) : Prop := l.start ≤ t ∧ t + D + 300 < l.start + l.windows * (86400 - l.skew)

/-- Settings that the game admits; `n` clients exist. -/
def Fits (n : ℕ) (c : accept.Config) (lead : ℕ) : Prop :=
  n < l.stores ∧ c.failures.val ≤ l.failures ∧ ok c ∧ lead ≤ D ∧ (heads c).Nodup ∧ c.period.val = P

/-! ### The clients -/

/-- Settings, lead and number; the store; and, for `look` only, the token key of the stored public key. -/
structure User where
  cfg : Option (accept.Config × Fin 3001 × ℕ) := none
  store : Bytes → Bytes := fun _ => []
  key : Option Bytes := none

structure Tab (K St : Type) where
  owner : ℕ
  d : desk.Desk K St
  todo : Option desk.Io := none
  dead : Bool := false

/-- `issued` and `newest` note the keys that refills have selected; no client reads them. -/
structure World (Λ : Keys.Lists) (K St : Type) where
  users : ℕ → User := fun _ => {}
  tabs : ℕ → Option (Tab K St) := fun _ => none
  count : ℕ := 0
  now : ℕ × Λ.H
  issued : Issued := fun _ => none
  newest : Option Bytes := none

open Classical in
/-- The store does nothing after the deadline. -/
noncomputable def stored (s : Bytes → Bytes) (x : Reply) (now : U64) : desk.Io → Event × (Bytes → Bytes)
  | .Read r last => (if last < now then x.ev else (access (s (vV r)) x.fault none).1, s)
  | .Swap r last old new => if last < now then (x.ev, s) else
      Prod.map id (Function.update s (vV r)) (access (s (vV r)) x.fault (vV old, vV new))
  | .Put r last new => if last < now then (x.ev, s) else
      Prod.map id (Function.update s (vV r)) (access (s (vV r)) x.fault (s (vV r), vV new))
  | _ => (x.ev, s)

variable {T K St Sk E Q : Type} {R : Q → Type} {M : Model Q R} (I : sylvanite_core.scheme.Scheme T K St Sk E) (code : U8)
  [sylvanite_core.Hasher] [Secrets]

/-- Round `i` of the loop of the untranslated code over `Coins`. `none` is a panic. -/
noncomputable def lap (broken : Option ℕ) (now : U64) : ℕ × Result (desk.Io × desk.Desk K St) →
    M.Adv Empty Empty.elim (Option (ℕ × Result (desk.Io × desk.Desk K St) ⊕ desk.Io × desk.Desk K St))
  | (i, r) => match val r with
    | some (.Coins n, d) =>
      let next x := some (.inl (i + 1, desk.inner I d x now))
      if broken = some i ∧ draws d.todo then pure (next none) else (fun x => next (some x)) <$> Comp.coin (draw n)
    | o => pure (o.map .inr)

noncomputable def opened (c : accept.Config) (no : ℕ) (op : U8) (site : Cl.V) : Option (desk.Desk K St) :=
  match val (desk.open I c (secret c no) op site) with
  | some (.Ok d) => if d.client.engine.code = code ∧ kindV d.client.config.kind = k then some d else none
  | _ => none

/-- The states of an object under any calls. -/
inductive Reach : desk.Desk K St → Prop
  | opened {c no op site d} : opened k I code c no op site = some d → Reach d
  | start {d f t io d'} : Reach d → desk.start I d f t = .ok (io, d') → Reach d'
  | resume {d ev t io d'} : Reach d → desk.resume I d ev t = .ok (io, d') → Reach d'
  | inner {d x t io d'} : Reach d → desk.inner I d x t = .ok (io, d') → Reach d'

/-- `r` and the calls after it ask for coins `n` times in a row, for some answers. -/
inductive Asks : ℕ → Result (desk.Io × desk.Desk K St) → Prop
  | zero {r} : Asks 0 r
  | succ {n m d x t} : Asks n (desk.inner I d x t) → Asks (n + 1) (.ok (.Coins m, d))

/-- No step asks for coins more than 17 times. -/
def Rounds : Prop := ∀ d, Reach k I code d → ∀ ev t, ¬ Asks I 18 (desk.resume I d ev t)

/-- No call panics, whatever its arguments and whatever came before. -/
def Returns : Prop := (∀ c key op site, (val (desk.open I c key op site)).isSome) ∧ ∀ d, Reach k I code d →
  (∀ f t, (val (desk.start I d f t)).isSome) ∧ (∀ ev t, (val (desk.resume I d ev t)).isSome) ∧
  ∀ x t, (val (desk.inner I d x t)).isSome

/-- After a panic the object is dead. -/
def World.enter (w : World Λ K St) (h : ℕ) (t : Tab K St) (now : U64) : Option (desk.Io × desk.Desk K St) → Option Out × World Λ K St
  | none => (none, { w with tabs := Function.update w.tabs h (some { t with todo := none, dead := true }) })
  | some (io, d) =>
    let w := match t.d.client.at, d.client.at with
      | .List .., .DueSwap p => p.key.elim w fun e =>
          { w with issued := Function.update w.issued (p.now.val / P + 1) (vV e.key), newest := vV e.key }
      | _, _ => w
    (seen now io, { w with tabs := Function.update w.tabs h (some { t with
      d, todo := if (seen now io).all (·.ends) then none else some io, dead := (seen now io).isNone }) })

/-- The state that a store stands for at time `t`. -/
noncomputable def User.mem (u : User) (newest : Option Bytes) (t : ℕ) (c : accept.Config × Fin 3001 × ℕ) : Mem :=
  let record (r : U8) (s : ℕ) := u.store ((val (desk.name (completed c.1) r ⟨.ofNat 8 (s % 3)⟩)).elim [] vV)
  { lead := c.2.1
    tried := fun i => ((Rec.readTimes (record 0#u8 0)).getD [])[i.val]? = some (era P t * P + 1)
    kept := u.key.isSome ∧ u.key = newest
    purse := fun b i => let m := era P t + b.toNat
      .ofNat _ ((blanks (record 2#u8 m)).held.countP fun x => some (Visits.pileOf x) = (heads c.1)[i.val]?.map (·, (m + 1) * P))
    lease := .ofNat _ ((getBe 8 ((record 4#u8 0).drop 8)).elim 0 (·.1) + 1 - c.2.1 - max t 1) }

open Classical in
noncomputable def real : ∀ q : Query Λ, World Λ K St → M.Adv Empty Empty.elim (q.Ans × World Λ K St)
  | .setup n c lead, w => pure <|
    if (w.users n).cfg = none ∧ Fits l D P ok w.count c lead ∧ (opened k I code c w.count 0#u8 (.new _)).isSome then
      (true, { w with users := Function.update w.users n { cfg := some (c, lead, w.count) }, count := w.count + 1 })
    else (false, w)
  | .make n h op site, w => pure <|
    match w.tabs h, (w.users n).cfg.bind fun c => opened k I code c.1 c.2.2 op site with
    | none, some d => (true, { w with tabs := Function.update w.tabs h (some { owner := n, d }) })
    | _, _ => (false, w)
  | .start h field j, w => pure <| match (w.tabs h).bind fun t => (w.users t.owner).cfg.map (t, ·) with
    | some (t, c) => if j ≤ 300 ∧ Within l D w.now.1 ∧ (t.todo = none ∨ t.d.clerk.op = 0#u8) ∧ t.dead = false then
        let now := reading w.now.1 c.2.1 j; w.enter P h t now (val (desk.start I t.d field now)) else (none, w)
    | none => (none, w)
  | .go h x, w => match (w.tabs h).bind fun t => t.todo.bind fun io => (w.users t.owner).cfg.map (t, io, ·) with
    | some (t, io, c) =>
      let now := reading w.now.1 c.2.1 x.jitter
      if 300 < x.jitter ∨ (io matches .File) ∧ ¬ F.Admits w.now x then pure (none, w) else
      let u := w.users t.owner
      let (ev, store) := stored u.store x now io
      let key := match t.d.client.at, io with
        | .KeySwap _ e, .Swap r last old _ => if now ≤ last ∧ u.store (vV r) = vV old ∧ x.fault ≠ some false then vV e.key else u.key
        | _, _ => u.key
      { w with users := Function.update w.users t.owner { u with store, key } }.enter P h t now <$>
        Comp.loop (lap I x.broken now) (0, desk.resume I t.d ev now)
    | none => pure (none, w)
  | .ask x, w => pure ((F.pass x w.now, w.issued), { w with now := F.pass x w.now })
  | .look n, w => pure ((w.users n).cfg.map fun c => (c.1, (w.users n).mem P w.newest w.now.1 c), w)

noncomputable def play {α} (A : M.Adv (Query Λ) Query.Ans α) : M.Adv Empty Empty.elim α :=
  Prod.fst <$> wrap (real F l D P k ok I code) A { now := (0, Λ.init) }

end Sylvanite.Tok.Desk
