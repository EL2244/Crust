import Sylvanite.Spec.Tokens.Desk
import Sylvanite.Proof.Defs.Tokens.IndClaims
/-! The adversary of Spec/Tokens/Desk.lean, with the rules of desk.rs, as an adversary of IndGame.lean. -/
open Aeneas Aeneas.Std ENNReal sylvanite_tokens
namespace Sylvanite.Tok.Desk
open Final hiding Bytes
open Final.Model machine Impl Impl.Tok Impl.Tok.Cl Engine Gate Tok.Ind Sylvanite.Ind
open Visits (reading heads)

inductive Stage | idle | pass | list | barring | peek | take | unbar | barred | release
  deriving DecidableEq

/-- The clerk of an object, with the action that waits. -/
structure Clerk where
  owner : ℕ
  op : U8
  site : Cl.V
  started : Bool := false
  (shelf began last version till : ℕ := 0)
  dead : Bool := false
  stage : Stage := .idle
  holds : Bool := false
  todo : Action := .List

/-- Settings and lead; version and end of the lease; the bar; the token key of the stored key. -/
structure Shelf where
  cfg : Option (accept.Config × Fin 3001) := none
  lease : ℕ × ℕ := (0, 0)
  bar : Bool := false
  key : Option Bytes := none

structure Hall (Λ : Keys.Lists) where
  users : ℕ → Shelf := fun _ => {}
  clerks : ℕ → Option Clerk := fun _ => none
  count : ℕ := 0
  now : ℕ × Λ.H
  issued : Issued := fun _ => none
  newest : Option Bytes := none

def passed (left : ℕ) : Action → Option Out
  | .Read r => some (.read r.val) | .Swap r .. => some (.swap r.val)
  | .Get u n => some (.get (vV u) n.val left) | .Post u f b n => some (.post (vV u) f.val (vV b) n.val left)
  | .Header h => some (.header (vV h)) | .Count n => some (.count n.val) | .Fail e => some (.fail (errV e))
  | _ => none

def inward : Action → Bool
  | .Random _ | .Seal _ | .Check .. | .Validate .. | .Load .. | .Blind .. | .Finalize _ => true
  | _ => false

def Clerk.emit (c : Clerk) (now : U64) : Option Out :=
  match c.stage with
  | .idle | .pass => passed (c.last - now.val) c.todo
  | .list => some .file
  | .peek => some (.read 4) | .take => some (.swap 4) | .release => some (.put 4)
  | .barred => some (.read 5) | .unbar | .barring => some (.put 5)

def Clerk.plan (c : Clerk) (a : Action) (drawn : Bool) (now : ℕ) : Clerk :=
  let stop := c.began + if c.op = 1#u8 then 3600 else 300
  { c with
    todo := a
    last := if counts a ∧ drawn = false then min stop (now + 300) else stop
    stage := match a with
      | .Header _ | .Count _ | .Fail _ => if c.holds then .release else .idle
      | .Swap r .. => if r = 0#u8 then .peek else if r = 2#u8 ∧ c.op = 1#u8 then .barred else .pass
      | .List => .list
      | .Read _ | .Get .. | .Post .. => .pass
      | _ => .idle }

variable {Λ : Keys.Lists} (F : Feed Λ) (l : Limits) (D P : ℕ) (ok : accept.Config → Prop) {Q : Type} {R : Q → Type} {M : Model Q R}

def send (n : ℕ) (i : In) : Adv M (Option Action) :=
  (fun o => (o.getD []).head?) <$> call (RG := Obs.Ans leakage) (.step n () i)
def whole (n : ℕ) : Adv M Whole := call (RG := Obs.Ans leakage) (.leak n ())

/-- The loop over `lap` with `fuel` of 17 rounds left. -/
noncomputable def work {T K St Sk E} (I : sylvanite_core.scheme.Scheme T K St Sk E) [sylvanite_core.Hasher] (broken : Option ℕ) (now : U64) :
    (fuel : ℕ) → Result (desk.Io × desk.Desk K St) → M.Adv Empty Empty.elim (Option (desk.Io × desk.Desk K St))
  | fuel, r => match val r, fuel with
    | some (.Coins n, d), fuel + 1 =>
      if broken = some (16 - fuel) ∧ draws d.todo then work I broken now fuel (desk.inner I d none now)
      else Comp.coin (draw n) >>= fun x => work I broken now fuel (desk.inner I d (some x) now)
    | o, _ => pure o

/-- The calls of MAC, OPRF and generator, as `work`. -/
def drive (n i : ℕ) (broken : Option ℕ) (now : U64) : (fuel : ℕ) → Option Action → Adv M (Option Action)
  | fuel + 1, some a => if inward a then
      send n (.step true i failed (if broken = some (16 - fuel) ∧ draws a then some false else none) now) >>= drive n i broken now fuel
    else pure (some a)
  | _, a => pure a

def Hall.set (w : Hall Λ) (h : ℕ) (c : Clerk) : Hall Λ := { w with clerks := Function.update w.clerks h (some c) }
def Hall.store (w : Hall Λ) (n : ℕ) (u : Shelf) : Hall Λ := { w with users := Function.update w.users n u }

/-- The action under way gets its result. -/
def give (w : Hall Λ) (h : ℕ) (c : Clerk) (ev : Event) (fault : Option Bool) (broken : Option ℕ) (now : U64) :
    Adv M (Option Out × Hall Λ) := do
  let i := 3 * h + c.shelf
  let a ← whole c.owner
  let next ← send c.owner (.step true i ev fault now) >>= drive c.owner i broken now 17
  let a' ← whole c.owner
  let pos (a : Whole) := (a.seats true i).busy.map (·.pos)
  let w := match pos a, pos a' with
    | some (.list ..), some (.dueSwap p) => p.key.elim w fun e =>
        { w with issued := Function.update w.issued (p.now / P + 1) e.key, newest := e.key }
    | some (.keySwap _ e), _ => match c.todo with
      | .Swap _ old _ => if a.key = vV old ∧ fault ≠ some false then w.store c.owner { w.users c.owner with key := e.key } else w
      | _ => w
    | _, _ => w
  let c := next.elim { c with stage := .idle } fun x => c.plan x ((a'.seats true i).busy.any (·.drawn)) now.val
  let o := next.bind fun _ => c.emit now
  pure (o, w.set h { c with dead := o.isNone })

open _root_.Classical in
noncomputable def answer (w : Hall Λ) (h : ℕ) (c : Clerk) (s : accept.Config) (x : Reply) (now : U64) : Adv M (Option Out × Hall Λ) :=
  let u := w.users c.owner
  let wrote := x.fault ≠ some false
  let goes (w : Hall Λ) (c : Clerk) (fine : Prop) (stage : Stage) : Adv M (Option Out × Hall Λ) :=
    if x.fault = none ∧ fine then pure ({ c with stage }.emit now, w.set h { c with stage })
    else give P w h c failed (some false) x.broken now
  if c.last < now.val then pure (some (.fail .store), w.set h { c with stage := .idle }) else
  match c.stage with
  | .list => give P w h c ((val (desk.filed (completed s) (reading c.began 0 0) x.ev)).getD failed) none x.broken now
  | .barring => goes (if wrote then w.store c.owner { u with bar := true } else w) c True .pass
  | .unbar => goes (if wrote then w.store c.owner { u with bar := false } else w) c True .pass
  | .barred => goes w c (u.bar = false) .pass
  | .peek => goes w { c with version := x.fault.elim u.lease.1 fun _ => c.version, till := u.lease.2 } (u.lease.2 < now.val) .take
  | .take => let hit := u.lease = (c.version, c.till)
    goes (if hit ∧ wrote then w.store c.owner { u with lease := (c.version + 1, c.began + 3900) } else w)
      { c with holds := x.fault = none ∧ hit } hit .unbar
  | .release => pure (passed (c.last - now.val) c.todo,
      (if wrote then w.store c.owner { u with lease := (c.version + 2, 0) } else w).set h { c with stage := .idle })
  | _ => give P w h c x.ev (if c.todo matches .Read _ | .Swap .. then x.fault else none) x.broken now

/-- As `User.mem`. -/
noncomputable def Shelf.mem (u : Shelf) (a : Whole) (newest : Option Bytes) (t : ℕ) (c : accept.Config × Fin 3001) : Mem where
  lead := c.2
  tried i := ((Rec.readTimes a.dir).getD [])[i.val]? = some (era P t * P + 1)
  kept := u.key.isSome ∧ u.key = newest
  purse b i := let m := era P t + b.toNat
    .ofNat _ ((a.stock (m % 3)).held.countP fun x => some (Visits.pileOf x) = (heads c.1)[i.val]?.map (·, (m + 1) * P))
  lease := .ofNat _ (u.lease.2 + 1 - c.2 - max t 1)

open _root_.Classical in
noncomputable def hall : ∀ q : Query Λ, Hall Λ → Adv M (q.Ans × Hall Λ)
  | .setup n c lead, w =>
    if (w.users n).cfg = none ∧ Fits l D P ok w.count c lead ∧ val (desk.roomy c) = some true then
      (fun o => if o.isSome then (true, { w.store n { cfg := some (c, lead) } with count := w.count + 1 }) else (false, w)) <$>
        send n (.setup c lead)
    else pure (false, w)
  | .make n h op site, w => pure <| if w.clerks h = none ∧ (w.users n).cfg.isSome ∧ op ∈ [0#u8, 1#u8, 3#u8] then
      (true, w.set h { owner := n, op, site }) else (false, w)
  | .start h field j, w => match (w.clerks h).bind fun c => (w.users c.owner).cfg.map (c, ·) with
    | some (c, s) =>
      let now := reading w.now.1 s.2 j
      let x := ((bv field).headD 0).toNat
      if ¬ (j ≤ 300 ∧ Within l D w.now.1 ∧ (c.stage = .idle ∨ c.op = 0#u8) ∧ c.dead = false) then pure (none, w) else
      if c.started ∧ c.op ≠ 0#u8 ∨ c.op = 1#u8 ∧ ¬ (3600 ≤ now.val % P ∧ now.val % P < P - 7200) ∨
        c.op = 3#u8 ∧ ¬ (field.length = 1 ∧ x < 3) then pure (some (.count 0), w) else do
      let a ← whole c.owner
      let shelf := if c.op = 3#u8 then x else if c.op = 1#u8 then (now.val / P + 1) % 3 else
        if (a.seats true (3 * h + c.shelf)).mem.shown then c.shelf else now.val / P % 3
      let c := { c with started := true, began := now.val, shelf }
      let next ← send c.owner (.begin true (3 * h + shelf) c.op field c.site.deref now)
      let c := next.elim { c with stage := .idle } fun y =>
        let c' := c.plan y false now.val; if c.op = 3#u8 then { c' with stage := .barring } else c'
      let o := next.bind fun _ => c.emit now
      pure (o, w.set h { c with dead := o.isNone })
    | none => pure (none, w)
  | .go h x, w => match (w.clerks h).bind fun c => (w.users c.owner).cfg.map (c, ·) with
    | some (c, s) =>
      if c.stage = .idle ∨ 300 < x.jitter ∨ c.stage = .list ∧ ¬ F.Admits w.now x then pure (none, w)
      else answer P w h c s.1 x (reading w.now.1 s.2 x.jitter)
    | none => pure (none, w)
  | .ask x, w => let p := F.pass x w.now
    (fun _ => ((p, w.issued), { w with now := p })) <$> call (RG := Obs.Ans leakage) (.ask p.1)
  | .look n, w => (fun a => ((w.users n).cfg.map fun c => (c.1, (w.users n).mem P a w.newest w.now.1 c), w)) <$> whole n

noncomputable def coarse {α} (A : M.Adv (Query Λ) Query.Ans α) : Adv M α :=
  Prod.fst <$> wrap (hall F l D P ok) A { now := (0, Λ.init) }

end Sylvanite.Tok.Desk
