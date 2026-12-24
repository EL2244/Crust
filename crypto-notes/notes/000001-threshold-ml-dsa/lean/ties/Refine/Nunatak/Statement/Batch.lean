import Refine.Nunatak.Statement.Game
import Refine.Nunatak.Statement.EngineValues
import Nunatak.Engine.Statement.Wire
/-!
# The calls of a batch, as programs over the model's engine

party.rs runs a batch in six calls: begin and ask at E₁, join at E₂, deal at the dealer, dealt at E₁ and exchange at both
signers. Here each call is a program that reads the same bytes and asks the honest parties of Nunatak.Engine.Wire, the
model's engine with the signers' link as bytes, for what needs a secret. It keeps the public part of the party's state in the
notes of Statement.Wire, with the batch in work and the names that the party has run. An abort carries its kind if that public
part decides it, and none if a secret does (Statement.Dealer and Statement.Signer bind those kinds). No claim reads the
kinds that dealt and exchange carry here; Statement.Total binds them.
-/
noncomputable section
namespace Refine.Nunatak.Batch
open Aeneas Aeneas.Std Common Rust _root_.Nunatak _root_.Nunatak.Protocol Classical Function
open _root_.Nunatak.Engine (Call Plan Request Sid B32 RAsk PartOne PartTwo)
open Refine.Nunatak.Engine Refine.Nunatak.Wire
open nunatak (Abort)

abbrev Ask := Nunatak.Engine.Wire.Ask gfField etaMac
/-- A program that calls the engine's oracles and asks the model's parties. -/
abbrev Above := Prog ((world.Q ⊕ Call gfField etaMac) ⊕ Ask)
  (Two (Two world.R (Call.Reply gfField etaMac)) (Nunatak.Engine.Wire.Ask.Reply gfField etaMac))
/-- The batch in work, with its run in the model and its plan in the crate's form. -/
inductive Stage
  | begun (run : ℕ) (plan : nunatak.engine.Plan) (p : Plan) (n₁ : B32)
  | asked (run : ℕ) (plan : nunatak.engine.Plan) (rq : Request)
  | joined (run : ℕ) (plan : nunatak.engine.Plan) (rq : Request)
  | running (run : ℕ) (plan : nunatak.engine.Plan) (rq : Request) (sid : Sid)
/-- What the batch in work is to signing. -/
def Stage.work : Stage → Work
  | .begun _ plan .. | .running _ plan .. => ⟨plan.old.val.map oldName, some plan, true, plan.roles⟩
  | .asked _ plan _ => ⟨plan.old.val.map oldName, none, true, plan.roles⟩
  | .joined _ plan _ => ⟨[], none, false, plan.roles⟩
/-- The notes, each party's batch in work and the names that it has run, and the count of the model's runs. -/
structure Books where (notes : Notes) (stage : Party → Option Stage) (seen : Party → List Sid) (runs : ℕ)
/-- A call, which keeps its books when it aborts. -/
abbrev Act := ExceptT (Option Abort) (StateT Books Above)
def asks (x : Ask) : Act x.Reply := ExceptT.lift (StateT.lift
  (call (R := Two (Two world.R (Call.Reply gfField etaMac)) (Nunatak.Engine.Wire.Ask.Reply gfField etaMac)) (Sum.inr x)))
def nameOf (rq : Request) : Act Sid := ExceptT.lift (StateT.lift
  (call (R := Two (Two world.R (Call.Reply gfField etaMac)) (Nunatak.Engine.Wire.Ask.Reply gfField etaMac))
    (Sum.inl (Sum.inr (.sid rq)))))
def refuse {α : Type} (e : Abort) : Act α := throw (some e)
/-- The value, or an abort whose kind a secret decides. -/
def given {α : Type} (o : Option α) : Act α := o.elim (throw none) pure

/-! ## Bytes -/

/-- The value with this property, if there is one. -/
def the {α : Type} (P : α → Prop) : Option α := if h : ∃ a, P a then some h.choose else none
/-- Round 0 and the request. -/
def readBegin (x : Bytes) : Option (nunatak.engine.Plan × Plan × B32) :=
  the fun y => IsPlan y.1 y.2.1 ∧ y.2.1.Ok ∧ x = planBytes y.2.1 ++ b32Bytes y.2.2
def readRequest (tr x : Bytes) : Option Request := the fun rq => (rq.plan.Ok ∧ rq.plan.old.Nodup) ∧ x = requestBytes tr rq
/-- The bytes of the dealer's parts. -/
def oneBytes (p : Plan) (v : PartOne gfField etaMac) : Bytes := (the fun y => y.length = oneLen p ∧ oneOf p y = v).getD []
def twoBytes (p : Plan) (v : PartTwo gfField etaMac) : Bytes := (the fun y => y.length = twoLen p ∧ twoOf p y = v).getD []
/-- Bytes after their length, and the rest. -/
def framed (x : Bytes) : Option (Bytes × Bytes) := (Wire.cut 4 x).bind fun y => Wire.cut (number y.1) y.2

/-! ## The calls -/

variable (tr : Bytes) (p : Party)
def note (f : Note → Note) : Act Unit :=
  modify fun B => { B with notes := { B.notes with party := update B.notes.party p (f (B.notes.party p)) } }
def enter (s : Option Stage) : Act Unit := do
  modify fun B => { B with stage := update B.stage p s }
  note p ({ · with working := s.map Stage.work })
/-- Each old nonce of the plan is the party's own, under the plan's roles, unspent and idle. -/
def holdsOld (plan : nunatak.engine.Plan) : Act Unit := do
  match (plan.old.val.map oldName).mapM (findNonce ((← get).notes.party p) plan.roles) with
  | .error e => refuse e
  | .ok _ => pure ()
/-- No batch is in work, apart from one that the party has joined and heard no more of. -/
def idle : Act Unit := do
  match (← get).stage p with
  | none | some (.joined ..) => pure ()
  | _ => refuse .Order
/-- The batch in work ends, as on a call out of turn. -/
def quit {α : Type} (e : Abort) : Act α := do
  note p fun n => (n.working.bind (·.drops)).elim id dropPlan n
  enter p none
  refuse e
def outOfTurn {α : Type} : Act α := quit p .Order
/-- A party runs a name once. -/
def unseen (rq : Request) : Act Sid := do
  let sid ← nameOf rq
  if sid ∈ (← get).seen p then refuse .Used else pure sid
def see (sid : Sid) : Act Unit := modify fun B => { B with seen := update B.seen p (B.seen p ++ [sid]) }
/-- The number of a new run. -/
def newRun : Act ℕ := modifyGet fun B => (B.runs, { B with runs := B.runs + 1 })
def begin (plan : nunatak.engine.Plan) : Act Bytes := do
  idle p
  let some m := the fun m => IsPlan plan m ∧ m.Ok | refuse .Malformed
  if plan.roles.first.val ≠ p then refuse .Order
  holdsOld p plan
  let n₁ ← given (← asks (.pass (.start m) rfl))
  enter p (some (.begun (← newRun) plan m n₁))
  pure (planBytes m ++ b32Bytes n₁)
def ask (x : Bytes) : Act Bytes := do
  let some (.begun run plan m n₁) := (← get).stage p | outOfTurn p
  if x.length ≠ 64 then quit p .Malformed else
  enter p none
  let rq : Request := ⟨m, n₁, toB32 x⟩
  let tag ← given (← asks (.pass (.adopt run rq.n₂) rfl))
  enter p (some (.asked run plan rq))
  pure (requestBytes tr rq ++ b32Bytes tag ++ x.drop 32)
def deal (roles : nunatak.Roles) (x : Bytes) : Act Bytes := do
  if x.length < 64 then refuse .Malformed
  let some rq := readRequest tr (x.take (x.length - 64)) | refuse .Malformed
  if ¬ IsRoles roles rq.plan.roles ∨ rq.plan.roles 0 ≠ p then refuse .Order
  let some (one, two) ← asks (.pass (.deal rq (toB32 (x.drop (x.length - 64))) (toB32 (x.drop (x.length - 32)))) rfl)
    | refuse .Mac
  pure (le 4 (oneLen rq.plan + 32) ++ oneBytes rq.plan one.1 ++ b32Bytes one.2 ++ twoBytes rq.plan two.1 ++ b32Bytes two.2)
def dealt (x : Bytes) : Act Bytes := do
  let some (.asked run plan rq) := (← get).stage p | outOfTurn p
  enter p none
  let sid ← unseen p rq
  let some (one, two) := framed x | refuse .Malformed
  holdsOld p plan
  if one.length ≠ oneLen rq.plan + 32 then throw none
  let out ← given (← asks (.part run (.inl (oneOf rq.plan one)) (toB32 (one.drop (oneLen rq.plan)))))
  let body ← given out.1
  see p sid
  enter p (some (.running run plan rq sid))
  pure (le 4 two.length ++ two ++ body)
def join (roles : nunatak.Roles) (x : Bytes) : Act Bytes := do
  idle p
  let some (plan, m, n₁) := readBegin x | refuse .Malformed
  if plan.roles ≠ roles ∨ plan.roles.second.val ≠ p then refuse .Order
  holdsOld p plan
  let (n₂, tag) ← given (← asks (.pass (.join m n₁) rfl))
  enter p (some (.joined (← newRun) plan ⟨m, n₁, n₂⟩))
  pure (b32Bytes n₂ ++ b32Bytes tag)
/-- The names after a batch joins signing. -/
def joinNames (N : Names) (roles : Roles) (sid : Bytes) (plan : nunatak.engine.Plan) : Names :=
  ⟨N.batches ++ [sid], N.nonces ++ (List.range plan.fresh.val).map fun j => ((sid, j), roles),
    N.attempts ++ (List.range plan.attempts.val.length).map (sid, ·), N.plans ++ [(roles, plan)]⟩
/-- After a body is taken. A batch joins signing once either of its signers finishes, and each signer that finishes keeps it. -/
def after (run : ℕ) (plan : nunatak.engine.Plan) (rq : Request) (sid : Sid) (out : Option Bytes × Bool) : Act (Option Bytes) := do
  if out.2 then
    if b64Bytes sid ∉ (← get).notes.names.batches then
      let key ← given (← asks (.pass (.onlineKey run) rfl))
      modify fun B => { B with notes := { B.notes with
        names := joinNames B.notes.names rq.plan.roles (b64Bytes sid) plan
        link := update B.notes.link (b64Bytes sid) (b32Bytes key) } }
    modify fun B => { B with notes := { B.notes with kept := (b64Bytes sid, p) :: B.notes.kept } }
    match keep (b64Bytes sid) plan ((← get).notes.party p) with
    | .ok n => note p fun _ => n
    | .error e => refuse e
  else enter p (some (.running run plan rq sid))
  pure out.1
def exchange (x : Bytes) : Act (Option Bytes) := do
  let ends (drop : Note → Note) (body : Act (Option Bytes)) : Act (Option Bytes) := do
    enter p none
    let r ← tryCatch body fun e => do note p (Note.forget ∘ drop); throw e
    note p Note.forget
    pure r
  match (← get).stage p with
  | some (.joined run plan rq) => ends id do
    let sid ← unseen p rq
    holdsOld p plan
    let some (two, body) := framed x | refuse .Malformed
    if two.length ≠ twoLen rq.plan + 32 then throw none
    let _ ← given (← asks (.part run (.inr (twoOf rq.plan two)) (toB32 (two.drop (twoLen rq.plan)))))
    let out ← given (← asks (.bytes run body))
    see p sid
    after p run plan rq sid out
  | some (.running run plan rq sid) => ends (dropPlan plan) do after p run plan rq sid (← given (← asks (.bytes run x)))
  | _ => outOfTurn p

end Refine.Nunatak.Batch
