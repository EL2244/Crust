import Sylvanite.Spec.Passwords.Yard
import Sylvanite.Spec.Math.Passwords.WebRaid.HallDefs
/-! The layer that plays the web server's machine over the raid with a look. -/
namespace Sylvanite.Pw.Yard
open Final Harden Web
open Account (heard)
variable [Raid.Channel] {K St SK α : Type} (shape : Bytes → Option Shape)

/-- What the layer knows of a record that is being set. `Ways.made` keeps those that the raid made, with the hidden
password. -/
structure Sealed where
  kref : Bytes
  stretch : Stretch
  (handle secret : Bytes)

/-- A waiting call: its session or its number in the raid. `record` is what it checks: bytes, or a number in `made`. -/
inductive Task (St : Type)
  | check (p : Waiting St ⊕ ℕ) (record : Option (Bytes ⊕ ℕ)) (new : Option (Option Bytes)) (moves : Bool)
  | set (p : Waiting St ⊕ ℕ) (r : Sealed)

structure Errand (St : Type) where
  (account msg kref : Bytes)
  task : Task St

structure Ways (K St : Type) where
  keys : List (Key K) := []
  (refs bad : List Bytes := [])
  drawn : Bool := false
  records : Bytes → Option (Bytes ⊕ ℕ) := fun _ => none
  jobs : List (Option (Errand St)) := []
  /-- Account, password and data key of each check that left a password to set; for a move, what opened, or its
  number in the raid. -/
  renewals : List (Option (Bytes × Option Bytes × Bytes × Option (Opened ⊕ ℕ))) := []
  made : List Sealed := []
  /-- The account and the number in `made` of each such record that was stored. -/
  past : List (Bytes × ℕ) := []
  /-- Account, bytes and data key of each stolen record. -/
  stolen : List (Bytes × Bytes × Bytes) := []
  /-- The numbers of calls and of opened records in the raid. -/
  (calls opened : ℕ := 0)

abbrev Way (K St SK : Type) := ExceptT Why (StateT (Desk × Ways K St) (Acts Loud Loud.Ans K St SK))

namespace Way
/-- A step of the machine, which the layer runs itself. -/
def own (p : Web.Act K St SK α) : Way K St SK α := fun s => (fun o => (o.1, o.2, s.2)) <$> Acts.own (p.run s.1)
def ask (q : Loud) : Way K St SK q.Ans := fun s => (fun o => (.ok o.1, s)) <$> Acts.game q
def luck : Way K St SK Unit := fun s => pure (if s.1.faults.headD false then .error none else .ok (),
  { s.1 with faults := s.1.faults.tail }, s.2)

/-- A call that takes a number. -/
def opens (q : Loud) (h : q.Ans = Except Err Bytes := by rfl) : Way K St SK (Bytes × ℕ) := do
  let r ← ask q
  let j ← modifyGet fun s => (s.2.calls, s.1, { s.2 with calls := s.2.calls + 1 })
  (·, j) <$> ExceptT.mk (pure ((h ▸ r : Except Err Bytes).mapError some))

/-- What follows the raid's verdict `a` on a last step that calls the host `n` times after Finalize. -/
def closed (a : Except Err Unit) (n : ℕ) (r : Option Sealed) : Way K St SK Unit := do
  if a.isOk then modify fun s => (s.1, r.elim { s.2 with opened := s.2.opened + 1 } fun r => { s.2 with made := s.2.made ++ [r] })
  let bad := a matches .error .badServer
  let x ← ExceptT.lift (if bad then pure () else discard ((List.replicate n ()).mapM fun _ => luck) : Way K St SK Unit).run
  if bad then pure () else discard (ExceptT.lift (own (do write ((← read) - (← get).rate.every))).run)
  ExceptT.mk (pure x)
  ExceptT.mk (pure (a.mapError some))

/-- Takes a unit of the ledger. -/
def reserve : Web.Act K St SK Unit := do
  let old ← read
  match ← charged old with
  | .error e => write old; fail e
  | .ok new => write new.1

inductive Next (St : Type)
  | send (e : Errand St)
  | passed (n : Bytes × Option Bytes × Bytes × Option (Opened ⊕ ℕ))
  | done (key : Bytes)

variable (c : Cfg) (w : Web K)

/-- Sets a password with the key `keep`, which the layer knows. -/
def set (a : Bytes) (pw : Option Bytes) (keep : Option Bytes) : Way K St SK (Next St) :=
  match pw with
  | some pw => (fun o => .send ⟨a, o.1, w.key.1, .set (.inl o.2.1) ⟨w.key.1, w.stretch, o.1.take 32, o.2.2⟩⟩) <$>
      own (party (enrol shape w a pw keep))
  | none => do
    let k ← keep.elim (own (party (rand 32))) pure
    luck
    let (m, j) ← opens (.call (.enrol c a k k))
    pure (.send ⟨a, m, w.key.1, .set (.inr j) ⟨w.key.1, w.stretch, m.take 32, k⟩⟩)

def move (a k : Bytes) : Opened ⊕ ℕ → Way K St SK (Next St)
  | .inl o => (fun x => .send ⟨a, x.1, w.key.1, .set (.inl x.2.1) ⟨w.key.1, w.stretch, x.1.take 32, x.2.2⟩⟩) <$>
      own (party (rekey shape w o))
  | .inr i => (fun x => .send ⟨a, x.1, w.key.1, .set (.inr x.2) ⟨w.key.1, w.stretch, x.1.take 32, k⟩⟩) <$>
      opens (.call (.rekey c i))

/-- A check against bytes that the layer knows, or the decoy. -/
def against (a : Bytes) (pw y : Option Bytes) (kref : Bytes) (record : Option (Bytes ⊕ ℕ)) (new : Option (Option Bytes))
    (moves : Bool) : Way K St SK (Next St) :=
  match pw with
  | none => (fun o => .send ⟨a, o.1, kref, .check (.inr o.2) record new moves⟩) <$> opens (.call (.verify c a y))
  | some pw => (fun o => .send ⟨a, o.1, kref, .check (.inl o.2.1) record new moves⟩) <$> own (party (verify shape w a pw y))

def test (a : Bytes) (pw : Option Bytes) (new : Option (Option Bytes)) : Way K St SK (Next St) := do
  let s ← get
  if s.1.get = .fails then throw none
  let some r := s.2.records a | against shape c w a pw none w.key.1 none none false
  if s.1.get = .odd then throw none
  let some (kref, costs, handle) := r.elim
    (fun y => (Record.read.all y).toOption.map fun r => (r.kref, r.stretch, r.handle))
    (fun i => s.2.made[i]?.map fun r => (r.kref, r.stretch, r.handle)) | throw none
  if ((w.key :: w.older).lookup kref).isSome then
    let moves := new.isNone
    let new := new.or (if kref ≠ w.key.1 ∨ costs ≠ w.stretch then some pw else none)
    match r with
    | .inr i => (fun o => .send ⟨a, o.1, kref, .check (.inr o.2) (some r) new moves⟩) <$> opens (.call (.again c i pw))
    | .inl y => against shape c w a pw (some y) kref (some r) new moves
  else against shape c w a pw (some (← own (party (lift (w.blank handle).bytes)))) w.key.1 none none false

/-- The second look at the store. -/
def still (clash : Bool) (old : Bytes ⊕ ℕ) : Way K St SK Unit := do
  let s ← get
  if s.1.get = .fails then throw none
  if clash ∨ (s.1.get = .odd ∧ old ≠ .inl []) then throw (some .conflict)

def swap (a : Bytes) (clash : Bool) (new : Bytes ⊕ ℕ) : Way K St SK Unit := do
  let s ← get
  if s.1.swap = .fails then throw none
  if clash then throw (some .conflict)
  MonadStateOf.set ({ s.1 with stored := true }, { s.2 with
    records := Function.update s.2.records a (some new), past := s.2.past ++ new.getRight?.toList.map (a, ·) })
  if s.1.swap ≠ .works then throw none

def opened (a : Bytes) (new : Option (Option Bytes)) (k : Bytes) (mv : Option (Opened ⊕ ℕ)) : Next St :=
  new.elim (.done k) fun pw => .passed (a, pw, k, mv)

/-- `resume` for a call that the layer runs. -/
def resumeOwn (e : Errand St) (answer : Except Why Bytes) (clash : Bool) : Way K St SK (Next St) :=
  match e.task with
  | .check (.inl p) record new moves => do
    let o ← own (do guarded (verified p moves (← heard answer)))
    let some r := record | throw (some .denied)
    still clash r
    pure (opened e.account new o.secret (if moves then some (.inl o) else none))
  | .set (.inl p) r => do
    swap e.account clash (.inl (← own (do guarded (enrolled p r.secret (← heard answer)))))
    pure (.done r.secret)
  | _ => throw none

/-- `resume` for a call of the raid, whose verdict is `a` if the answer is read. -/
def resumeRaid (e : Errand St) (answer : Except Why Bytes) (a : Except Err Unit) (clash : Bool) : Way K St SK (Next St) := do
  own (do discard (heard answer); reserve)
  match e.task with
  | .check _ record new moves => do
    closed a 1 none
    let some r := record | throw (some .denied)
    still clash r
    let s := (← get).2
    let x := r.elim (fun y => (s.stolen.find? fun z => z.1 = e.account ∧ z.2.1 = y).map (·.2.2)) fun i => s.made[i]?.map (·.secret)
    (fun k => opened e.account new (k.take 32) (if moves then some (.inr (s.opened - 1)) else none)) <$> ask (.look x)
  | .set _ r => do
    closed a 2 (some r)
    swap e.account clash (.inr ((← get).2.made.length - 1))
    pure (.done r.secret)
end Way

def Errand.number (e : Errand St) : Option ℕ := match e.task with | .check p .. | .set p .. => p.getRight?

namespace Ways
variable (tenant : Bytes) (s : Ways K St)

def run (d : Desk) (p : Way K St SK (Way.Next St)) : Acts Loud Loud.Ans K St SK (Out × Ways K St) :=
  (fun o => (some (o.1.map fun | .send e => Seen.send e.msg | .passed n => .passed n.2.2.1 | .done k => .done k,
      o.2.1.written, o.2.1.stored),
    match o.1 with
    | .ok (.send e) => { o.2.2 with jobs := o.2.2.jobs ++ [some e] }
    | .ok (.passed n) => { o.2.2 with renewals := o.2.2.renewals ++ [some n] }
    | _ => o.2.2)) <$> p.run ({ d with written := [], stored := false }, s)

def start (c : Cfg) (d : Desk) (p : Cfg → Web K → Way K St SK (Way.Next St)) : Acts Loud Loud.Ans K St SK (Out × Ways K St) := do
  let c := { c with tenant }
  let .ok w ← Acts.own (c.web s.keys).run | pure (none, s)
  s.run d (p c w)

def holds (kref : Bytes) : Bool := kref ∈ s.bad ∨ kref ∉ s.refs
def add (kref : Bytes) (k : Option K) : Ways K St := { s with keys := s.keys ++ k.toList.map (kref, ·) }
def game (q : Raid.Op) : Acts Loud Loud.Ans K St SK q.Ans := Prod.fst <$> Acts.game (RG := Loud.Ans) (.call q)

def answer (d : Desk) (e : Errand St) (src : Src) (clash : Bool) :
    Acts Loud Loud.Ans K St SK ((Option (Except Why Bytes) × Out) × Ways K St) := do
  let rest (r : Except Why Bytes) (a : Except Err Unit) := s.run d <|
    if e.number = none then Way.resumeOwn e r clash else Way.resumeRaid e r a clash
  match src, e.number.filter fun _ => gives d with
  | .service n, some j => match ← game (.deliver j n) with
    | .error x => Prod.map (some (.error (some x)), ·) id <$> rest (.error (some x)) (.ok ())
    | .ok (resp, a) => Prod.map (some (.ok resp), ·) id <$> rest (.ok resp) a
  | .service n, none => do
    let r := (← game (.send tenant e.msg n)).mapError some
    Prod.map (some r, ·) id <$> rest r (.ok ())
  | .given resp, some j =>
    if resp.length < 2 ^ 23 then do Prod.map (none, ·) id <$> rest (.ok resp) (← game (.reply j resp))
    else Prod.map (none, ·) id <$> rest (.ok resp) (.ok ())
  | .given resp, none => Prod.map (none, ·) id <$> rest (.ok resp) (.ok ())
  | .fails x, _ => Prod.map (none, ·) id <$> rest (.error x) (.ok ())

def sized (l : List Bytes) : Way K St SK Unit := if l.any (2 ^ 20 ≤ ·.length) then throw (some .malformed) else pure ()

open Classical in
noncomputable def step : ∀ q : Op, Ways K St → Acts Loud Loud.Ans K St SK (q.Ans × Ways K St)
  | .key, s => do
    match ← game .key with
    | none => pure (none, s)
    | some (pk, kref) => (fun k => (some (pk, kref), { s.add kref k with refs := s.refs ++ [kref] })) <$> Acts.again pk kref
  | .load pk kref, s => do
    let r ← game (.load pk kref)
    (fun k => (r, s.add kref k)) <$> Acts.again pk kref
  | .corrupt i, s => (·, { s with bad := s.refs[i]?.toList ++ s.bad }) <$> game (.corrupt i)
  | .draw D, s => if ∀ x ∈ D.support, x.length < 2 ^ 20 then (·, { s with drawn := true }) <$> game (.draw D) else pure ((), s)
  | .send t m n, s => (·, s) <$> game (.send t m n)
  | .enrol c d a pw, s => if pw = none ∧ !s.drawn then pure (none, s) else s.start tenant c d fun c w => do
    sized (a :: pw.toList)
    Way.own ready
    if d.get = .fails then throw none
    if (s.records a).isSome then throw (some .conflict) else Way.set shape c w a pw none
  | .check c d a pw, s => if pw = none ∧ !s.drawn then pure (none, s) else s.start tenant c d fun c w => do
    sized (a :: pw.toList); Way.own ready; Way.test shape c w a pw none
  | .change c d a pw new, s => if (pw = none ∨ new = none) ∧ !s.drawn then pure (none, s) else
    s.start tenant c d fun c w => do
      sized (a :: pw.toList ++ new.toList); Way.own ready; Way.test shape c w a pw (some new)
  | .renew c d i, s => s.renewals[i]?.join.elim (pure (none, s)) fun n =>
    start tenant { s with renewals := s.renewals.set i none } c d fun c w => do
      Way.own ready
      n.2.2.2.elim (Way.set shape c w n.1 n.2.1 (some n.2.2.1)) (Way.move shape c w n.1 n.2.2.1)
  | .answer d j src clash, s => s.jobs[j]?.join.elim (pure ((none, none), s)) fun e =>
    if src matches .given _ ∧ ¬(s.holds e.kref ∨ (shape e.kref).any Raid.Channel.lets) then pure ((none, none), s) else
      answer tenant { s with jobs := s.jobs.set j none } d e src clash
  | .steal a, s =>
    match s.records a with
    | some (.inr i) => (fun y => (y, { s with
        stolen := (y.toList.map (a, ·, (s.made[i]?.map (·.secret)).getD [])) ++ s.stolen })) <$> game (.steal i)
    | r => pure (r.bind Sum.getLeft?, s)
  | .plant a y, s => pure ((), { s with records := Function.update s.records a (y.map .inl) })
  | .restore i, s => pure ((), s.past[i]?.elim s fun x => { s with records := Function.update s.records x.1 (some (.inr x.2)) })
end Ways

noncomputable def cast (tenant : Bytes) : Cast Loud Loud.Ans Op Op.Ans where
  ω K St _ := Ways K St
  init := {}
  step := Ways.step shape tenant

/-- The adversary of the raid. -/
noncomputable def thief {Leak} {M : Model Bytes H} (T : Scheme Bytes H Leak) (hard : Stretch → Bytes → Bytes → Bytes)
    {α} (tenant : Bytes) (A : Adv M Leak Op Op.Ans α) : Adv M Leak Raid.Op Raid.Op.Ans α :=
  quiet.adv ((cast shape tenant).adv T hard A)

end Sylvanite.Pw.Yard
