import Sylvanite.Spec.Ind.Holder
import Sylvanite.Spec.Ind.Bridge
import Sylvanite.Gen.Bridge.Holder
/-!
The client of code/bridge/src/holder.rs towards one server, and the ideal client that it realises. A client has any
number of objects on one record, open at the same time. Each call is atomic: read, `begin`, write, `resume`. The caller
in code/sylvanite/src/client.rs, which is not translated, locks only Finalize, the one call that writes. There a Blind
can read the count while the Finalize of another object has raised it, and is refused if that reaches the limit; the
model has no such run. All calls on one object are linked. All clients read one list of references. The record is
secret, written atomically and not rolled back; names of objects and jobs are used once between two `stop`s; the clock
does not go back. Outside the model: time, memory, copies of a process, the transport, and how the application fetches
keys and chooses tags and moments.
-/
open Aeneas Aeneas.Std sylvanite_bridge
namespace Sylvanite.Ind.Shipped
open Final hiding Bytes
open Final.Model Impl Impl.Tok Tok Tok.Engine Holder holder

/-- What becomes of a write: it is reported as durable, or takes effect though reported as failed. -/
structure Write where
  (saved took : Bool)
def Write.wrote (w : Write) : Bool := w.saved || w.took

/-- What the host does: whether it can read the record and has random bytes, and the writes of a call. -/
structure Host where
  (read coins : Bool)
  (first second : Write)

inductive In
  | «open» (v : ℕ) | close (v : ℕ)
  /-- Inputs and clock are replaced by the user's and the device's. -/
  | on (v : ℕ) (c : Call) (e : Host)
  | clock (t : U64)
  /-- The user ends the process: objects, jobs, inputs and outputs are forgotten with their names. The record stays. -/
  | stop
  /-- The user shows the outputs. -/
  | collect (c : U64)

/-- The maker of the list validates a key, or replaces the list. -/
inductive Ask
  | vouch (pk ref : V)
  | publish (list : alloc.vec.Vec V)

/-- The number of writes asked for, and the reply without outputs; `none` is a panic or a call that is not made. -/
abbrev Shown := ℕ × Option (Except Why (List Bytes))
abbrev b (v : V) : Bytes := bytesV v.val
def done : Shown := (0, some (.ok []))
def unmade : Shown := (0, none)

def shown : Reply → Except Why (List Bytes)
  | .Key s => .ok ((okOf s).toList.map b)
  | .Request r => .ok [b r]
  | .Outputs _ | .Done => .ok []
  | .Fail e => .error e

structure Config where
  code : U8
  (limit burst period : U64)
  trusted : Bool

/-- A job: not begun; open in object `v`; accepted, with `α`; or over. -/
inductive Stage (α : Type)
  | fresh | sent (v : ℕ) (ref tag : Bytes) | got (ref tag : Bytes) (out : α) | over

def Stage.forget {α} : Stage α → Stage Unit
  | .fresh => .fresh | .sent v r t => .sent v r t | .got r t _ => .got r t () | .over => .over
def Stage.close {α} (v : ℕ) : Stage α → Stage α | .sent w r t => if w = v then .over else .sent w r t | x => x
/-- A Blind is not made if its job is open in another object, accepted or over. -/
def Barred {α} (job : ℕ → Stage α) (v : ℕ) : Call → Prop
  | .Blind c .. => match job c.val with | .fresh => False | .sent w .. => w ≠ v | _ => True
  | _ => False

/-- What the adversary may read of a client: period, count, input lengths, jobs, and the names of objects in use
(`true` while open). -/
structure Peek where
  (period count : ℕ)
  lens : ℕ → Option (List ℕ)
  job : ℕ → Stage Unit
  names : ℕ → Option Bool

inductive Wire | step (n : ℕ) (i : In) | tell (n : ℕ) (c : U64) (x : alloc.vec.Vec V) | ask (x : Ask) | peek (n : ℕ)
abbrev Wire.Ans : Wire → Type | .step .. => Shown | .tell .. => Unit | .ask _ => Bool | .peek _ => Peek

/-! ### The code -/

/-- The objects by name (`some none` once closed), the record, the inputs and the clock; and notes on the jobs,
where outputs wait. -/
structure Client (K St : Type) where
  obj : ℕ → Option (Option (holder.Holder K St)) := fun _ => none
  record : V := .new _
  inputs : ℕ → Option (alloc.vec.Vec V) := fun _ => none
  clock : U64 := 0#u64
  job : ℕ → Stage (List Bytes) := fun _ => .fresh

/-- The references that the maker of the list has validated, and the list. -/
structure Shared where
  valid : List Bytes := []
  list : alloc.vec.Vec V := .new _

variable {T K St Sk E : Type} (I : sylvanite_core.scheme.Scheme T K St Sk E) (g : Config) (shows : Bool)
  {Q : Type} {R : Q → Type} {M : Model Q R}

/-- The random bytes that Blind asks for. -/
noncomputable def need (h : holder.Holder K St) : Usize := (h.key.bind fun x => val (I.blind_coins x)).getD 0#usize

/-- Performs the writes of a call. Gives their number, the reply, the object and the record. -/
noncomputable def finish : List Write → Turn × holder.Holder K St → V → Option (ℕ × Reply × holder.Holder K St × V)
  | _, (.End r, h), x => some (0, r, h, x)
  | [], _, _ => none
  | w :: ws, (.Save y, h), x => ((val (resume I h w.saved)).bind fun o => finish ws o (if w.wrote then y else x)).map
      fun o => (o.1 + 1, o.2)

noncomputable def run (h : holder.Holder K St) (record : V) (c : Call) (e : Host) :
    Comp Q R (Option (ℕ × Reply × holder.Holder K St × V)) :=
  (fun y => (val (begin I Bridge.once h (if e.read then some record else none) c (if e.coins then some y else none))).bind
    fun o => finish I [e.first, e.second] (o.1, o.2.1) record) <$> Comp.coin (draw (need I h))

def word (r : V) (i : ℕ) : ℕ := Nat.ofDigits 256 ((((b r).drop (8 * i)).take 8).map (·.toNat))

def Client.note (p : Client K St) (v : ℕ) (ref : V) : Call → Reply → ℕ → Stage (List Bytes)
  | .Blind c t .., .Request _ => Function.update p.job c.val (.sent v (b ref) (b t))
  | .Finalize c .., .Outputs y => Function.update p.job c.val (match p.job c.val with
      | .sent _ r t => .got r t (y.val.map (bytesV ·.val)) | x => x)
  | .Blind c .., .Fail .Blind | .Finalize c .., .Fail .Verify | .Cancel c, .Done => Function.update p.job c.val .over
  | _, _ => p.job

open Classical in
noncomputable def step : In → Client K St → Shared → Comp Q R (Shown × Client K St)
  | .open v, p, s => pure <| match p.obj v, val (holder.new I g.code g.limit g.burst g.period g.trusted s.list.deref) with
    | none, some (some h) => (done, { p with obj := Function.update p.obj v (some h) })
    | _, _ => (unmade, p)
  | .close v, p, _ => pure <| if (p.obj v).join.isNone then (unmade, p) else
    (done, { p with obj := Function.update p.obj v (some none), job := fun c => (p.job c).close v })
  | .on v c e, p, _ => match (p.obj v).join with
    | none => pure (unmade, p)
    | some h => if Barred p.job v c then pure (unmade, p) else
      (fun | none => (unmade, p)
           | some (w, r, h', x) => ((w, some (shown r)),
              { p with obj := Function.update p.obj v (some h'), record := x, job := p.note v h.key_ref c r })) <$>
        run I h p.record (match c with
          | .Blind c t .. => .Blind c t ((p.inputs c.val).getD (.new _)) p.clock
          | .Finalize c y _ => .Finalize c y p.clock
          | c => c) e
  | .clock t, p, _ => pure (done, { p with clock := max p.clock t })
  | .stop, p, _ => pure (done, { record := p.record, clock := p.clock })
  | .collect c, p, _ => pure <| match p.job c.val with
    | .got _ _ y => ((0, some (.ok (if shows then y else []))), { p with job := Function.update p.job c.val .over })
    | _ => (unmade, p)

open Classical in
/-- A trusted list holds validated references only. -/
noncomputable def publish (l : alloc.vec.Vec V) (s : Shared) : Bool × Shared :=
  if g.trusted → ∀ r ∈ l.val, b r ∈ s.valid then (true, { s with list := l }) else (false, s)
def vouched (r : V) (s : Shared) (ok : Bool) : Bool × Shared := (ok, if ok then { s with valid := b r :: s.valid } else s)

/-- A record of an earlier period counts nothing. -/
def Client.peek (p : Client K St) : Peek :=
  ⟨p.clock.val / g.period.val, if word p.record 0 < p.clock.val / g.period.val * g.period.val then 0 else word p.record 1,
    fun c => (p.inputs c).map (·.val.map (·.length)), fun c => (p.job c).forget, fun v => (p.obj v).map (·.isSome)⟩

/-- The clients. The hash function is part of `I`. The inputs of a job are given once. -/
noncomputable def real : ∀ q : Wire, (ℕ → Client K St) × Shared → Comp Q R (q.Ans × (ℕ → Client K St) × Shared)
  | .step n i, (p, s) => (fun o => (o.1, Function.update p n o.2, s)) <$> step I g shows i (p n) s
  | .tell n c x, (p, s) => pure ((), if ((p n).inputs c.val).isSome then p else
      Function.update p n { p n with inputs := Function.update (p n).inputs c.val (some x) }, s)
  | .ask (.vouch pk r), (p, s) => pure <| Prod.map id (p, ·) <|
      vouched r s ((val (I.validate g.code pk.deref r.deref)).bind okOf).isSome
  | .ask (.publish l), (p, s) => pure (Prod.map id (p, ·) (publish g l s))
  | .peek n, (p, s) => pure ((p n).peek g, p, s)

/-! ### The ideal client -/

/-- An open object: the number by which the simulator knows it, its key, the period that it has last seen, and how much
it has added to the count since. -/
structure Link where
  no : ℕ
  ref : Bytes
  (era due : ℕ)

structure Ideal where
  inputs : ℕ → Option (List Bytes) := fun _ => none
  job : ℕ → Stage Unit := fun _ => .fresh
  link : ℕ → Option (Option Link) := fun _ => none
  period : ℕ := 0
  /-- The calls of Finalize in this period that raised the count and did not take it back. -/
  count : Fin (g.limit.val + 1) := 0

/-- **All that the simulator sees of a client**, besides the call and the host's faults. Blind and Finalize show whether the limit leaves room and a new period has begun. -/
structure View where
  no : ℕ
  ref : Bytes
  lens : List ℕ := []
  (room new : Bool := false)

variable {g}
def Ideal.see (d : Ideal g) (k : Link) : Call → View
  | .Blind c .. => ⟨k.no, k.ref, ((d.inputs c.val).getD []).map List.length, d.count.val < g.limit.val, k.era < d.period⟩
  | .Finalize .. => ⟨k.no, k.ref, [], d.count.val < g.limit.val, k.era < d.period⟩
  | _ => { no := k.no, ref := k.ref }

/-- The simulator says whether the call goes ahead and whether it succeeds. Only Finalize changes the count. It adds one if
its first write takes effect, unless that write is reported as durable, the response is accepted and the second write
takes effect. An object adds at most `burst` in a period. -/
def Ideal.act (d : Ideal g) (v : ℕ) (k : Link) (e : Host) (goes ok : Bool) (call : Call) : Ideal g :=
  let k' := if e.read && decide (k.era < d.period) then { k with era := d.period, due := 0 } else k
  let set (k : Link) (c : U64) (x : Stage Unit) : Ideal g :=
    { d with link := Function.update d.link v (some k), job := Function.update d.job c.val x }
  match call with
  | .Blind c t .. => set k' c (match d.job c.val, goes with
      | .fresh, true => if ok then .sent v k.ref (b t) else .over
      | x, _ => x)
  | .Finalize c .. => match d.job c.val, h : goes && e.read && decide (d.count.val < g.limit.val) && decide (k'.due < g.burst.val) with
    | .sent w r t, true => if w ≠ v then d else
      let up := (e.first.wrote && !(e.first.saved && ok && e.second.wrote)).toNat
      { set { k' with due := k'.due + up } c (if !e.first.saved then .sent w r t else if ok then .got r t () else .over) with
        count := ⟨d.count + up, by have : up ≤ 1 := Bool.toNat_le _; simp at h; omega⟩ }
    | x, _ => set k' c x
  | .Cancel c => set k c ((d.job c.val).close v)
  | _ => d

def Ideal.peek (d : Ideal g) : Peek :=
  ⟨d.period, d.count, fun c => (d.inputs c).map (·.map List.length), d.job, fun v => (d.link v).map (·.isSome)⟩

abbrev Sim (M : Model Q R) (D Leak α : Type) := M.Adv (Core D) (Core.Ans Leak) α

/-- One simulator for all clients. -/
structure Keeper (M : Model Q R) (D Leak : Type) where
  σ : Type
  init : σ
  call : Call → Host → View → σ → Sim M D Leak (Shown × (Bool × Bool) × σ)
  ask : Ask → σ → Sim M D Leak (Bool × σ)

variable {D Leak : Type} (one : D) (Y : Keeper M D Leak)

open Classical in
/-- The ideal clients, the key to use, and the number of objects opened. The simulator hears of calls on open objects
and of the list only. Outputs are the values of the function of the key; `one` is no deviation. -/
noncomputable def Ideal.world : ∀ q : Wire, (ℕ → Ideal g) × (Option Bytes × ℕ) × Y.σ →
    Sim M D Leak (q.Ans × (ℕ → Ideal g) × (Option Bytes × ℕ) × Y.σ)
  | .step n i, (d, z, s) => let x := d n; let same := pure (unmade, d, z, s); match i with
    | .open v => match x.link v, z.1 with
      | none, some r => pure (done, Function.update d n
          { x with link := Function.update x.link v (some (some ⟨z.2, r, x.period, 0⟩)) }, (z.1, z.2 + 1), s)
      | _, _ => same
    | .close v => if (x.link v).join.isNone then same else pure (done, Function.update d n
        { x with link := Function.update x.link v (some none), job := fun c => (x.job c).close v }, z, s)
    | .on v c e => match (x.link v).join with
      | none => same
      | some k => if Barred x.job v c then same else (fun o => (o.1, Function.update d n
          (x.act v k e o.2.1.1 o.2.1.2 c), z, o.2.2)) <$> Y.call c e (x.see k c) s
    | .clock t => pure (done, if t.val / g.period.val ≤ x.period then d else
        Function.update d n { x with period := t.val / g.period.val, count := 0 }, z, s)
    | .stop => pure (done, Function.update d n { period := x.period, count := x.count }, z, s)
    | .collect c => match x.job c.val with
      | .got r t _ => (fun y => ((0, some (.ok y)),
          Function.update d n { x with job := Function.update x.job c.val .over }, z, s)) <$>
          (if shows then (x.inputs c.val).getD [] else []).mapM fun y => call (RG := Core.Ans Leak) (.value r t one y)
      | _ => same
  | .tell n c x, (d, z, s) => pure ((), if ((d n).inputs c.val).isSome then d else
      Function.update d n { d n with inputs := Function.update (d n).inputs c.val (some (x.val.map b)) }, z, s)
  | .ask x, (d, z, s) => (fun o => (o.1, d, (match x, o.1 with
      | .publish l, true => l.val.head?.map b | _, _ => z.1, z.2), o.2)) <$> Y.ask x s
  | .peek n, (d, z, s) => pure ((d n).peek, d, z, s)

noncomputable def Ideal.play {α} (g : Config) (A : M.Adv Wire Wire.Ans α) : Sim M D Leak α :=
  Prod.fst <$> wrap (Ideal.world (g := g) shows one Y) A (fun _ => {}, (none, 0), Y.init)

/-! ### The simulator -/

structure Seat where
  loaded : Bool := false
  spent : ℕ := 0
  phase : ℕ → Phase Unit := fun _ => .fresh

structure Seats where
  shared : Shared := {}
  starts : ℕ := 0
  seat : ℕ → Seat := fun _ => {}

def Fits (sh : sylvanite_core.scheme.Shape) (lens : List ℕ) (tag : V) : Prop :=
  lens.length = sh.outputs.val ∧ (sh.tagged ∨ tag.length = 0) ∧ tag.length < 65535 ∧ ∀ n ∈ lens, n < 65535

variable (g) (sh : sylvanite_core.scheme.Shape) (short : Bytes → Comp Q R (Option Bytes))

open Classical in
/-- The calls of the OPRF are the steps of Spec/Ind/Holder.lean. -/
noncomputable def serve (c : Call) (e : Host) (l : View) (x : Seat) (j : ℕ) :
    Sim M D Leak (Shown × (Bool × Bool) × Seat × ℕ) :=
  let same (x : Seat) r : Sim M D Leak (Shown × (Bool × Bool) × Seat × ℕ) := pure ((0, some r), (false, false), x, j)
  let key i (y : Comp Q R (List Bytes)) : Sim M D Leak (Shown × (Bool × Bool) × Seat × ℕ) :=
    if x.loaded then same x (.ok []) else do
    let o ← Holder.simKey (Leak := Leak) i (true, false) j
    if o.2.1.2 then (fun y => ((0, some (.ok y)), (false, false), { x with loaded := true }, j)) <$> alone (hon y)
    else same x (.error .Key)
  match c with
  | .Validate pk => key (.validate (b pk) l.ref false) (if g.trusted then Option.toList <$> short (b pk) else pure [])
  | .Load k => if !g.trusted then same x (.error .Unknown) else key (.load (b k) l.ref) (pure [])
  | .Blind c t .. => if !e.read then same x (.error .Store) else
      let x := if l.new then { x with spent := 0 } else x
      if ¬ Fits sh l.lens t then same x (.error .Input)
      else if !x.loaded || (x.phase c.val).isSent then same x (.error .Unknown)
      else if !l.room ∨ g.burst.val ≤ x.spent ∨ 64 ≤ {c | (x.phase c).isSent}.ncard then same x (.error .Limit) else
      (fun o => ((0, some (o.1.2.elim (.error .Blind) .ok)), (true, o.1.2.isSome),
        { x with phase := Function.update x.phase c.val o.2.1.1 }, o.2.2)) <$>
        Holder.simJob (Leak := Leak) (.blind c.val l.ref (b t) (if e.coins then none else some false)) ⟨l.lens, true, .fresh, true⟩ j
  | .Finalize c y _ => if !e.read then same x (.error .Store) else
      let x := if l.new then { x with spent := 0 } else x
      if !(x.phase c.val).isSent then same x (.error .Unknown)
      else if !l.room ∨ g.burst.val ≤ x.spent then same x (.error .Limit)
      else if !e.first.saved then pure ((1, some (.error .Store)), (true, false), { x with spent := x.spent + 1 }, j) else
      (fun o => ((if o.1.2.isSome then 2 else 1, some (o.1.2.elim (.error .Verify) .ok)), (true, o.1.2.isSome),
        { x with phase := Function.update x.phase c.val .over
                 spent := if o.1.2.isSome && e.second.saved then x.spent else x.spent + 1 }, j)) <$>
        Holder.simJob (Leak := Leak) (.finalize c.val (b y) false) ⟨[], true, x.phase c.val, true⟩ j
  | .Cancel c => if !(x.phase c.val).isSent then same x (.error .Unknown) else
      pure ((0, some (.ok [])), (true, true), { x with phase := Function.update x.phase c.val .over }, j)

noncomputable def keeper : Keeper M D Leak where
  σ := Seats
  init := {}
  call c e l s := (fun o => (o.1, o.2.1, { s with seat := Function.update s.seat l.no o.2.2.1, starts := o.2.2.2 })) <$>
    serve g sh short c e l (s.seat l.no) s.starts
  ask
    | .vouch pk r, s => (fun o => Prod.map id ({ s with shared := · }) (vouched r s.shared (o.2 = some (b r)))) <$>
        call (RG := Core.Ans Leak) (.load (.full (b pk) (b r)))
    | .publish l, s => pure (Prod.map id ({ s with shared := · }) (publish g l s.shared))

end Sylvanite.Ind.Shipped
