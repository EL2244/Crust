import Pingo.Powers.Statement.Pool
import Common.Tools.Law

/-! # The engine for the powers: the games of Theorem P

The *environment* is any program that makes the calls of `Call`. It plays the corrupt holders and the coordinator, and it
stands for all other steps of the design. In `real`, honest holders run the engine. In `ideal`, the functionality `F_pow`
gives the powers, and the simulator makes the messages of honest holders from the known streams.

**The premises as the model.** They are those of proofs/pingo-coin.md, as section 5 of proofs/pingo-helpers-ahead.md takes them.
* (E1), (E3) The environment names the streams of all groups with a corrupt member, as any table, once and before an honest
  holder first draws bytes (`Call.fix`). It may call the oracles before. All honest holders read the one table.
* (E2) The streams of hidden groups are uniform words, drawn at the start, and only honest code reads them. The step from seeds
  to such streams, with the chance of a guessed seed, belongs to the design's Game 2 and is no part of the bound.
* (E4) The bytes of step 1 are uniform. Bytes that repeat at a holder open no second run. A holder of the protocol keeps no
  record of its bytes, so `real` is the protocol only up to a repeat, and a repeat at all honest holders shows `λ` and the coins.
  The design's Game 1 pays for it, with about `N²/2²⁵⁷`, and this term is no part of the bound.
* (E5) The hash that gives names and the chain are random oracles with classical calls. `Q` bounds the calls of the environment
  that can lead to a call of the hash, those of honest code included. Each leads to one at most, and an environment can leave
  out those that lead to none. `N` bounds the draws of bytes.

The environment gets the pieces of `λ` and of each `z` under a name once an honest holder has passed on it (`Call.pieces`), the
points of a holder that has passed (`Call.result`), and, once the streams are named, the pieces of `λ` under each input that
names no pool of this form (`Call.plain`). A reply out of turn leaves the run alive, and the layout may be chosen after the bytes
of step 1, which gives the environment more than the protocol does. `Realizes` compares results. `Hides` compares them together
with all hidden pieces of `λ` and the coins, so it also sees pools that nobody passes. The simulator never reads these pieces,
and the functionality reads them at a pass and for the two calls above. That the simulator adds no abort follows from
`Realizes` with the claim that an honest run passes.

**What the functionality allows.** The adversary may drop a pool, or let only some holders pass, and a lie ends in a failure that
names no cheater. With fewer than `f` corrupt holders in a pool it names the points of the honest holders in `U*`. After a first
pass the environment, which holds the later steps of honest holders, has all of `λ` and the coins of the pool.

**Free in the model.** Each label, group, round, series and target has a position of its own, so encodings and most rules of
Table 4 hold by type. So do the tests that a pool has `T` distinct holders and at most `2¹⁶` series, on which the term `N 2⁻²²⁴`
rests, and `parse` tells the forms of names apart with no error. The call that names the known streams, and the simulator's
reads of them, are not counted.

**Not covered.** The step that puts the functionality into the game of the whole protocol, beside the engine for the coins.
The sentence on the work of the simulator: it draws a table of streams of its own and whole messages, of which a program would
draw the positions that it reads, and it forms the named values at each pass. That no bare point shows, that no honest
holder sends after a first pass, and that all who pass on a name hold points of the same polynomials (true only off a collision
of names), have no claim. That the ideal world shows nothing of the hidden pieces of a pool before a pass, off such a collision, is read from the
functionality, and `Witness/Unseen` proves it for environments that give no reply to Verdict and read no points or pieces. The form by doubling, streams from a block cipher, timing, adaptive
corruption, quantum calls and copied state. -/
noncomputable section
namespace Pingo.Powers
open Common Finset Function Classical
open scoped ENNReal

namespace Setting
variable (G : Setting)

/-! ## The oracles -/

/-- Calls of the hash under the label of names and under power-chain. -/
inductive Hash
  | name (x : G.Name)
  | chain (r : ℕ) (g : G.Dg) (e : G.Str)

/-- A name, or a digest with words for the weights. -/
@[reducible] def Hash.Ans : G.Hash → Type
  | .name _ => G.Dg
  | .chain .. => G.Dg × G.Coins

/-- The answers are uniform. -/
def Hash.law : (z : G.Hash) → PMF (Hash.Ans G z)
  | .name _ => (unif G.Dg : PMF G.Dg)
  | .chain .. => (unif (G.Dg × G.Coins) : PMF (G.Dg × G.Coins))

/-- The random oracles. -/
def oracle : Env G.Hash (Hash.Ans G) := Env.random (Hash.law G)

/-! ## The calls of the environment -/

/-- What a holder sends: nothing, the message of a round, or its messages of Verdict by target, with zero at its own place. -/
inductive Out
  | stop
  | round (m : G.Msg)
  | verdict (m : Fin G.T → G.F)

/-- The calls of the environment. A run is named by its holder `i` and its bytes `ν`. -/
inductive Call
  /-- A call of the hash. -/
  | hash (z : G.Hash)
  /-- Names the streams of the groups with a corrupt member. -/
  | fix (known : G.Table)
  /-- An honest holder draws the bytes of step 1. -/
  | draw (i : G.Party)
  /-- The holder gets the layout and the list, forms the name, and starts the engine on it. -/
  | start (i : G.Party) (ν : G.Nonce) (x : G.Name)
  /-- The reply to a round. -/
  | reply (i : G.Party) (ν : G.Nonce) (e : G.Str)
  /-- The reply to Verdict. -/
  | verdict (i : G.Party) (ν : G.Nonce) (y : G.F)
  /-- The points of a run that has passed. -/
  | result (i : G.Party) (ν : G.Nonce)
  /-- The pieces of `λ` and of the coins of a group under a name. -/
  | pieces (A : G.Group) (pid : G.Dg)
  /-- The piece of `λ` of a group under the name of an input of another form. -/
  | plain (A : G.Group) (x : G.Name)

/-- The answers. -/
@[reducible] def Call.Ans : G.Call → Type
  | .hash z => Hash.Ans G z
  | .fix _ => Unit
  | .draw _ => Option G.Nonce
  | .start .. => Option (G.Dg × G.Out)
  | .reply .. => G.Out
  | .verdict .. => Unit
  | .result .. => Option G.Output
  | .pieces .. => Option (G.Place → G.F)
  | .plain .. => Option G.F

variable {G}

/-- The calls that can lead to a call of the hash. -/
def Call.hashes : G.Call → Bool
  | .hash _ | .start .. | .reply .. | .plain .. => true
  | _ => false

/-- The draws of bytes. -/
def Call.draws : G.Call → Bool
  | .draw _ => true
  | _ => false

/-- The test of step 1: the input names a pool of this form, and its list holds the holder's bytes at the holder's place. -/
def opens (i : G.Party) (ν : G.Nonce) (x : G.Name) : Option (G.Lay × Fin G.T) :=
  (G.parse x).bind fun y => if h : ∃ j, y.1.S j = i ∧ y.2 j = ν then some (y.1, h.choose) else none

/-- The step of a holder on a reply, by any program `ask` for the hash. It stops at a string that it cannot read, and else it
makes one call of the chain. -/
def advance {Q : Type} {R : Q → Type} (ask : (z : G.Hash) → Prog Q R (Hash.Ans G z)) (L : G.Lay) (v : G.View) (e : G.Str) :
    Prog Q R (Option G.View) :=
  match G.read L (v.len + 1) e with
  | none => pure none
  | some m => do
    let a : G.Dg × G.Coins ← ask (.chain (v.len + 1) v.now e)
    pure (some (v.snoc (keep L (v.len + 1) m) a.2 a.1))

/-! ## The real engine -/

variable (G) in
/-- The state of a run. A live run holds the layout, the place of its holder and the view. It has sent the round after its
view, or Verdict if the view holds 31 replies. -/
inductive Run
  | unused
  | drawn
  | stopped
  | live (L : G.Lay) (j : Fin G.T) (v : G.View)
  | passed (pid : G.Dg) (out : G.Output)

variable (G) in
/-- The runs of all holders. -/
abbrev Runs := G.Party → G.Nonce → G.Run

/-- The runs with a new state for one run. -/
def Runs.set (s : G.Runs) (i : G.Party) (ν : G.Nonce) (r : G.Run) : G.Runs :=
  fun i' ν' => if i' = i ∧ ν' = ν then r else s i' ν'

/-- An honest holder has passed on the name. -/
def Runs.Passed (s : G.Runs) (pid : G.Dg) : Prop := ∃ i ν out, s i ν = .passed pid out

/-- The output of a run. -/
def Run.output : G.Run → Option G.Output
  | .passed _ out => some out
  | _ => none

/-- The draw of step 1, once the streams are fixed. Bytes that the holder has drawn before open no run. -/
def Runs.draw {Q : Type} {R : Q → Type} (s : G.Runs) (fixed : Prop) (i : G.Party) : Prog Q R (Option G.Nonce × G.Runs) :=
  if i ∉ G.corrupt ∧ fixed then
    (fun ν => (some ν, if s i ν = .unused then s.set i ν .drawn else s)) <$> sample (unif G.Nonce)
  else pure (none, s)

variable (G) in
/-- The pieces of `λ` and of the coins, by name, secret and group. -/
abbrev Secrets := G.Dg × G.Place → G.Group → G.F

/-- These pieces in a table of streams. -/
def Table.secrets (t : G.Table) : G.Secrets := fun x => t (.secret x.1 x.2)

/-- The piece of `λ` under the name of `x`, if the streams are fixed and `x` names no pool of this form. -/
def readPlain (σ : G.Secrets) (fixed : Prop) (A : G.Group) (x : G.Name) : Prog G.Hash (Hash.Ans G) (Option G.F) :=
  (fun pid : G.Dg => if fixed ∧ G.parse x = none then some (σ (pid, none) A) else none) <$> call (Hash.name x)

/-- What the holder at place `j` sends on the view `v`. -/
def send (L : G.Lay) (j : Fin G.T) (v : G.View) (t : G.Table) : G.Out :=
  if v.len < 31 then .round (message L v t j) else .verdict fun w => if w = j then 0 else toward L v t w j

variable (G) in
/-- The state of the honest holders. -/
structure Real where
  hid : G.Table
  known : Option G.Table
  runs : G.Runs

/-- The streams that honest holders read. -/
def Real.table (s : G.Real) : G.Table := mix s.hid (s.known.getD s.hid)

/-- The honest holders, as a program for each call that may call the hash. -/
def engine : (c : G.Call) → G.Real → Prog G.Hash (Hash.Ans G) (Call.Ans G c × G.Real)
  | .hash z, s => (·, s) <$> call z
  | .fix k, s => pure ((), { s with known := some (s.known.getD k) })
  | .draw i, s => (fun r => (r.1, { s with runs := r.2 })) <$> s.runs.draw s.known.isSome i
  | .start i ν x, s =>
    if s.runs i ν = .drawn then
      match opens i ν x with
      | none => pure (none, { s with runs := s.runs.set i ν .stopped })
      | some (L, j) => do
        let pid : G.Dg ← call (Hash.name x)
        pure (some (pid, send L j ⟨pid, []⟩ s.table), { s with runs := s.runs.set i ν (.live L j ⟨pid, []⟩) })
    else pure (none, s)
  | .reply i ν e, s =>
    match s.runs i ν with
    | .live L j v =>
      if v.len < 31 then do
        match ← advance call L v e with
        | none => pure (.stop, { s with runs := s.runs.set i ν .stopped })
        | some v' => pure (send L j v' s.table, { s with runs := s.runs.set i ν (.live L j v') })
      else pure (.stop, s)
    | _ => pure (.stop, s)
  | .verdict i ν y, s =>
    match s.runs i ν with
    | .live L j v =>
      if v.len < 31 then pure ((), s) else
        let r : G.Run :=
          if y + toward L v s.table j j = 0 then .passed v.pid (powers L v.seen (points L j s.table v.pid)) else .stopped
        pure ((), { s with runs := s.runs.set i ν r })
    | _ => pure ((), s)
  | .result i ν, s => pure ((s.runs i ν).output, s)
  | .pieces A pid, s => pure (if s.runs.Passed pid then some fun p => s.table.secrets (pid, p) A else none, s)
  | .plain A x, s => (·, s) <$> readPlain s.table.secrets s.known.isSome A x

variable (G) in
/-- The real world: streams of uniform words for the hidden groups, the honest holders, and the random oracles. -/
def real : Env G.Call (Call.Ans G) where
  σ := G.Real × G.oracle.σ
  start := G.streams.bind fun t => G.oracle.start.map fun T => (⟨t, none, fun _ _ => .unused⟩, T)
  answer := under G.oracle.answer engine

/-! ## The functionality -/

variable (G) in
/-- Values by place, series and `u`. The functionality reads them at the places of `U*`. -/
abbrev Named := Fin G.T → G.Output

variable (G) in
/-- The calls on the side of the functionality. `start` and `judge` are the adversary's, and the others are as in `Call`. -/
inductive FCall
  | hash (z : G.Hash)
  /-- Names the pieces of the groups with a corrupt member. -/
  | fix (known : G.Secrets)
  | draw (i : G.Party)
  /-- The holder forms the name as in step 1 and starts the functionality on it. -/
  | start (i : G.Party) (ν : G.Nonce) (x : G.Name)
  /-- *Pass* with named values, or *fail*. -/
  | judge (i : G.Party) (ν : G.Nonce) (y : Option G.Named)
  | result (i : G.Party) (ν : G.Nonce)
  | pieces (A : G.Group) (pid : G.Dg)
  | plain (A : G.Group) (x : G.Name)

variable (G) in
/-- The answers. At a start the adversary learns the name. -/
@[reducible] def FCall.Ans : G.FCall → Type
  | .hash z => Hash.Ans G z
  | .fix _ => Unit
  | .draw _ => Option G.Nonce
  | .start .. => Option G.Dg
  | .judge .. => Unit
  | .result .. => Option G.Output
  | .pieces .. => Option (G.Place → G.F)
  | .plain .. => Option G.F

/-- The point of `j` on the polynomial of degree `f` with the value `y₀` at 0 and the values `y` at the places of `U*`. -/
def through (L : G.Lay) (y₀ : G.F) (y : Fin G.T → G.F) (j : Fin G.T) : G.F :=
  (Lagrange.interpolate (insertNone (star L)) (·.elim 0 G.place.x) (·.elim y₀ y)).eval (G.place.x j)

/-- The points `μ_u(j)` that the functionality gives: `λ z^u` at 0, from the pieces `σ` under the name, and the named values. -/
def issued (L : G.Lay) (σ : G.Secrets) (pid : G.Dg) (y : G.Named) (j : Fin G.T) : G.Output := fun a u =>
  let x : G.Place → G.F := fun p => value fun U : Sets G.T G.f => σ (pid, p) (group L U)
  if a ∈ L.series then through L (x none * x (some a) ^ (u.val + 1)) (y · a u) j else 0

variable (G) in
/-- The record of a pool: its layout, the holders that have started on it, and the values named at the first pass. -/
structure Pool where
  lay : G.Lay
  started : Finset G.Party
  named : Option G.Named

variable (G) in
/-- The state of the functionality. A run that has started is `live` with a view that holds its name alone. -/
structure Func where
  hid : G.Secrets
  known : Option G.Secrets
  runs : G.Runs
  pools : G.Dg → Option G.Pool

/-- The pieces that the functionality reads. -/
def Func.secrets (s : G.Func) : G.Secrets := mix s.hid (s.known.getD s.hid)

/-- `F_pow` with step 1 of honest holders. A holder can pass only if all honest holders of the pool have started. -/
def functionality : (c : G.FCall) → G.Func → Prog G.Hash (Hash.Ans G) (FCall.Ans G c × G.Func)
  | .hash z, s => (·, s) <$> call z
  | .fix k, s => pure ((), { s with known := some (s.known.getD k) })
  | .draw i, s => (fun r => (r.1, { s with runs := r.2 })) <$> s.runs.draw s.known.isSome i
  | .start i ν x, s =>
    if s.runs i ν = .drawn then
      match opens i ν x with
      | none => pure (none, { s with runs := s.runs.set i ν .stopped })
      | some (L, j) => do
        let pid : G.Dg ← call (Hash.name x)
        let P : G.Pool := (s.pools pid).getD ⟨L, ∅, none⟩
        pure (some pid, { s with
          runs := s.runs.set i ν (.live L j ⟨pid, []⟩)
          pools := update s.pools pid (some { P with started := insert i P.started }) })
    else pure (none, s)
  | .judge i ν y, s =>
    match s.runs i ν with
    | .live _ j v =>
      match s.pools v.pid, y with
      | some P, some y =>
        if ∀ l, Honest P.lay l → P.lay.S l ∈ P.started then pure ((), { s with
          runs := s.runs.set i ν (.passed v.pid (issued P.lay s.secrets v.pid (P.named.getD y) j))
          pools := update s.pools v.pid (some { P with named := some (P.named.getD y) }) })
        else pure ((), { s with runs := s.runs.set i ν .stopped })
      | _, _ => pure ((), { s with runs := s.runs.set i ν .stopped })
    | _ => pure ((), s)
  | .result i ν, s => pure ((s.runs i ν).output, s)
  | .pieces A pid, s => pure (if s.runs.Passed pid then some fun p => s.secrets (pid, p) A else none, s)
  | .plain A x, s => (·, s) <$> readPlain s.secrets s.known.isSome A x

variable (G) in
/-- The functionality over the random oracles, with the hidden pieces read from streams of uniform words. -/
def func : Env G.FCall (FCall.Ans G) where
  σ := G.Func × G.oracle.σ
  start := G.streams.bind fun t => G.oracle.start.map fun T => (⟨t.secrets, none, fun _ _ => .unused, fun _ => none⟩, T)
  answer := under G.oracle.answer functionality

/-! ## The simulator -/

variable (G) in
/-- What the simulator keeps of the messages: by round, digest and place the messages of rounds, by round and digest the
sums `τ` that it drew, and by digest and place the messages of Verdict. -/
structure Log where
  sent : ℕ → G.Dg → Fin G.T → Option G.Msg
  drawn : ℕ → G.Dg → Option G.Msg
  told : G.Dg → Fin G.T → Option (Fin G.T → G.F)

/-- All honest holders but the one at place `j` have an entry. -/
def Others {β : Type} (L : G.Lay) (j : Fin G.T) (s : Fin G.T → Option β) : Prop := ∀ l, Honest L l → l ≠ j → (s l).isSome

/-- The sum of the entries of the honest holders other than `j`. -/
def others {β : Type} [AddCommMonoid β] (L : G.Lay) (j : Fin G.T) (s : Fin G.T → Option β) : β :=
  ∑ l with Honest L l ∧ l ≠ j, (s l).getD 0

/-- All replies of the view equal the sums that the simulator drew. -/
def Log.Agrees (s : G.Log) (v : G.View) : Prop :=
  ∀ r, 1 ≤ r → r ≤ v.len → s.drawn r (v.digest (r - 1)) = some (reply v.seen r)

/-- The log after the message `m` of a round. -/
def Log.note (s : G.Log) (v : G.View) (j : Fin G.T) (m : G.Msg) : G.Log :=
  { s with sent := fun r g l => if r = v.len + 1 ∧ g = v.now ∧ l = j then some m else s.sent r g l }

/-- The log after the sum `τ` is drawn. -/
def Log.fix (s : G.Log) (v : G.View) (τ : G.Msg) : G.Log :=
  { s with drawn := fun r g => if r = v.len + 1 ∧ g = v.now then some τ else s.drawn r g }

/-- The log after the messages `m` of Verdict. -/
def Log.tell (s : G.Log) (v : G.View) (j : Fin G.T) (m : Fin G.T → G.F) : G.Log :=
  { s with told := fun g l => if g = v.now ∧ l = j then some m else s.told g l }

/-- The message of a round, given the sum `τ` for the case that it completes the round and a uniform message `u`. A message that
completes its round makes the honest messages sum to `τ + κ`, and any other is uniform. -/
def Log.round (s : G.Log) (known : G.Table) (L : G.Lay) (j : Fin G.T) (v : G.View) (τ u : G.Msg) : G.Out × G.Log :=
  if Others L j (s.sent (v.len + 1) v.now) then
    let m := τ + kappa L v known - others L j (s.sent (v.len + 1) v.now)
    (.round m, (s.note v j m).fix v τ)
  else (.round (keep L (v.len + 1) u), s.note v j (keep L (v.len + 1) u))

/-- The messages of Verdict, given uniform values `u`. Toward a corrupt target, a message that completes Verdict makes the sum
`κ^w` if all replies equal the drawn sums. All other messages are uniform. -/
def Log.verdict (s : G.Log) (known : G.Table) (L : G.Lay) (j : Fin G.T) (v : G.View) (u : Fin G.T → G.F) : G.Out × G.Log :=
  let m : Fin G.T → G.F := fun w =>
    if w = j then 0
    else if ¬ Honest L w ∧ Others L j (s.told v.now) ∧ s.Agrees v then kappaTo L v known w - others L j (s.told v.now) w
    else u w
  (.verdict m, s.tell v j m)

/-- What the simulator sends for the holder at place `j` on the view `v`. Each true reply is drawn uniformly. -/
def Log.send (s : G.Log) (known : G.Table) (L : G.Lay) (j : Fin G.T) (v : G.View) : PMF (G.Out × G.Log) :=
  if v.len < 31 then (unif G.Msg).map fun u => s.round known L j v (keep L (v.len + 1) u) u
  else (unif (Fin G.T → G.F)).map (s.verdict known L j v)

/-- The holder may pass, and `y` cancels its own term: Verdict is complete on its digest, all replies equal the drawn sums, and
`y` is the sum of the other honest messages toward it less `κ^j`. -/
def Log.Passes (s : G.Log) (known : G.Table) (L : G.Lay) (j : Fin G.T) (v : G.View) (y : G.F) : Prop :=
  Others L j (s.told v.now) ∧ s.Agrees v ∧ y = others L j (s.told v.now) j - kappaTo L v known j

/-- The values `e + m(l)` at the places of `U*`, for the streams `t`. -/
def named (L : G.Lay) (v : G.View) (t : G.Table) : G.Named :=
  fun l => if l ∈ star L then powers L v.seen (points L l t v.pid) else 0

variable (G) in
/-- The state of the simulator: streams of its own for the masks of hidden sets, the known streams, the views of honest
holders, and the log. -/
structure Sim where
  own : G.Table
  known : Option G.Table
  runs : G.Runs
  log : G.Log

/-- The known streams. No run is live before they are named. -/
def Sim.table (s : G.Sim) : G.Table := s.known.getD 0

/-- The simulator, as a program for each call of the environment that calls the side of the functionality. -/
def simulator : (c : G.Call) → G.Sim → Prog G.FCall (FCall.Ans G) (Call.Ans G c × G.Sim)
  | .hash z, s => (·, s) <$> call (FCall.hash z)
  | .fix k, s => (fun _ => ((), { s with known := some (s.known.getD k) })) <$> call (FCall.fix k.secrets)
  | .draw i, s => (·, s) <$> call (FCall.draw i)
  | .result i ν, s => (·, s) <$> call (FCall.result i ν)
  | .pieces A pid, s => (·, s) <$> call (FCall.pieces A pid)
  | .plain A x, s => (·, s) <$> call (FCall.plain A x)
  | .start i ν x, s => do
    let a : Option G.Dg ← call (FCall.start i ν x)
    match a, opens i ν x with
    | some pid, some (L, j) =>
      let o ← sample (s.log.send s.table L j ⟨pid, []⟩)
      pure (some (pid, o.1), { s with runs := s.runs.set i ν (.live L j ⟨pid, []⟩), log := o.2 })
    | _, _ => pure (none, s)
  | .reply i ν e, s =>
    match s.runs i ν with
    | .live L j v =>
      if v.len < 31 then do
        match ← advance (fun z => call (FCall.hash z)) L v e with
        | none => pure (.stop, { s with runs := s.runs.set i ν .stopped })
        | some v' =>
          let o ← sample (s.log.send s.table L j v')
          pure (o.1, { s with runs := s.runs.set i ν (.live L j v'), log := o.2 })
      else pure (.stop, s)
    | _ => pure (.stop, s)
  | .verdict i ν y, s =>
    match s.runs i ν with
    | .live L j v =>
      if v.len < 31 then pure ((), s) else
        (fun _ => ((), { s with runs := s.runs.set i ν .stopped })) <$> call (FCall.judge i ν
          (if s.log.Passes s.table L j v y then some (named L v (mix s.own s.table)) else none))
    | _ => pure ((), s)

variable (G) in
/-- The ideal world: the simulator, with streams of its own, over the functionality. -/
def ideal : Env G.Call (Call.Ans G) where
  σ := G.Sim × G.func.σ
  start := G.streams.bind fun own => G.func.start.map fun φ =>
    (⟨own, none, fun _ _ => .unused, ⟨fun _ _ _ => none, fun _ _ => none, fun _ _ => none⟩⟩, φ)
  answer := under G.func.answer simulator

end Setting
open Setting

/-- `ε_pow` for `Q` calls of the hash and `N` runs of step 1. Repeated bytes and guessed seeds are not counted. -/
def bound (Q N : ℕ) : ℝ := Q / 2 ^ 254 + N / 2 ^ 224 + Q * N ^ 2 / 2 ^ 512 + Q ^ 2 / 2 ^ 512

/-- The two worlds lie within `ε_pow` for every environment with counted calls. -/
def Setting.Close (G : Setting) : Prop :=
  ∀ (α : Type) (A : Prog G.Call (Call.Ans G) α) (Q N : ℕ), A.Calls Call.hashes Q → A.Calls Call.draws N →
    statDist (G.real.law A) (G.ideal.law A) ≤ bound Q N

/-- **Theorem P.** -/
def Realizes : Prop := ∀ G : Setting, G.Ok → G.Printed → G.Close

/-- The result of a program, together with a value `f` of the first state of the world. -/
def beside {Q α β : Type} {R : Q → Type} (E : Env Q R) (f : E.σ → β) (A : Prog Q R α) : PMF (α × β) :=
  E.start.bind fun s => (lawWith E.answer A s).map fun r => (r.1, f s)

/-- **Nothing more shows of `λ` and the coins,** also in runs that nobody passes. The result together with all hidden pieces of `λ`
and the coins has distributions within `ε_pow` in the two worlds. -/
def Hides : Prop := ∀ G : Setting, G.Ok → G.Printed →
  ∀ (α : Type) (A : Prog G.Call (Call.Ans G) α) (Q N : ℕ), A.Calls Call.hashes Q → A.Calls Call.draws N →
    statDist (beside G.real (·.1.hid.secrets) A) (beside G.ideal (·.2.1.hid) A) ≤ bound Q N

/-- **The simulator stands aside.** It hands calls of the hash, draws of bytes and all reads of points and pieces on unchanged
and keeps its state. It hands a start on as its only call, and the known pieces likewise. On a reply it makes at most one
call, of the hash, and on the reply to Verdict at most one, *pass* or *fail* for the run that gets it. So it sets no value of
the hash and does not rewind. -/
def Forwards : Prop := ∀ (G : Setting) (s : G.Sim),
  (∀ z, simulator (.hash z) s = (·, s) <$> call (FCall.hash z)) ∧
  (∀ i, simulator (.draw i) s = (·, s) <$> call (FCall.draw i)) ∧
  (∀ i ν, simulator (.result i ν) s = (·, s) <$> call (FCall.result i ν)) ∧
  (∀ A pid, simulator (.pieces A pid) s = (·, s) <$> call (FCall.pieces A pid)) ∧
  (∀ A x, simulator (.plain A x) s = (·, s) <$> call (FCall.plain A x)) ∧
  (∀ i ν x, ∃ k : _ → Prog G.FCall (FCall.Ans G) (Call.Ans G (.start i ν x) × G.Sim),
    simulator (.start i ν x) s = call (FCall.start i ν x) >>= k ∧ ∀ a, (k a).Calls (fun _ => true) 0) ∧
  (∀ k, ∃ s', simulator (.fix k) s = (fun _ => ((), s')) <$> call (FCall.fix k.secrets)) ∧
  (∀ i ν e, (simulator (.reply i ν e) s).Calls (fun _ => true) 1 ∧
    (simulator (.reply i ν e) s).Calls (fun | .hash _ => false | _ => true) 0) ∧
  ∀ i ν y, (simulator (.verdict i ν y) s).Calls (fun _ => true) 1 ∧
    (simulator (.verdict i ν y) s).Calls (fun | .judge i' ν' _ => decide (¬ (i' = i ∧ ν' = ν)) | _ => true) 0

/-- **The figure.** With at most `2⁶⁴` runs the bound is at most `Q 2^{-253.9} + Q² 2⁻⁵¹² + 2⁻¹⁶⁰`. Repeated bytes come on top. At
`N = 2⁶⁴` they cost about `2⁻¹²⁹`, more than this bound for `Q` up to `2¹²⁴`. Guessed seeds are not counted. A game that allows more
runs needs `bound` itself. -/
def Figure : Prop := ∀ Q N : ℕ, N ≤ 2 ^ 64 → bound Q N ≤ Q * (2 : ℝ) ^ (-253.9 : ℝ) + Q ^ 2 / 2 ^ 512 + 1 / 2 ^ 160

end Pingo.Powers
