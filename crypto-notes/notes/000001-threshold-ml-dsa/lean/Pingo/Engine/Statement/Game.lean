import Pingo.Engine.Statement.Pool
import Common.Tools.Law
import Common.Tools.Product

/-! # Pingo's engine: the games of Theorem C

The *environment* is any program that makes the calls of `Call`. It plays the corrupt signers and the coordinator, and it
stands for all other steps of the design. It runs in one of two worlds. In `real`, honest signers run the engine. In `ideal`,
the functionality for the coins (`functionality`) draws the coins, and the simulator (`simulator`) makes the messages of honest
signers from the known streams and the masked coins. Theorem C bounds the distance between the two results.

**The premises of proofs/pingo-coin.md as the model.**
* (E1), (E3) The environment names the streams of all groups with a corrupt member, as any table, once and before an honest
  signer first draws bytes (`Call.fix`). It may call the oracles before. All honest holders read the one table. Streams that a
  random oracle gives on seeds are one such choice.
* (E2) The streams of hidden groups are drawn uniformly at the start, and only honest code reads them. The step from seeds
  to such streams, with the chance of a guessed seed, belongs to the design's Game 2 and is no part of the bound here.
* (E4) The bytes of step 1 are uniform. Bytes that repeat at a signer open no second run, so a run is named by the signer and
  its bytes. The specified signer keeps no record of its bytes, so `real` is the protocol only up to a repeat. The design's
  Game 1 pays for a repeat, with about `N²/(2 |Nonce|)`, and this term is no part of the bound here.
* (E5) The hash that gives names and the chain are random oracles with classical calls. The count `Q` bounds the calls of the
  environment that can lead to a call of the hash, those that honest code makes included: each such call leads to at most one.
  An environment can leave out those that lead to none, since it knows their answers. The count `N` bounds the draws of
  bytes.

The environment gets the bits `b_U` under a name once an honest signer has passed on it (`Call.bits`), and the output of an
honest signer by `Call.result`. The simulator hands these calls, the draws of bytes and all calls of the hash on to the
functionality's side unchanged, and it hands on each start and the known bits once (`Forwards`). So it sets no value of the
hash and does not rewind. That it adds no abort follows from Theorem C with the claim that an honest run passes.

Two rules give the environment more than the specification does. A reply out of turn leaves the run alive, and the layout may
be chosen after the bytes of step 1.

**What the functionality allows.** The adversary sees all masked coins of a pool at the first honest start, and may drop the
pool then, or let only some signers pass. A lie ends in a failure that names no cheater. After a first pass the bits show
each coin of the pool to the environment, which holds the honest signers' later steps.

**Not covered.** The step that puts this functionality into the game of the whole protocol is a claim of its own
(`WithEngine` in `Pingo.Statement.Engine`), which also pays for repeated bytes. Guessed seeds, as said above. The
sentence of Theorem C that the simulator does less work than the honest signers. Adaptive corruption, quantum calls, copied
state, and streams that a block cipher expands. -/
noncomputable section
namespace Pingo.Engine
open Common Finset Function Classical
open scoped ENNReal

namespace Setting
variable (G : Setting)

/-! ## The oracles -/

/-- Calls of the hash under the label of names and under coin-chain. -/
inductive Hash
  | name (x : G.Name)
  | chain (r : ℕ) (g : G.Dg) (e : G.Str)

/-- A name, or a digest with the coins of a round. -/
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

/-- What a signer sends: nothing, the message of a round, or its messages of Verdict by target, with zero at its own place. -/
inductive Out
  | stop
  | round (m : G.Msg)
  | verdict (m : Fin G.T → G.F)

/-- The calls of the environment. A run is named by its signer `i` and its bytes `ν`. -/
inductive Call
  /-- A call of the hash. -/
  | hash (z : G.Hash)
  /-- Names the streams of the groups with a corrupt member. -/
  | fix (known : G.Table)
  /-- An honest signer draws the bytes of step 1. -/
  | draw (i : G.Party)
  /-- The signer gets the layout and the list, forms the name, and starts the engine on it. -/
  | start (i : G.Party) (ν : G.Nonce) (x : G.Name)
  /-- The reply to a round. -/
  | reply (i : G.Party) (ν : G.Nonce) (e : G.Str)
  /-- The reply to Verdict. -/
  | verdict (i : G.Party) (ν : G.Nonce) (y : G.F)
  /-- The output of a run that has passed. -/
  | result (i : G.Party) (ν : G.Nonce)
  /-- The bits of a group under a name. -/
  | bits (A : G.Group) (pid : G.Dg)

/-- The output of a signer that passes: the masked coins and the digest. -/
abbrev Output := (G.Att → Coin.Score) × G.Dg

/-- The answers. -/
@[reducible] def Call.Ans : G.Call → Type
  | .hash z => Hash.Ans G z
  | .fix _ => Unit
  | .draw _ => Option G.Nonce
  | .start .. => Option (G.Dg × G.Out)
  | .reply .. => G.Out
  | .verdict .. => Unit
  | .result .. => Option G.Output
  | .bits .. => Option G.Bits

variable {G}

/-- The calls that can lead to a call of the hash. -/
def Call.hashes : G.Call → Bool
  | .hash _ | .start .. | .reply .. => true
  | _ => false

/-- The draws of bytes. -/
def Call.draws : G.Call → Bool
  | .draw _ => true
  | _ => false

/-- The test of step 1: the input names this key, and its list holds the signer's bytes at the signer's place. -/
def opens (i : G.Party) (ν : G.Nonce) (x : G.Name) : Option (G.Lay × Fin G.T) :=
  (G.parse x).bind fun y => if h : ∃ j, y.1.S j = i ∧ y.2 j = ν then some (y.1, h.choose) else none

/-- The step of a signer on a reply, by any program `ask` for the hash. It stops at a string that it cannot read. Otherwise it
makes one call of the chain, and it stops if the round is a level and the coin is a node. -/
def advance {Q : Type} {R : Q → Type} (ask : (z : G.Hash) → Prog Q R (Hash.Ans G z)) (L : G.Lay) (v : G.View) (e : G.Str) :
    Prog Q R (Option G.View) :=
  match G.read L (v.len + 1) e with
  | none => pure none
  | some m => do
    let a : G.Dg × G.Coins ← ask (.chain (v.len + 1) v.now e)
    pure (if IsLevel L (v.len + 1) ∧ IsNode G.node (a.2 G.first) then none
      else some (v.snoc (keep L (v.len + 1) m) a.2 a.1))

/-! ## The real engine -/

variable (G) in
/-- The state of a run. A live run holds the layout, the place of its signer and the view. It has sent the round after its
view, or Verdict if the view holds the reply to Open. -/
inductive Run
  | unused
  | drawn
  | stopped
  | live (L : G.Lay) (j : Fin G.T) (v : G.View)
  | passed (pid : G.Dg) (out : G.Output)

variable (G) in
/-- The runs of all signers. -/
abbrev Runs := G.Party → G.Nonce → G.Run

/-- The runs with a new state for one run. -/
def Runs.set (s : G.Runs) (i : G.Party) (ν : G.Nonce) (r : G.Run) : G.Runs :=
  fun i' ν' => if i' = i ∧ ν' = ν then r else s i' ν'

/-- An honest signer has passed on the name. -/
def Runs.Passed (s : G.Runs) (pid : G.Dg) : Prop := ∃ i ν out, s i ν = .passed pid out

/-- The output of a run. -/
def Run.output : G.Run → Option G.Output
  | .passed _ out => some out
  | _ => none

/-- The draw of step 1, once the streams are fixed. Bytes that the signer has drawn before open no run. -/
def Runs.draw {Q : Type} {R : Q → Type} (s : G.Runs) (fixed : Prop) (i : G.Party) : Prog Q R (Option G.Nonce × G.Runs) :=
  if i ∉ G.corrupt ∧ fixed then
    (fun ν => (some ν, if s i ν = .unused then s.set i ν .drawn else s)) <$> sample (unif G.Nonce)
  else pure (none, s)

/-- What the signer at place `j` sends on the view `v`. -/
def send (L : G.Lay) (j : Fin G.T) (v : G.View) (t : G.Table) : G.Out :=
  if v.len < last L then .round (message L v t j) else .verdict fun w => if w = j then 0 else toward L v t w j

variable (G) in
/-- The state of the honest signers. -/
structure Real where
  hid : G.Table
  known : Option G.Table
  runs : G.Runs

/-- The streams that honest signers read. -/
def Real.table (s : G.Real) : G.Table := s.hid.mix (s.known.getD s.hid)

/-- The honest signers, as a program for each call that may call the hash. -/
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
      if v.len < last L then do
        match ← advance call L v e with
        | none => pure (.stop, { s with runs := s.runs.set i ν .stopped })
        | some v' => pure (send L j v' s.table, { s with runs := s.runs.set i ν (.live L j v') })
      else pure (.stop, s)
    | _ => pure (.stop, s)
  | .verdict i ν y, s =>
    match s.runs i ν with
    | .live L j v =>
      if v.len < last L then pure ((), s) else
        let r : G.Run := if y = toward L v s.table j j then .passed v.pid (shownCoins v.seen, v.now) else .stopped
        pure ((), { s with runs := s.runs.set i ν r })
    | _ => pure ((), s)
  | .result i ν, s => pure ((s.runs i ν).output, s)
  | .bits A pid, s => pure (if s.runs.Passed pid then some (s.table.bits pid A) else none, s)

variable (G) in
/-- The real world: uniform streams for the hidden groups, the honest signers, and the random oracles. -/
def real : Env G.Call (Call.Ans G) where
  σ := G.Real × G.oracle.σ
  start := (unif G.Table).bind fun t => G.oracle.start.map fun T => (⟨t, none, fun _ _ => .unused⟩, T)
  answer := under G.oracle.answer engine

/-! ## The functionality -/

variable (G) in
/-- The calls on the side of the functionality. `start` and `judge` are the adversary's, and the others are as in `Call`. -/
inductive FCall
  | hash (z : G.Hash)
  /-- Names the bits of the groups with a corrupt member. -/
  | fix (known : G.Dg → G.Group → G.Bits)
  | draw (i : G.Party)
  /-- The signer forms the name as in step 1 and starts the functionality on it. -/
  | start (i : G.Party) (ν : G.Nonce) (x : G.Name)
  /-- *Pass* with a digest, or *fail*. -/
  | judge (i : G.Party) (ν : G.Nonce) (g : Option G.Dg)
  | result (i : G.Party) (ν : G.Nonce)
  | bits (A : G.Group) (pid : G.Dg)

variable (G) in
/-- The answers. At a start the adversary gets the name and all masked coins of the pool. -/
@[reducible] def FCall.Ans : G.FCall → Type
  | .hash z => Hash.Ans G z
  | .fix _ => Unit
  | .draw _ => Option G.Nonce
  | .start .. => Option (G.Dg × (G.Att → Coin.Score))
  | .judge .. => Unit
  | .result .. => Option G.Output
  | .bits .. => Option G.Bits

variable (G) in
/-- The record of a pool: its layout, its coins, the signers that have started on it, and the digest once it is named. -/
structure Pool where
  lay : G.Lay
  coins : G.Att → ℤ
  started : Finset G.Party
  digest : Option G.Dg

/-- (D2), (D3) `d = E + Σ ρ_i` for each attempt of the pool, from the bits `b` under its name, and zero for other names of attempts. -/
def Pool.masked (P : G.Pool) (b : G.Group → G.Bits) : G.Att → Coin.Score := fun a =>
  if a ∈ P.lay.atts then
    Coin.masked (P.coins a) univ fun s => (Coin.mask (P.lay.act a s) fun l U => b (group P.lay U) a s l : ℕ)
  else 0

/-- (D4) *Pass* with the digest `g` is allowed: all honest signers of the pool have started, and no other digest is named. -/
def Pool.Allows (P : G.Pool) (g : G.Dg) : Prop :=
  (∀ j, Honest P.lay j → P.lay.S j ∈ P.started) ∧ (P.digest = none ∨ P.digest = some g)

variable (G) in
/-- The state of the functionality. A run that has started is `live` with a view that holds its name alone. -/
structure Func where
  hid : G.Dg → G.Group → G.Bits
  known : Option (G.Dg → G.Group → G.Bits)
  runs : G.Runs
  pools : G.Dg → Option G.Pool

/-- The bits under a name. -/
def Func.bits (s : G.Func) (pid : G.Dg) : G.Group → G.Bits := pick (s.hid pid) (s.known.getD s.hid pid)

/-- The functionality for the coins with step 1 of honest signers, for coins with the distribution `law`. -/
def functionality (law : PMF ℤ) : (c : G.FCall) → G.Func → Prog G.Hash (Hash.Ans G) (FCall.Ans G c × G.Func)
  | .hash z, s => (·, s) <$> call z
  | .fix k, s => pure ((), { s with known := some (s.known.getD k) })
  | .draw i, s => (fun r => (r.1, { s with runs := r.2 })) <$> s.runs.draw s.known.isSome i
  | .start i ν x, s =>
    if s.runs i ν = .drawn then
      match opens i ν x with
      | none => pure (none, { s with runs := s.runs.set i ν .stopped })
      | some (L, j) => do
        let pid : G.Dg ← call (Hash.name x)
        let P : G.Pool ← match s.pools pid with
          | some P => pure P
          | none => (fun E => ⟨L, E, ∅, none⟩) <$> sample (Subgaussian.pi fun _ => law)
        pure (some (pid, P.masked (s.bits pid)), { s with
          runs := s.runs.set i ν (.live L j ⟨pid, []⟩)
          pools := update s.pools pid (some { P with started := insert i P.started }) })
    else pure (none, s)
  | .judge i ν g, s =>
    match s.runs i ν with
    | .live _ _ v =>
      match s.pools v.pid, g with
      | some P, some g =>
        if P.Allows g then pure ((), { s with
          runs := s.runs.set i ν (.passed v.pid (P.masked (s.bits v.pid), g))
          pools := update s.pools v.pid (some { P with digest := some g }) })
        else pure ((), { s with runs := s.runs.set i ν .stopped })
      | _, _ => pure ((), { s with runs := s.runs.set i ν .stopped })
    | _ => pure ((), s)
  | .result i ν, s => pure ((s.runs i ν).output, s)
  | .bits A pid, s => pure (if s.runs.Passed pid then some (s.bits pid A) else none, s)

variable (G) in
/-- The functionality over the random oracles, with uniform bits for the hidden groups. -/
def func (law : PMF ℤ) : Env G.FCall (FCall.Ans G) where
  σ := G.Func × G.oracle.σ
  start := (unif (G.Dg → G.Group → G.Bits)).bind fun b =>
    G.oracle.start.map fun T => (⟨b, none, fun _ _ => .unused, fun _ => none⟩, T)
  answer := under G.oracle.answer (functionality law)

/-! ## The simulator -/

variable (G) in
/-- What the simulator keeps of the messages: by round, digest and place the messages of rounds, by round and digest the
sums `τ` that it drew, and by digest and place the messages of Verdict. -/
structure Log where
  sent : ℕ → G.Dg → Fin G.T → Option G.Msg
  drawn : ℕ → G.Dg → Option G.Msg
  told : G.Dg → Fin G.T → Option (Fin G.T → G.F)

/-- All honest signers but the one at place `j` have an entry. -/
def Others {β : Type} (L : G.Lay) (j : Fin G.T) (s : Fin G.T → Option β) : Prop := ∀ l, Honest L l → l ≠ j → (s l).isSome

/-- The sum of the entries of the honest signers other than `j`. -/
def others {β : Type} [AddCommMonoid β] (L : G.Lay) (j : Fin G.T) (s : Fin G.T → Option β) : β :=
  ∑ l with Honest L l ∧ l ≠ j, (s l).getD 0

/-- All replies of the view equal the sums that the simulator drew. -/
def Log.Agrees (s : G.Log) (v : G.View) : Prop :=
  ∀ r, 1 ≤ r → r ≤ v.len → s.drawn r (v.digest (r - 1)) = some (reply v.seen r)

/-- The message `u` with the bits of `d` at the open places. -/
def fill (d : G.Att → Coin.Score) (u : G.Msg) : G.Msg :=
  (fun p a => if h : G.circ.Open p then digit (d a) h.choose else u.1 p a, u.2)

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
    let m := τ + kappa L v known + others L j (s.sent (v.len + 1) v.now)
    (.round m, (s.note v j m).fix v τ)
  else (.round (keep L (v.len + 1) u), s.note v j (keep L (v.len + 1) u))

/-- The messages of Verdict, given uniform values `u`. Toward a corrupt target, a message that completes Verdict makes the sum
`κ^w` if all replies equal the drawn sums. All other messages are uniform. -/
def Log.verdict (s : G.Log) (known : G.Table) (L : G.Lay) (j : Fin G.T) (v : G.View) (u : Fin G.T → G.F) : G.Out × G.Log :=
  let m : Fin G.T → G.F := fun w =>
    if w = j then 0
    else if ¬ Honest L w ∧ Others L j (s.told v.now) ∧ s.Agrees v then kappaTo L v known w + others L j (s.told v.now) w
    else u w
  (.verdict m, s.tell v j m)

/-- The sum that the simulator draws from a uniform message `u`: the bits of `d` at the open places if all replies so far equal
the drawn sums, and uniform in every other case. -/
def Log.sum (s : G.Log) (d : G.Att → Coin.Score) (L : G.Lay) (v : G.View) (u : G.Msg) : G.Msg :=
  keep L (v.len + 1) (if s.Agrees v then fill d u else u)

/-- What the simulator sends for the signer at place `j` on the view `v`. It draws a whole message and reads it only at the
positions of the round, so a program would draw these positions alone. -/
def Log.send (s : G.Log) (known : G.Table) (d : G.Att → Coin.Score) (L : G.Lay) (j : Fin G.T) (v : G.View) :
    PMF (G.Out × G.Log) :=
  if v.len < last L then (unif G.Msg).map fun u => s.round known L j v (s.sum d L v u) u
  else (unif (Fin G.T → G.F)).map (s.verdict known L j v)

/-- The signer may pass, and `y` is the reply of Lemma C5 (a): Verdict is complete on its digest, all replies equal the drawn
sums, and `y` is `κ^j` plus the messages of the other honest signers toward it. -/
def Log.Passes (s : G.Log) (known : G.Table) (L : G.Lay) (j : Fin G.T) (v : G.View) (y : G.F) : Prop :=
  Others L j (s.told v.now) ∧ s.Agrees v ∧ y = kappaTo L v known j + others L j (s.told v.now) j

variable (G) in
/-- The state of the simulator: the known streams, the views of honest signers, the masked coins by name, and the log. -/
structure Sim where
  known : Option G.Table
  runs : G.Runs
  masked : G.Dg → G.Att → Coin.Score
  log : G.Log

/-- The known streams. No run is live before they are named. -/
def Sim.table (s : G.Sim) : G.Table := s.known.getD (Classical.arbitrary _)

/-- The simulator, as a program for each call of the environment that calls the side of the functionality. -/
def simulator : (c : G.Call) → G.Sim → Prog G.FCall (FCall.Ans G) (Call.Ans G c × G.Sim)
  | .hash z, s => (·, s) <$> call (FCall.hash z)
  | .fix k, s => (fun _ => ((), { s with known := some (s.known.getD k) })) <$> call (FCall.fix k.bits)
  | .draw i, s => (·, s) <$> call (FCall.draw i)
  | .result i ν, s => (·, s) <$> call (FCall.result i ν)
  | .bits A pid, s => (·, s) <$> call (FCall.bits A pid)
  | .start i ν x, s => do
    let a : Option (G.Dg × (G.Att → Coin.Score)) ← call (FCall.start i ν x)
    match a, opens i ν x with
    | some (pid, d), some (L, j) =>
      let o ← sample (s.log.send s.table d L j ⟨pid, []⟩)
      pure (some (pid, o.1), { s with
        runs := s.runs.set i ν (.live L j ⟨pid, []⟩), masked := update s.masked pid d, log := o.2 })
    | _, _ => pure (none, s)
  | .reply i ν e, s =>
    match s.runs i ν with
    | .live L j v =>
      if v.len < last L then do
        match ← advance (fun z => call (FCall.hash z)) L v e with
        | none => pure (.stop, { s with runs := s.runs.set i ν .stopped })
        | some v' =>
          let o ← sample (s.log.send s.table (s.masked v.pid) L j v')
          pure (o.1, { s with runs := s.runs.set i ν (.live L j v'), log := o.2 })
      else pure (.stop, s)
    | _ => pure (.stop, s)
  | .verdict i ν y, s =>
    match s.runs i ν with
    | .live L j v =>
      if v.len < last L then pure ((), s) else
        (fun _ => ((), { s with runs := s.runs.set i ν .stopped })) <$>
          call (FCall.judge i ν (if s.log.Passes s.table L j v y then some v.now else none))
    | _ => pure ((), s)

variable (G) in
/-- The ideal world: the simulator over the functionality. -/
def ideal (law : PMF ℤ) : Env G.Call (Call.Ans G) :=
  (G.func law).served simulator
    ⟨none, fun _ _ => .unused, fun _ _ => 0, ⟨fun _ _ _ => none, fun _ _ => none, fun _ _ => none⟩⟩

variable (G) in
/-- `ε_coin` for `Q` calls of the hash and `N` draws of bytes: the check and the tests, early names, and collisions. Repeated
bytes, at about `N²/(2 |Nonce|)`, and guessed seeds are not counted. -/
def bound (Q N : ℕ) : ℝ :=
  15 * Q / Fintype.card G.F + Q * N ^ 2 / Fintype.card G.Nonce ^ 2 + Q ^ 2 / Fintype.card G.Dg

variable (G) in
/-- The two worlds lie within `ε_coin` for every environment with counted calls. -/
def Close (law : PMF ℤ) : Prop :=
  ∀ (α : Type) (A : Prog G.Call (Call.Ans G) α) (Q N : ℕ), A.Calls Call.hashes Q → A.Calls Call.draws N →
    statDist (G.real.law A) ((G.ideal law).law A) ≤ G.bound Q N

end Setting

/-- **Theorem C, for a general circuit.** If the circuit has the three properties of `Circuit.Good`, the engine realizes the
functionality that draws each coin as the circuit's function of fair bits. -/
def RealizesGeneral : Prop := ∀ G : Setting, G.Ok → G.circ.Good → G.Close G.circ.law

/-- **The simulator's calls of names and chain.** For each call of the environment it makes at most one call that can reach
these oracles, and none for a call that is not counted. Its reads of known streams are not counted. Each such stream has an
honest holder, who reads it in `real`. -/
def SimulatorCalls : Prop := ∀ (G : Setting) (c : G.Call) (s : G.Sim),
  (Setting.simulator c s).Calls (fun | .hash _ | .start .. => true | _ => false) c.hashes.toNat

/-- **The simulator stands aside.** It hands calls of the hash, draws of bytes, outputs and bits on unchanged and keeps its
state. It hands a start on as its first and only call, and the known bits likewise. On its own it makes none of these calls but those
of the hash, which `SimulatorCalls` counts, and it says *pass* or *fail* only at the reply to Verdict, for the run that gets it. -/
def Forwards : Prop := ∀ (G : Setting) (s : G.Sim),
  (∀ z, Setting.simulator (.hash z) s = (·, s) <$> call (Setting.FCall.hash z)) ∧
  (∀ i, Setting.simulator (.draw i) s = (·, s) <$> call (Setting.FCall.draw i)) ∧
  (∀ i ν, Setting.simulator (.result i ν) s = (·, s) <$> call (Setting.FCall.result i ν)) ∧
  (∀ A pid, Setting.simulator (.bits A pid) s = (·, s) <$> call (Setting.FCall.bits A pid)) ∧
  (∀ i ν x, ∃ k : _ → Prog G.FCall (Setting.FCall.Ans G) (Setting.Call.Ans G (.start i ν x) × G.Sim),
    Setting.simulator (.start i ν x) s = call (Setting.FCall.start i ν x) >>= k ∧ ∀ a, (k a).Calls (fun _ => true) 0) ∧
  (∀ k, ∃ s', Setting.simulator (.fix k) s = (fun _ => ((), s')) <$> call (Setting.FCall.fix k.bits)) ∧
  (∀ c, (Setting.simulator c s).Calls (fun | .hash _ | .judge .. => false | _ => true)
    (match c with | .hash _ | .reply .. | .verdict .. => 0 | _ => 1)) ∧
  ∀ c, (Setting.simulator c s).Calls (fun | .judge i ν _ => decide (¬ ∃ y, c = .verdict i ν y) | _ => false) 0

/-- **The figure.** With `2²⁵⁶` elements, 32 bytes in step 1, digests of 64 bytes and at most `2¹²⁸` draws, the bound is at most
`Q 2⁻²⁵² + Q² 2⁻⁵¹²`. The cost of repeated bytes, about `N² 2⁻²⁵⁷`, comes on top and is small only for far fewer draws. Guessed
seeds are not counted. -/
def Figure : Prop := ∀ (G : Setting) (Q N : ℕ), Fintype.card G.F = 2 ^ 256 → Fintype.card G.Nonce = 2 ^ 256 →
  Fintype.card G.Dg = 2 ^ 512 → N ≤ 2 ^ 128 → G.bound Q N ≤ Q / 2 ^ 252 + Q ^ 2 / 2 ^ 512

end Pingo.Engine
