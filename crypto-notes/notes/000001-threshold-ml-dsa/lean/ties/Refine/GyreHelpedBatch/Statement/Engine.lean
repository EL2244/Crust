import Refine.GyreHelpedBatch.Statement.Deal
/-! # A helper in a batch

A helper runs the model's plan `batch` on bytes. Its state is its view, as in the model's game, with the name of the batch and the
digest of all common data. One round reads the coordinator's message as the answer to the node at which the plan stands
(`hear`), draws a coin if the next node asks for one (`toss`), and sends what the next node asks (`speak`). The rules are those of
`Engine.stepPlan`, with MACs in place of its log. The crate joins some steps in one message: a dealing goes out with the echo
that follows it, and the take after that echo reads the same delivery. It differs from the model in three ways. It refuses more
than `2^28` pairs, where the model's check refuses more than `16^8`. A failed test of MACs stops it, where the model changes nothing.
It refuses a delivery of the wrong lengths, where the model reads zeros. Digests, MACs, nonces, stage numbers and the inputs of coins
meet a specification of this tie alone. Messages have fewer than `2^32` bytes, `Statement/Relay` holds the coordinator's relay, and no bound on
forgery follows from the claims of this file. -/
noncomputable section
namespace Refine.GyreHelpedBatch
open Aeneas Aeneas.Std Result Rust Classical Finset Common Refine.GyreHelped _root_.GyreHelped.Engine
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)

/-! ## Messages -/

variable {M : ℕ}
/-- A list and a MAC from or to each helper. -/
def routed (v : Fin M → List Fq) (t : Fin M → Bytes) : Bytes := (ofFn fun a => wire (v a) ++ t a).flatten
/-- The delivery in a message, with lists of the lengths `n` and MACs of 32 bytes. -/
def readDelivery (n : Fin M → ℕ) (b : Bytes) : Option ((Fin M → List Fq) × (Fin M → Bytes)) :=
  (read (fun x : {x : (Fin M → List Fq) × (Fin M → Bytes) // ∀ a, (x.1 a).length = n a ∧ (x.2 a).length = 32} =>
    routed x.1.1 x.1.2) b).map (·.1)
/-- The lists of all helpers in a message, each of `n` values. -/
def readLists (M n : ℕ) (b : Bytes) : Option (Fin M → List Fq) :=
  (read (fun x : {x : Fin M → List Fq // ∀ a, (x a).length = n} => le 4 M ++ (ofFn fun a => wire (x.1 a)).flatten) b).map (·.1)
/-- The lanes of `n` shows in a message. -/
def readLanes (κ n : ℕ) (b : Bytes) : Option (List (Fin κ → Fq)) :=
  (read (fun x : {x : List (Fin κ → Fq) // x.length = n} => wire (x.1.flatMap ofFn)) b).map (·.1)

/-! ## The state -/

/-- What is fixed for a helper in a batch: its number, its pair keys with its own secret at its own place, the name of the key,
the task, the fresh seed, the program's counts and its circuit on each tape. -/
structure Part (g : Geometry) (α : Type) where
  (me : Fin g.M) (key : Fin g.M → Bytes) (kid task seed : Bytes) (z : Sizes) (c : (ℕ → Fq) → Circ g.κ Fq α)
inductive Stage | start | nonces | running | passed | failed
/-- Where a helper stands: the name of the batch, the digest, the view, the counts of its dealings, what reached it at its
takes, and the pairs shown so far. -/
structure Helper (g : Geometry) where
  (stage : Stage) (rid dg : Bytes) (view : List (Input g.κ)) (counts : List Deal.Count) (got : List (Fin g.M → List Fq)) (pairs : ℕ)
def Helper.new (g : Geometry) : Helper g := ⟨.start, [], [], [], [], [], 0⟩

variable (O : Oracles) {g : Geometry} {α : Type} (w : Part g α) (y : Helper g)
def Part.nonce : Bytes := ofFn (O.digest (label "nonce") [w.key w.me, le 4 w.me, w.seed, w.task])
/-- The streams of take `k`. -/
def Helper.streams (k : ℕ) : Deal.Streams g.M := GyreHelpedBatch.streams O w.me w.key y.rid (k + 1)
/-- The random sharings and covers of take `k`, once it is made, as `Proc.held`. -/
def Helper.held (k : ℕ) : (ℕ → Fq) × (ℕ → Fq) :=
  if k < takesIn y.view then (Deal.tape g (y.streams O w k) (y.got.getD k fun _ => []) w.me,
    Deal.covers g (y.counts.getD k ⟨0, 0⟩) (y.streams O w k) (y.got.getD k fun _ => []) w.me) else (0, 0)
/-- The node at which the model's plan stands. -/
def Helper.node : Plan g.κ Fq α :=
  (batch g (At g.κ (helperPt w.me)) w.z.randoms w.z.covers (y.held O w 0).1 (y.held O w 1).1 (w.c (y.held O w 0).1)).run y.view

/-- The stage number of an echo. -/
def Helper.echoStage : Plan g.κ Fq α → ℕ
  | .echo (.take _) => 0
  | .echo (.pass _) => 2 ^ 32 - 1
  | .echo (.coin ..) => 2 ^ 32 - 2
  | _ => let e := y.view.countP (· matches .echoed); if e = 1 then 2 ^ 32 - 3 else e - 1
/-- The MAC from helper `i` to helper `j` on the digest, under the key of the pair. -/
def Helper.mac (i j : Fin g.M) (stage : ℕ) : Bytes :=
  ofFn (O.short (label "echo") [w.key (if i = w.me then j else i), y.rid, le 4 i, le 4 j, le 4 stage, y.dg])
/-- A reply that routes lists and, at an echo, MACs. -/
def Helper.route (v : Fin g.M → List Fq) (stage : Option ℕ) : Bytes := 2 :: le 4 g.M ++ routed v fun j =>
  match stage with
  | some s => if j = w.me then List.replicate 32 0 else y.mac O w w.me j s
  | none => List.replicate 32 0
/-- The view after more inputs. -/
def Helper.after (l : List (Input g.κ)) : Helper g := { y with view := y.view ++ l }
/-- The digest after a broadcast. -/
def Helper.absorb (b : Bytes) : Helper g := { y with dg := ofFn (O.digest (label "common") [y.dg, b]) }

/-! ## One round -/

/-- The coordinator's message, as the answer to the node. -/
def Helper.hear (b : Bytes) : Except Abort (Helper g) :=
  let due (i : Fin g.M) : ℕ := sentCount (y.counts.getLastD ⟨0, 0⟩) i w.me
  let echoed (n : Fin g.M → ℕ) (k : (Fin g.M → List Fq) → Helper g) : Except Abort (Helper g) :=
    match readDelivery n b with
    | some (v, t) => if ∀ i, i ≠ w.me → t i = y.mac O w i w.me (y.echoStage (y.node O w)) then .ok (k v) else .error .Echo
    | none => .error .Malformed
  match y.node O w with
  | .take _ => match readDelivery due b with
    | some (v, _) => .ok { y.after [.taken] with got := y.got ++ [v] }
    | none => .error .Malformed
  | .echo (.take _) => echoed due fun v => { y.after [.echoed, .taken] with got := y.got ++ [v] }
  | .echo _ => echoed 0 fun _ => y.after [.echoed]
  | .show v _ => match readLanes g.κ v.length b with
    | some o => .ok { (y.absorb O b).after [.shown o] with pairs := y.pairs + (v.map (·.pairs.length)).sum }
    | none => .error .Malformed
  | .list v _ => match readLists g.M v.length b with
    | some L => if L w.me ≠ v.map (·.1) then .error .Echo
      else if ∀ i < v.length, FitsOn univ (v.getD i (0, 0)).2 fun a => (L a).getD i 0 then
        .ok ((y.absorb O b).after [.listed (polysOf g.M v.length L)]) else .error .Fit
    | none => .error .Malformed
  | _ => .error .Step
/-- A coin hashes the digest with its number and the lanes that opened last, or for the degree test with the last coin. -/
def Helper.coin : Tag → Ext Fq
  | .coin i => fun c => O.values (label "coin") [y.dg, le 4 i, three (match y.view.getLast? with
      | some (.listed ps) => ps.flatMap fun P => ofFn (toLanes g.κ P)
      | _ => [])] c
  | _ => fun c => O.values (label "degree") [y.dg, three (((y.view.filterMap fun | .coin r => some (ofFn r) | _ => none).getLast?).getD [])] c
def Helper.toss : Helper g := match y.node O w with
  | .coin t _ => y.after [.coin (y.coin O t)]
  | _ => y
/-- What the node asks the helper to send. A plan that has stopped gives the reason by its last input. -/
def Helper.speak : Except Abort (Bytes × Helper g) := match y.node O w with
  | .deal r c k => if 2 ^ 28 < y.pairs then .error .Rule else
    .ok (y.route O w (Deal.sent g ⟨r, c⟩ (y.streams O w y.counts.length) w.me) (match k with | .echo _ => some 0 | _ => none),
      { y.after [.dealt] with counts := y.counts ++ [⟨r, c⟩] })
  | .show v _ => .ok (3 :: wire (v.mapIdx fun i s => s.value - (y.held O w (takesIn y.view - 1)).2 (coversUsed y.view + i)), y)
  | .echo k => .ok (y.route O w (fun _ => []) (some (y.echoStage (.echo k))), y)
  | .list v _ => .ok (4 :: wire (v.map (·.1)), y)
  | .pass _ => .ok ([], { y with stage := .passed })
  | _ => .error (match y.view.getLast? with | some (.coin _) => .Coin | some (.listed _) => .Check | _ => .Rule)
/-- **One round.** A refusal stops the batch. A message after the end is refused and changes nothing. -/
def Helper.round (b : Bytes) : Except Abort Bytes × Helper g :=
  let done (r : Except Abort (Bytes × Helper g)) : Except Abort Bytes × Helper g := match r with
    | .ok x => (.ok x.1, x.2)
    | .error e => (.error e, { y with stage := .failed })
  match y.stage with
  | .start => done (if b = w.task then .ok (1 :: w.nonce O, { y with stage := .nonces }) else .error .Rule)
  | .nonces => done (if b.length ≠ 64 * g.M then .error .Malformed
      else if (b.drop (64 * w.me)).take 64 ≠ w.nonce O then .error .Rule else
        let rid := ofFn (O.digest (label "batch") [w.kid, w.task, b])
        Helper.speak O w { y with stage := .running, rid := rid, dg := rid })
  | .running => done ((y.hear O w b).bind fun y' => (y'.toss O w).speak O w)
  | .passed | .failed => (.error .Step, y)

/-! ## The claims -/

variable {P : Type} (I : shows.Program P) (Y : P → α → Prop)
/-- What the calls that read a helper give: the key's name and the shape, the batch's name and the digest while it runs or once
it has passed, and the program exactly when it has passed, in a state that holds the result with which the plan passed. -/
structure Tells (x : engine.Helper P) : Prop where
  kid : engine.Helper.impl.kid I x ⦃ r => bytes r.val = w.kid ⦄
  shape : engine.Helper.impl.shape I x ⦃ r => nats r.val = [g.M, g.h, g.κ] ⦄
  step : engine.Helper.impl.step I x ⦃ s => (s = .Passed ↔ y.stage = .passed) ∧ (s = .Failed ↔ y.stage = .failed) ⦄
  names : y.stage = .running ∨ y.stage = .passed →
    engine.Helper.impl.rid I x ⦃ r => bytes r.val = y.rid ⦄ ∧ x.digest I ⦃ r => bytes r.val = y.dg ⦄
  program : engine.Helper.impl.program I x ⦃ r => match r with
    | some p => y.stage = .passed ∧ p = x.program ∧ ∃ a, y.node O w = .pass a ∧ Y p a
    | none => y.stage ≠ .passed ⦄
/-- **A helper follows the plan.** For each program that runs its circuit, some relation holds between the crate's helper and the
specification's after `new`, and each round on any message under `2^32` bytes keeps it and gives the specification's reply or refusal. -/
def Follows : Prop := Wide → ∀ (X : Streams) O, Draws X O → ∀ geo g, IsGeometry geo g →
  ∀ {P α : Type} (I : shows.Program P) (Y : P → α → Prop) (w : Part g α) (p : P),
    Implements (At g.κ (helperPt w.me)) I w.z Y p w.c →
  ∀ (id : Usize) (keys : alloc.vec.Vec _) (kid : Array U8 64#usize) (task seed : Array U8 32#usize), id.val = w.me →
    Strings keys.val (ofFn w.key) → bytes kid.val = w.kid → bytes task.val = w.task → bytes seed.val = w.seed →
  ∃ R : engine.Helper P → Helper g → Prop, engine.Helper.new I geo id keys kid task seed p ⦃ x => R x (.new g) ⦄ ∧
    ∀ x y, R x y → Tells O w y I Y x ∧ ∀ b : Slice U8, Small b.val →
      x.round I geo b ⦃ r x' => Gives Sent r (y.round O w (bytes b.val)).1 ∧ R x' (y.round O w (bytes b.val)).2 ⦄
/-- **One shape.** A helper refuses a geometry of another shape than its own and stops, and a helper made on a number or keys that
do not fit its geometry has stopped. -/
def Shaped : Prop := Wide → ∀ (X : Streams) O, Draws X O → ∀ {P : Type} (I : shows.Program P) (geo : pack.Geometry),
  (∀ (x : engine.Helper P) b, x.shape.val ≠ [geo.m, geo.h, geo.k] → x.round I geo b ⦃ r x' =>
    r = .Err (if x.step = .Passed ∨ x.step = .Failed then .Step else .Rule) ∧ (x'.step = .Passed ∨ x'.step = .Failed) ∧
      (x'.step = .Passed ↔ x.step = .Passed) ⦄) ∧
  ∀ id keys kid task seed p, ¬ (id.val < geo.m.val ∧ keys.val.length = geo.m.val) →
    engine.Helper.new I geo id keys kid task seed p ⦃ x => x.step = .Failed ⦄
/-- **Guards.** `program_mut` lends the program exactly when the helper has passed, and its way back changes the program alone. `ask`
refuses a program that takes more fresh values than it declares, or asks more shows than there are covers or masks left. -/
def Guards : Prop := Wide → ∀ [Streams] {P : Type} (I : shows.Program P) (x : engine.Helper P),
  x.program_mut I ⦃ r back => if x.step = .Passed then r = some x.program ∧ ∀ o, back o = { x with program := o.getD x.program }
    else r = none ∧ ∀ o, back o = x ⦄ ∧
  ∀ geo v p f n, I.ask x.program x.fresh = ok (v, p, f) → I.fresh p = ok n → Small v.val → x.at_cover.val < 2 ^ 32 →
    x.at_random.val < 2 ^ 32 → n.val < f.next.val ∨ (v.val ≠ [] ∧ (x.covers.val.length < x.at_cover.val + v.val.length ∨
      x.randoms.val.length < x.at_random.val + keptIn v.val)) → x.ask I geo ⦃ r _ => r = .Err .Rule ⦄
end Refine.GyreHelpedBatch
