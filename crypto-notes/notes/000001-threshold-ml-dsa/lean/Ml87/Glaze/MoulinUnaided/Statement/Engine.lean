import Ml87.Glaze.MoulinUnaided.Statement.EngineShared
-- A copy of `MoulinUnaided.Statement.Engine`, cut to what is used here, with no constant changed.
/-! # The ideal functionality of the lattice engine

A session of the engine runs a public program on additively shared values modulo `P`: random values, products of two
random values and openings. It ends with one proof, the final check. The ideal functionality below hides nothing until
that check. The adversary names every value of the session, the shares of honest parties among them, and the
functionality only tests that this account is consistent with what was opened. Then it redraws the secrets of one
honest party `i₀` from their distribution given the opened values, and hands the outputs to the protocol that follows.
So a session that fails may leak all its values. In a session that passes, the adversary picks the opened values and
all shares but those of `i₀`, and learns nothing more of the true values. The test that dealt points lie on one
polynomial is a step of the program.

This file holds the functionality and the form of the protocol that follows, and no claim. The claims are on Glaze's pools alone. They start in
`Game/Statement/Engine` (ideal channels), `EngineWire` (real messages) and `WiredEngine` (generated keys), and the joined bounds build on them. They cover each classical
adversary that holds the coordinator and fewer than `T` parties, fixed before the game. The engine is as the proofs at ML-DSA-65 have it, and its dealing
cannot carry a key of ML-DSA-87 (`Moulin/Engine/Program`). So no claim covers key generation or resharing on the engine.

*The bound.* It names five instances of LWE with their solvers (`Moulin/Engine/Reductions`), and each solver runs the adversary once. A *run* is
one party's part of a session. Over ideal channels, with `h` honest parties of `n`, there are `2 nb (h + 3)` terms for `nb` runs, up to `2^69.8` at `2^64` runs
and 25 parties, and `32 n` terms for the trapdoors. On real messages there are `262 nb` terms, about `2^72` at `2^64` runs, and 8,192 for the trapdoors.
Each run also costs `2^-130.7` and tails of `2^-135`. The bound is one-sided and has a factor, which exceeds 1 by `2^-11.8` at
`2^64` runs. So it suits rare events such as forgery, and it does not say that the real and the ideal game look alike.
*The conditional draw.* The solvers run the functionality, so they need its draw. For a program on which the draw is
hard they are no feasible programs, and the bound then says nothing. `Statement/EngineDrawn` puts a named program in its place.
*Ideal here:* the nonces of runs, channels between honest parties, echo broadcast, the four coin tosses and the common random string,
whose matrices are uniform and not expanded from a seed. `Moulin/Engine/Network` and `Party` say more. Each party has one matrix `W` from the
start. The specification expands the matrices from each public key, so this fits one key. `WiredEngine` lets one set serve all keys, as a variant.
*Named by the adversary:* the pad on the field Ko. It enters before that field is rounded, so it does not cancel in
the sum exactly. The specification takes it from a zero-share. Here the adversary names any value, in its reply to a
party's first message. It knows the streams that a party shares with corrupt parties, and it can draw those between
honest parties itself, since nothing else reads them. `RealPads` in `Game/Statement/EngineParts` states this step for pools on real messages. Nothing
states it over ideal channels or for generated keys.
*Not in the model:* the pads that the specification adds to openings, which cancel in sums, and the derivation of a
party's coins from its long-term key.
*Left out:* running time and finite precision in the solvers (they take the square root of a real matrix), progress,
and corruption during the game. The solvers keep the oracles of the later protocol as private oracles that are drawn
as they are read. -/
open _root_.Common Moulin.Engine MoulinUnaided.Engine.Shared
noncomputable section
namespace MoulinUnaided.Engine
open Classical Finset
variable {G : Setup} {α : Type}

/-- The protocol that follows preprocessing, as code on random oracles `Z` with a state `σ`. The adversary starts from a
value of `I` and makes calls `Q`. `takes` says whether the protocol accepts a session on this task (caps, and whether
the cited share exists). `enter` takes the outputs of a session, with a value `W` that the coordinator names, and
shows the first messages `T` after the check. `last` judges the adversary's output. -/
structure Rest (G : Setup) (α : Type) where
  (σ Z Q I W T : Type) (V : Z → Type) (R : Q → Type) (ν : (z : Z) → PMF (V z))
  (init : Prog Z V (I × σ)) (answer : (x : Q) → σ → Prog Z V (R x × σ))
  (takes : Moulin.Engine.Task G → σ → Prop) (enter : W → Outputs G → σ → Prog Z V (T × σ))
  (last : α → σ → Prog Z V Bool)

/-- The outputs of a session, with shares and wide masks cut to the honest parties that run the engine. The dealt values stay for all parties if the session deals, and are 0 otherwise. -/
def honestPart (e : Outputs G) : Outputs G :=
  ⟨e.t, e.told, fun j => if j ∈ e.t.old \ G.C then e.shares j else [], if e.t.to.isSome then e.given else 0,
    fun j => if j ∈ e.t.old \ G.C then e.wide j else 0⟩

variable (K : Rest G α) (lay : Moulin.Engine.Task G → Layout G)
/-- The calls of an adversary in the ideal game: those of the protocol that follows, and those of the functionality. -/
abbrev Rest.Call := K.Q ⊕ Option K.W × IdealCall G
/-- The replies of the protocol that follows and of the functionality. -/
abbrev Rest.Reply : K.Call → Type | .inl x => K.R x | .inr x => x.2.Reply K.T
/-- In the real game the adversary may make the calls of the first kind alone. -/
abbrev Rest.face : Face G := ⟨K.Call, K.W, K.I, K.T, K.Reply, (·.isLeft), fun v x => Coin.call (Sum.inr (v, x) : K.Call)⟩
/-- The outputs enter the protocol that follows, if it takes the task. The second part of the state lists the tosses so
far. -/
def Rest.handOver (v : K.W) (e : Outputs G) (w : K.σ × Tossed G) : Prog K.Z K.V (Option K.T × K.σ × Tossed G) :=
  if K.takes e.t w.1 then (fun r => (some r.1, r.2, w.2)) <$> K.enter v (honestPart e) w.1 else pure (none, w)
/-- The adversary's account `a` of a session with the secrets `u` is consistent. The program has the layout of its task
and ran to the outputs `out` on the opened values, `i₀` is the first honest party, each opened value is true on `u`,
and the toss that tests the dealing came after the dealt values were named. -/
def Consistent (coins : Tossed G) (a : Account G) (u : Secrets) (out : Results) : Prop :=
  a.L = lay a.t ∧ a.Ok out ∧ (honest a.t.old).head? = some a.h ∧ a.lo none = 0 ∧ a.Agrees u u ∧
    ∀ ρ ∈ a.t.to, Fair coins ρ a.last.g (a.points u)
/-- **The ideal functionality.** A toss gives a uniform value, and records the dealt values that the adversary named
before it. The final call tests the account, draws new secrets `u'` from the prior distribution given all that was
opened or dealt to corrupt parties, and hands over the outputs on `u'`. Any other call is refused. -/
def Rest.functionality : (x : K.Call) → K.σ × Tossed G → Prog K.Z K.V (K.Reply x × K.σ × Tossed G)
  | .inl x, w => (fun r => (r.1, r.2, w.2)) <$> K.answer x w.1
  | .inr (none, .toss ρ v), w => if w.2.length < G.R then
      (fun g => (some g, w.1, (ρ, v, g) :: w.2)) <$> sample (unif Coin) else pure (none, w)
  | .inr (some v, .final a u out), w => if K.takes a.t w.1 ∧ Consistent lay w.2 a u out then
      sample (given prior (a.Agrees u)) >>= fun u' => K.handOver v (a.entry u' out) w else pure (none, w)
  | .inr (some _, .toss ..), w => pure (none, w)
  | .inr (none, .final ..), w => pure (none, w)
/-- The protocol that follows with both ways in: the functionality in the ideal game, and the parties' own outputs in the
real game. -/
def Rest.after : After K.face α where
  σ := K.σ × Tossed G
  Z := K.Z
  V := K.V
  ν := K.ν
  init := (fun r => (r.1, r.2, [])) <$> K.init
  answer := K.functionality lay
  enter := K.handOver
  last a w := K.last a w.1
end MoulinUnaided.Engine
