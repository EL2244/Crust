import MoulinUnaided.Statement.EngineShared
/-! # The lattice engine realizes ideal preprocessing

A session of the engine runs a public program on additively shared values modulo `P`: random values, products of two
random values and openings. It ends with one proof, the final check. The ideal functionality below hides nothing until
that check. The adversary names every value of the session, the shares of honest parties among them, and the
functionality only tests that this account is consistent with what was opened. Then it redraws the secrets of one
honest party `i₀` from their distribution given the opened values, and hands the outputs to the protocol that follows.
So a session that fails may leak all its values. In a session that passes, the adversary picks the opened values and
all shares but those of `i₀`, and learns nothing more of the true values. The test that dealt points lie on one
polynomial is a step of the program.

The claim holds for every program whose layout meets `Layout.Fits` (caps, distinct dealt cells, announced sums in the first step, no step that opens the toss),
for every protocol that follows, and for every
classical adversary that holds the coordinator and fewer than `T` parties of each committee, fixed before the game. A resharing passes only if its program takes two rounds.
`MoulinUnaided.Statement.Joined` gives the instance for unaided Moulin. The bound names five LWE problems with their solvers, and
each solver runs the adversary once. A *run* is one party's part of a session. With `h` honest parties in all
committees there are `2 nb (h + 3)` terms for `nb` runs, and `32 n` terms for the trapdoors.

*The conditional draw.* The solvers run the functionality, so they need its draw. For a program on which the draw is
hard they are no feasible programs, and the bound then says nothing. `MoulinUnaided.Statement.EngineDrawn` puts a written
program in its place.
*Ideal here:* the nonces of runs, channels between honest parties, echo broadcast, the four coin tosses and the common random string,
whose matrices are uniform and not expanded from a seed.
*Named by the adversary:* the pad on the field Ko. It enters before that field is rounded, so it does not cancel in
the sum exactly. The specification takes it from a zero-share. Here the adversary names any value, in its reply to a
party's first message. It knows the streams that a party shares with corrupt parties, and it can draw those between
honest parties itself, since nothing else reads them. `MoulinUnaided.Statement.EngineOuter` proves this step for the engine
on real messages.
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

/-- **The engine's theorem.** A win in the real game is at most as likely as the sum of the term for planting trapdoors,
the soundness of the final check, and a factor near 1 times the hiding terms and the simulator's win in the ideal
game. Here each party of each committee has a commitment matrix `W` of its own. The specification gives each committee
fresh matrices after its key generation or resharing, and key generations read fixed matrices by index. So this covers
the committees of one key. -/
def Claim : Prop := ∀ (G : Setup) (α : Type) (K : Rest G α) (ρ : Rules G)
  (A : K.I × Crs G → Prog (Move K.face) Move.Reply α), G.Ok → ρ.Ok → let P := K.after ρ.lay
  (P.real ρ).chance A ≤ P.trapdoorTerms ρ A + soundnessError ρ.nb + factor ρ.nb * (P.hidingTerms ρ A + P.ideal.chance ((Moulin.Engine.simulator ρ).run A))
/-- The same, where a naming gives each signer of each task its matrix `W`, so that committees may share matrices. The
naming must suit every task, so names by index serve only when the first honest party of each committee has an index
that no corrupt party has. The proof for many keys in proofs/moulin-unaided.md guesses the key generation instead (Game 4 and Lemma 4). -/
def ClaimShared : Prop := ∀ (G : Setup) (α : Type) (K : Rest G α) (ρ : Rules G) (ν : Naming G)
  (A : K.I × Crs ν.N → Prog (Move K.face) Move.Reply α), G.Ok → ν.Ok → ρ.Ok → let P := K.after ρ.lay
  (game ν ρ P).chance A ≤
    trapdoorTerms ν ρ P A + soundnessError ρ.nb + factor ρ.nb * (hidingTerms ν ρ P A + P.ideal.chance ((Shared.simulator ν ρ).run A))
/-- At `2^64` runs the soundness term is under `2^-66`, the factor under 1.0003, and the tails inside the hiding terms
under `2^-71`. -/
def Numbers : Prop := ∀ n ≤ 2 ^ 64, soundnessError n ≤ 1 / 2 ^ 66 ∧ factor n ≤ 1.0003 ∧ (n : ℝ) * 2 ^ (-135 : ℝ) ≤ 1 / 2 ^ 71
end MoulinUnaided.Engine
