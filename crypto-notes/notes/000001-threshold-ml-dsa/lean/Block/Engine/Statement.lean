import Block.Engine.Statement.Shared
/-! # The lattice engine with blocks beside shorter sessions

A block of unaided Moulin (`specs/moulin-block.md`) prepares 238 attempts in one session of the engine. Such a session
exceeds the caps of `MoulinUnaided.Engine.Claim`, and constants of the engine change with them. This file states the engine's
theorem again for histories in which blocks run beside key generation and resharing, the shorter sessions. Each layout
says which constants its session takes (`Layout.block`). The claim holds for any choice of these flags, and so for that
of the specification, where only blocks take the new constants (`Task.isBlock`). Batches of 4 to 32 attempts are no
tasks here, so the claim does not contain `MoulinUnaided.Engine.Claim`.

The claim is a form of Theorem C′ in `proofs/block-sessions.md`, section 3, for row 0 (the ring at 164 bits). Over `nb`
runs a win in the real game is at most as likely as the trapdoor terms, plus `nb 2^-130.7`, plus `exp(nb 2^-73.8)` times
the sum of the hiding terms and the simulator's win. It differs from the bound there as section 9 of
`proofs/moulin-unaided-engine.md` lists, with the figures of this file. Beyond that list, the tails for each run are `2^-135` in place of
`2^-300`, `nb` counts the runs of all honest parties, and the public signs are treated as said below.

`specs/moulin-unaided-engine.md` explains the tests E1 to E7, the fields and the masks. A wide mask is a sum of narrow draws
with weights from the chain `a₁ = 1`, `a₂ = 6`, `aₖ₊₁ = 7 aₖ - aₖ₋₁`, and perhaps one last weight. The party's code and the
solvers' code (`Scene.formed`) read the same masks.

| | Shorter sessions | Blocks | Where |
|-|-|-|-|
| ciphertexts | 176 | 656 | `Layout.Fits` |
| norm of the matrix of pairs | 5 | 4.2 | `normCap` |
| mask of projection 1, `ym₁` | `a₁ … a₂₁, 4 a₂₁` | `a₁ … a₂₂, ⌊3 a₂₂/5⌋` | `projMask` |
| bound in the test E2 on projection 1, `pb₁` | `17 · 2^127` | `2^133` | `projCap` |
| bits of projection 1 on the wire | 67 | 68 | not in the model |
| masks of products, `pm` | `a₁ … a₄₅` | `a₁ … a₄₅, 2 a₄₅` | `productMask` |
| masks of opening claims, `lg` | `a₁ … a₅₁` | `a₁ … a₅₁, 3 a₅₁` | `claimMask` |
| margin of their interval masks, `m_L` | `15 · 2^134` | `9 · 2^136` | `claimMargin` |
| length of an honest party's phases (simulator only) | `2^59.05` | `2^60` | `phaseCap` |

In the model three caps serve all sessions. A layout has at most 728 pairs, where the specification keeps 192 for
shorter sessions. Its program opens at most `2^23` values from round 4 on. A block opens 4.12 million by the count of
`code/calc/moulin/block.py`, and the squares of round 3 are cells of pairs, which the cap does not count. Ring-LWE under the
session's key has 657 samples in place of 177 (`forSk`). The program of a session also reads the *public signs*
(`Signs`). They are a part of toss 1. A block sums its secret signs along lines, each sign times a public one.

A session runs a public program on additively shared values modulo `P`: random values, products of two random values
and openings. It ends with one proof, the final check. The ideal functionality below hides nothing until that check.
The adversary names every value of the session, the shares of honest parties among them, and the functionality only
tests that this account is consistent with what was opened. Then it redraws the secrets of one honest party `i₀` from
their distribution given the opened values, and hands the outputs to the protocol that follows. So a session that fails
may leak all its values. In a session that passes, an ideal adversary picks the public signs, the opened values and all
shares but those of `i₀`, and learns nothing more of the true values. The test that dealt points lie on one polynomial
is a step of the program.

The claim holds for every program that fits the caps, for every protocol that follows, and for every classical
adversary that holds the coordinator and, in each committee, fewer parties than its threshold. Committees and corrupt
parties are fixed before the game. A resharing passes only if its program takes two rounds.
A *run* is one party's part of a session. The bound names five instances of LWE with their solvers: ring-LWE in degree
16,384 with 1, 3 and 657 samples, and module-LWE of rank 6 in degree 1,024 with 6 and 38 samples. The moduli have 164
and 68 bits, and the errors have deviation 3.2. Each solver runs the
adversary once. With `n` parties in all committees, `h` of them honest, there are `2 nb (h + 3)` terms for `nb` runs and
`32 n` terms for the trapdoors. So `2^64` runs give `2^66.6` terms of ring-LWE and `2^65 h` of module-LWE. The factor
exceeds 1 by `2^-9.8` at `2^64` runs and by `2^-21.8` at `2^52`, which a game of decision loses as an added term.

*The public signs.* The account lists them, and the functionality does not test how they were drawn. So it is weaker
than the one in section 6 of `proofs/moulin-unaided.md`, which is given the totals of the tosses. The simulator is written out, and it names the toss that
`i₀` drew. A bound on the last term of the claim must use this, since the signing layer needs uniform and fresh signs,
and its bound does not cover an ideal adversary that picks them. That step is a part of Theorem B′ of `proofs/block-sessions.md`. It is
not here, and neither is the map from these bytes to the signs of lines. A block starts and shows toss 1 with no call to the later
protocol, and the model sets no cap on such blocks, where the specification takes a cap of `2^52` for a key, and `proofs/block-sessions.md` also one of `2^56` at weaker figures.
`Block/Joined` has the step, the map and the cap.
*The conditional draw.* The solvers run the functionality, so they need its draw. For a program on which the draw is
hard they are no feasible programs, and the bound then says nothing. `ClaimDrawn` and `ClaimSharedDrawn` put a written
program in its place. The conditional draw is itself such a program, so these two claims add something only with a
feasible one. None is given here. `Block/Joined` writes one for the specification's programs, which conditions on nothing, as
Lemma 1′(b) of `proofs/block-sessions.md` and Lemma 1(b) of `proofs/moulin-unaided-engine.md` do. No claim counts its work; Lemma 1(b) there shows polynomial time.
*Ideal here:* the nonces of runs, channels between honest parties, echo broadcast, the four coin tosses and the common random string,
whose matrices are uniform and not expanded from a seed. The streams of toss 1 are uniform and independent, and the
model gives all honest parties of a session one value of each toss, and reads their outputs by the formulas of `i₀`.
*Named by the adversary:* the pad on the field Ko. It enters before that field is rounded, so it does not cancel in
the sum exactly. The specification takes it from a zero-share. Here the adversary names any value, in its reply to a
party's first message. It knows the streams that a party shares with corrupt parties, and it can draw those between
honest parties itself, since nothing else reads them. That this covers zero-shares is proved for histories with no block in
`MoulinUnaided.Statement.EngineOuter`, and is not carried over here.
*Not in the model:* the pads that the specification adds to openings, which cancel in sums, the derivation of a
party's coins from its long-term key, the key set of a committee, the ranges of fields in a reply, and erasure.
*Elsewhere:* the programs of a block, of key generation and of resharing as values of `Layout`, what the redraw gives on them
(Lemma 1′) and the join with the signing layer are in `Block/Joined`, for a commitment matrix at each party.
`Refine.MoulinBlock` in `ties` holds the code's calls to this model's party, on values read from streams.
*Left open:* the same join for shared matrices, and the lift to real channels, tosses and seeded matrices.
*Left out:* running time and finite precision in the solvers (they take the square root of a real matrix of dimension `2^23.5`, about
`2^70.5` steps if it is taken as dense), progress,
corruption during the game, quantum queries, identifiable abort, and copies of a party or repeated random sources. The solvers keep the oracles of the later
protocol as private oracles that are drawn as they are read. -/
open Common MoulinBlock.Engine.Shared
noncomputable section
namespace MoulinBlock.Engine
export Moulin.Engine (Fair Tossed)
open Classical Finset
variable {G : Setup} {α : Type}

/-- The protocol that follows preprocessing, as code on random oracles `Z` with a state `σ`. The adversary starts from a
value of `I` and makes calls `Q`. `takes` says whether the protocol accepts a session on this task (caps, and whether
the cited share exists). `enter` takes the outputs of a session, with a value `W` that the coordinator names, and
shows the first messages `T` after the check. `last` judges the adversary's output. -/
structure Rest (G : Setup) (α : Type) where
  (σ Z Q I W T : Type) (V : Z → Type) (R : Q → Type) (ν : (z : Z) → PMF (V z))
  (init : Prog Z V (I × σ)) (answer : (x : Q) → σ → Prog Z V (R x × σ))
  (takes : Task G → σ → Prop) (enter : W → Outputs G → σ → Prog Z V (T × σ))
  (last : α → σ → Prog Z V Bool)

/-- The outputs of a session, with shares and wide masks cut to the honest parties that run the engine. The dealt values stay for all parties if the session deals, and are 0 otherwise. -/
def honestPart (e : Outputs G) : Outputs G :=
  ⟨e.t, e.told, fun j => if j ∈ e.t.old \ G.C then e.shares j else [], if e.t.to.isSome then e.given else 0,
    fun j => if j ∈ e.t.old \ G.C then e.wide j else 0⟩

variable (K : Rest G α) (lay : Task G → Layout G)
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
and ran to the outputs `out` on the public signs and opened values that it lists, `i₀` is the first honest party, each
opened value is true on `u`, and the toss that tests the dealing came after the dealt values were named. -/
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
  (P.real ρ).chance A ≤ P.trapdoorTerms ρ A + soundnessError ρ.nb + factor ρ.nb * (P.hidingTerms ρ A + P.ideal.chance ((simulator ρ).run A))
/-- The same, where a naming gives each signer of each task its matrix `W`, so that committees may share matrices. The
naming must suit every task, so names by index serve only when the first honest party of each committee has an index
that no corrupt party has. The trapdoor terms then hold `128 / 2^294` for each set of the naming's cover. For many keys `proofs/block-sessions.md` pays a factor
for the tries of key generation instead. -/
def ClaimShared : Prop := ∀ (G : Setup) (α : Type) (K : Rest G α) (ρ : Rules G) (ν : Naming G)
  (A : K.I × Crs ν.N → Prog (Move K.face) Move.Reply α), G.Ok → ν.Ok → ρ.Ok → let P := K.after ρ.lay
  (game ν ρ P).chance A ≤
    trapdoorTerms ν ρ P A + soundnessError ρ.nb + factor ρ.nb * (hidingTerms ν ρ P A + P.ideal.chance ((Shared.simulator ν ρ).run A))
/-- At `2^64` runs the soundness term is under `2^-66`, the factor under 1.0012, and the tails inside the hiding terms
at most `2^-71`. -/
def Numbers : Prop := ∀ n ≤ 2 ^ 64, soundnessError n ≤ 1 / 2 ^ 66 ∧ factor n ≤ 1.0012 ∧ (n : ℝ) * 2 ^ (-135 : ℝ) ≤ 1 / 2 ^ 71
/-- The masks in the model have the weights of the table. -/
def Weights : Prop := let a := Moulin.Sampler.w
  projMask true = .wide 22 (3 * a 22 / 5) ∧ productMask true = .wide 45 (2 * a 45) ∧ claimMask true = .wide 51 (3 * a 51) ∧
    projMask false = .wide 21 (4 * a 21)

/-! ## A written draw

Here the final call is any written program with the right distribution, and the solvers run that program. -/

/-- A program for the final call, from the account to the first messages after the check. -/
def Draw (K : Rest G α) := K.W → Account G → Secrets → Results → K.σ → Prog K.Z K.V (K.T × K.σ)
variable {K} (R : Draw K)
/-- On a consistent account the program acts as the redraw followed by the entry of the outputs. -/
def Draw.Right : Prop := ∀ v a u out coins w T, K.takes a.t w → Consistent lay coins a u out →
  lazyT K.ν (R v a u out w) T =
    (given prior (a.Agrees u)).bind fun u' => lazyT K.ν (K.enter v (honestPart (a.entry u' out)) w) T
/-- The functionality with this program in its final call. -/
def Draw.functionality : (x : K.Call) → K.σ × Tossed G → Prog K.Z K.V (K.Reply x × K.σ × Tossed G)
  | .inr (some v, .final a u out), w => if K.takes a.t w.1 ∧ Consistent lay w.2 a u out then
      (fun r => (some r.1, r.2, w.2)) <$> R v a u out w.1 else pure (none, w)
  | x, w => K.functionality lay x w
/-- The protocol that follows, with this functionality. -/
def Draw.after : After K.face α := { K.after lay with answer := R.functionality lay }
/-- **The engine's theorem**, with solvers and an ideal game that run the written draw. -/
def ClaimDrawn : Prop := ∀ (G : Setup) (α : Type) (K : Rest G α) (R : Draw K) (ρ : Rules G)
  (A : K.I × Crs G → Prog (Move K.face) Move.Reply α), G.Ok → ρ.Ok → R.Right ρ.lay → let P := R.after ρ.lay
  (P.real ρ).chance A ≤ P.trapdoorTerms ρ A + soundnessError ρ.nb +
    factor ρ.nb * (P.hidingTerms ρ A + P.ideal.chance ((simulator ρ).run A))
/-- The same with shared matrices. -/
def ClaimSharedDrawn : Prop := ∀ (G : Setup) (α : Type) (K : Rest G α) (R : Draw K) (ρ : Rules G) (ν : Shared.Naming G)
  (A : K.I × Crs ν.N → Prog (Move K.face) Move.Reply α), G.Ok → ν.Ok → ρ.Ok → R.Right ρ.lay → let P := R.after ρ.lay
  (Shared.game ν ρ (K.after ρ.lay)).chance A ≤ Shared.trapdoorTerms ν ρ P A + soundnessError ρ.nb +
    factor ρ.nb * (Shared.hidingTerms ν ρ P A + P.ideal.chance ((Shared.simulator ν ρ).run A))
end MoulinBlock.Engine
