import Freshet.Dealing.Statement.Joined
/-! # Freshet: what the game and the solvers call

The joined bound (`Dealing.Statement.Joined`) names three kinds of solvers: `toEuf` against an identity key, and `toKey` and
`toSis` around the reductions to the core. Each runs the adversary once. This file counts their calls, and those of the game
for one move. It counts calls and no steps, and the game's file says where calls and work part. The reads and draws of the
tables that `toViews`, `toCore` and `embed` keep for themselves are no calls and are not counted. A first request for spares
or masters can make `toViews` draw up to `N Λ` lots.

The reductions also search data that they hold, with no call. `toViews` takes the least key of a table (`Setting.owner`,
`Setting.Within`), the first opening in its commitment table that gives a digest (`padAt`), and the first session that holds
the card's key (`served`). Each of these is one pass over the entries that the reduction holds, and for `served` the
sessions that were opened suffice, at most `qm` of them. Each vote and the end run `Names.place` and `Names.body`, one pass over the block's bytes.
The layers `Showing.toBase` and `Unnumbered.toNumbered` keep tables of their own, and their claims state their calls.
Where a definition still picks a value by choice, one value fits in a valid setting: the held deal and plan (`Agree`), a
decoded row, and a party's place on the card.

* `MoveCalls`: what the game calls for one move of the adversary.
* `EufCounts`: the calls of `H` and the requests for signatures of `toEuf`, which name the instance of EUF-CMA in `forged`.
* `ViewsMoves`: the moves of `toViews` that `Counts` leaves out.
* `SolverCalls` and `LateCalls`: the calls of `H` of each solver of MLWE and of SelfTargetMSIS, in both forms of the bound.
* `FiniteData`: the size of a deal, and the keys that the table of an honest party fills. -/
noncomputable section
namespace Freshet.Dealing
open Common ShortLived Classical Finset Function

variable {G : Setting}
/-- The most calls of oracles other than `H` for one request to an honest process. It is 23,490 at 25 parties with one key a
session, and 335,070 with 16 keys. -/
def Setting.perAsk (G : Setting) : ℕ := 2 * (G.N + 2) * (G.Λ + 2)
/-- The host's calls of `H`. -/
def callsH : Point G ⊕ Party G × Bytes → Bool | .inl (.h _) => true | _ => false
/-- Its calls of the other oracles. -/
def callsOther : Point G ⊕ Party G × Bytes → Bool | .inl (.h _) => false | .inl _ => true | .inr _ => false

/-- **One move.** For a call of the adversary the game makes at most one call. For any other move it makes at most four
calls of `H`, `perAsk` calls of the other oracles and one request for a signature. And `perAsk` is at most `perMove`, the
count that the loss of the dealing takes. -/
def MoveCalls : Prop := ∀ G : Setting, G.perAsk ≤ G.perMove ∧
  (∀ (a : Rho × Mat) (z : Point G) (s : State G), (host a (.call z) s).Calls (fun _ => true) 1) ∧
  ∀ (a : Rho × Mat) (x : Move G) (s : State G),
  (host a x s).Calls callsH (if x.isHash then 1 else 4) ∧
  (host a x s).Calls callsOther (if x.isHash then 1 else G.perAsk) ∧
  (host a x s).Calls Sum.isRight (if x.isHash then 0 else 1)

/-- **What `toEuf` asks**, for an adversary with at most `qh` calls of oracles and `qm` other moves. It calls `H` once for
each call, at most `max w 4` times for each other move (a signature under another party's key, or a finalize vote) and `N w`
times for the identity keys. It asks for at most `qm` signatures. The other oracles are its own tables, and the run that
it plays reads them at most `qh + qm perAsk` times. -/
def EufCounts : Prop := ∀ (G : Setting) (w : ℕ), G.SchemeCalls w → ∀ (𝒜 : Adversary G) (qh qm : ℕ),
  (∀ i, (𝒜 i).Calls Move.isHash qh) → (∀ i, (𝒜 i).Calls (fun x => !Move.isHash x) qm) →
  (∀ i pk, (toEuf 𝒜 i pk).Calls Sum.isLeft (qh + qm * max w 4 + G.N * w) ∧ (toEuf 𝒜 i pk).Calls Sum.isRight qm) ∧
  ∀ a pub, ((𝒜 (a, pub)).serve (host a) .empty).Calls callsOther (qh + qm * G.perAsk)

/-- **The other moves of `toViews`.** Beside calls and votes (`Counts`), the reduction makes at most
`U (K L + 2 K) + K qm` moves in the views game: `deal` once for each view, `key` and `table` once for each key, and `entry`
for each key of the session at a request for a table. The count takes all sessions as opened, whatever `qm` is. -/
def ViewsMoves : Prop := ∀ (G : Setting) (𝒜 : Adversary G) (qm : ℕ), (∀ i, (𝒜 i).Calls (fun x => !Move.isHash x) qm) →
  ∀ a, (toViews 𝒜 a).Calls (fun m => !(m.isH || m.isG || m.isVote)) (G.U * (G.K * G.L + 2 * G.K) + G.K * qm)

/-- **What the lattice solvers call.** For each key and guess of a nonce, the solver of MLWE makes at most
`coreCalls + 8 L + 9` calls of `H`, and the solver of SelfTargetMSIS at most `coreCalls + 8 L + 3`. -/
def SolverCalls : Prop := ∀ (G : Setting) (w : ℕ), G.SchemeCalls w → ∀ (W : Widths) (o₀ : G.views.S.Off) (𝒜 : Adversary G)
  (qh qm : ℕ), (∀ i, (𝒜 i).Calls Move.isHash qh) → (∀ i, (𝒜 i).Calls (fun x => !Move.isHash x) qm) →
  ∀ (j : ℕ) (guess : Option ℕ) (a : Rho × Mat) (t : Vec 6 Fq),
  (toKey W (Core.embedWith o₀ guess (Views.toCore j (toViews 𝒜))) a t).Calls (fun _ => true)
    (G.coreCalls w qh qm + 8 * G.L + 9) ∧
  (toSis W (Core.embedWith o₀ guess (Views.toCore j (toViews 𝒜))) a t).Calls (fun _ => true)
    (G.coreCalls w qh qm + 8 * G.L + 3)
/-- **The same in the second form** (`UnforgeableLate`): each solver makes at most `coreCalls + 4 L + 6` calls of `H`. -/
def LateCalls : Prop := ∀ (G : Setting) (w : ℕ), G.SchemeCalls w → ∀ (W : Widths) (𝒜 : Adversary G) (qh qm : ℕ),
  (∀ i, (𝒜 i).Calls Move.isHash qh) → (∀ i, (𝒜 i).Calls (fun x => !Move.isHash x) qm) →
  ∀ (j : ℕ) (a : Rho × Mat) (t : Vec 6 Fq),
  (Core.Late.toKey W (Views.toCore j (toViews 𝒜)) a t).Calls (fun _ => true) (G.coreCalls w qh qm + 4 * G.L + 6) ∧
  ∀ guess, (Core.Late.toSis W guess (Views.toCore j (toViews 𝒜)) a t).Calls (fun _ => true) (G.coreCalls w qh qm + 4 * G.L + 6)

/-- **Finite data.** A deal holds a set of parties and, for each dealer, a header digest, `N (reps + repsE)` scores, `Λ` lot
digests and `K + ny + 1` numbers of lots, which the count of all deals shows. There are finitely many plans, and finitely
many submissions with given further bytes. The table that an honest party hashes has no entry outside the `K` keys of its
session. -/
def FiniteData : Prop := ∀ G : Setting, Nat.card (Deal G) = 2 ^ G.N *
    (256 ^ 64 * Common.q ^ (G.N * (G.reps + G.repsE)) * (256 ^ 64) ^ G.Λ * G.Λ ^ (G.K + (G.ny + 1))) ^ G.N ∧
  Finite (Plan G) ∧
  (∀ (x : Bytes) (y : Party G → Bytes), Finite {s : Submission G // s.extra = x ∧ ∀ l, (s.held l).extra = y l}) ∧
  ∀ κ entries (j : ℕ), j < G.offset κ ∨ G.offset κ + G.K ≤ j → G.ents κ entries j = fun _ => none
end Freshet.Dealing
