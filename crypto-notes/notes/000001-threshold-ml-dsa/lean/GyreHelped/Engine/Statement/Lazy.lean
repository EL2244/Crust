import Common.Tools.Same
import GyreHelped.Engine.Statement.Claims
/-! # The engine's simulator draws its table as it reads it

The simulator `toBare` of `GyreHelped.Engine.Statement.Claims` draws its whole table at the start, with a place for each
name that a batch could take. This file writes the same simulator on *cells* that it draws when it first reads them, and
states the engine's bounds for it.

**Cells.** A signing batch has one cell, which holds the streams of its takes between helpers at their *low* places: the first
`2^27` numbers of the three uses of a batch. A run has one cell, which holds its holders' keys, its helpers' blinds and the streams
of its key generation at their *near* places: the first `2^30` numbers of each use, with levels up to `M`. For each move the simulator
reads at most one cell of each kind, those that the move and the public part of its state name (`batchOf`, `runOf`), and only if an
honest party has joined that batch or started key generation in that run. It then answers as `toBare` does, on the table that
shows these two cells under every name and is zero at all other places (`tableOf`).

**Claims.** `Same`: the two simulators have one distribution under every host. `Reads`: against an adversary with `a` moves other
than calls of the two hashes, the simulator makes at most `2a` reads of cells. `Started`: these reads meet at most one cell for each
move that starts a batch or a key generation at a party, and a cell is drawn once. `Small`: a batch's cell holds at most
`24 M² 2^27` field elements, and a run's at most `8 (M + N)² (M + 8) 2^30 + 3124 N + 16 M`. `Unforgeable`, `Unforgeable65` and `Asks` are the
claims of these names for the engine, with this simulator inside each forger and distinguisher. The counts of `Started` take in
all parties, and are no premise of these bounds, whose counts take in the least honest helper alone. One party's start of a key
generation can draw a whole run's cell, so `2^79`, `2^72` and `2^63` such starts pass `2^128` values at the three sizes below, where the
caps on runs and processes allow them.

**Figures.** At `M = N = 25`, 128 and 1,024 a batch's cell holds under `2^41`, `2^46` and `2^52` values, and a run's under `2^50`, `2^57` and
`2^66`, whatever the caps on runs, processes and places. So `2^64` batches and `2^32` key generations, each started at every party, draw
under `2^110`, `2^117` and `2^126` values. The whole table has over `2^216` at 25 helpers with room for 50 processes. An honest batch at
25 helpers reads about `2^32` places at most, so a cell is larger than the parties' own reads.

**What else a solver draws.** No claim of this file counts draws: code that drew the whole table would also meet `Same` and `Reads`.
`GyreHelped.Engine.Statement.Draws` counts the simulator's draws in bits, and `GyreHelped.Engine.Statement.Solvers` those of
each solver. An entry of the private oracles (`Oracle.law`) is drawn when first read and holds at
most `N` shares or messages, and round 3 draws one seed. The layers above the simulator (`Bare.toLayer`, `Layer.toOnline`,
`Online.toWrapped`, `Online.lieTest`, `prep` and `Ladder.widenM`) draw a key, a widening or `N` shares of a key at the start, and else
values for one attempt or one call at a time, in loops with a cap. The longest is the coin `Gyre.Online.asks`, with `208 L` rounds of up
to `L` passes. Work is not counted: as written, lists are scanned and a plan is replayed from its view. -/
noncomputable section
namespace GyreHelped.Engine.Lazy
open Classical Finset Function Common
open scoped BigOperators
variable {p : Setup} {L : Layer.LockField}

/-! ## Cells -/

/-- A low place of a stream: a use of a batch (random sharings, covers, pads) with a number below `2^27` (`Deal.place`). -/
def Low (x : ℕ) : Prop := x.unpair.1 ≤ 2 ∧ x.unpair.2 < 2 ^ 27
/-- A near place of a stream: a use of a batch, a form or a mask, or a level up to `M`, with a number below `2^30`. -/
def Near (p : Setup) (x : ℕ) : Prop := x.unpair.1 ≤ p.M + 7 ∧ x.unpair.2 < 2 ^ 30
/-- The places of a batch's cell: the take, the helper that deals, the helper that takes, and a low place. -/
abbrev Seat (p : Setup) := Fin 8 × Fin p.M × Fin p.M × {x : Fin p.len // Low x}
/-- The places of streams in a run's cell: the take, the party that deals, the party that takes, and a near place. -/
abbrev Spot (p : Setup) := Fin 8 × Role p × Role p × {x : Fin p.len // Near p x}
/-- What a run's cell holds: the streams of its key generation, its holders' keys and its helpers' blinds. -/
abbrev Keys (p : Setup) (L : Layer.LockField) := (Spot p → Fq) × (Fin p.N × Fin L.ℓ → L.F) × (Fin p.M × Fin 16 → Fq)
/-- A cell: a signing batch, or a run's key generation. -/
abbrev Cell (p : Setup) := Rid p ⊕ Run p
abbrev Cell.Value (L : Layer.LockField) : Cell p → Type := Two (fun _ => Seat p → Fq) fun _ => Keys p L
/-- Each cell is uniform. -/
def Cell.law : (c : Cell p) → PMF (c.Value L) | .inl _ => unif (Seat p → Fq) | .inr _ => unif (Keys p L)
/-- The table that shows `b` under the name of every signing batch and `k` under every run, and is zero at all other places. -/
def tableOf (b : Seat p → Fq) (k : Keys p L) : Table p L :=
  (fun
    | (_, .inl _, j, .inl x, .inl y, i) => if h : Low i then b (j, x, y, ⟨i, h⟩) else 0
    | (_, .inl _, _) => 0
    | (_, .inr _, j, x, y, i) => if h : Near p i then k.1 (j, x, y, ⟨i, h⟩) else 0,
    fun s => k.2.1 s.2, fun s => k.2.2 s.2)

/-- The process that a move steps, if any. -/
def stepped : Move p L → Option PId
  | .deal n _ | .take n .. | .send n | .shown n _ | .echo n | .pass n | .lists n _ | .sealed n _ | .toss n => some n
  | _ => none
/-- The signing batch that batch process `n` has joined, if any. -/
def joined (s : State p L) (n : ℕ) : Option (Rid p) := (s.batches[n]?).bind fun x => x.nonces.map fun ns => ⟨x.run, x.task, ns⟩
/-- The signing batch that a move names: that of the process that steps or hands off, or that of the attempt. -/
def batchNamed (s : State p L) : Move p L → Option (Rid p)
  | .handoff n .. => joined s n
  | .round1 a .. | .round2 a .. | .round3 a .. => some a.1.rid
  | mv => (stepped mv).bind (Sum.elim (joined s) fun _ => none)
/-- The run that a start of a batch, a take of a label or a round names, or that of the process that steps in key generation or hands off. -/
def runNamed (s : State p L) : Move p L → Option (Run p)
  | .start _ r _ => some r
  | .handoff n .. => (s.batches[n]?).map (·.run)
  | .accept _ lab _ => some lab.rid.run
  | .round1 a .. | .round2 a .. | .round3 a .. => some a.1.rid.run
  | mv => (stepped mv).bind (Sum.elim (fun _ => none) fun n => (s.keys[n]?).map (·.run))
/-- The batch whose cell a move reads: the one that it names, if some process has joined it. -/
def batchOf (s : State p L) (mv : Move p L) : Option (Rid p) := (batchNamed s mv).filter fun rid => ∃ n, joined s n = some rid
/-- The run whose cell a move reads: the one that `runNamed` gives, if some process of key generation runs in it. -/
def runOf (s : State p L) (mv : Move p L) : Option (Run p) := (runNamed s mv).filter fun r => ∃ x ∈ s.keys, x.run = r

/-! ## The simulator -/

section Simulator
variable (H : Bytes → Out) (expandA : Rho → Mat) (sl : Key.Slots L)
/-- The simulator's programs: calls of the bare layer and of its private oracles, and reads of cells. -/
abbrev Code (H : Bytes → Out) (expandA : Rho → Mat) (p : Setup) (L : Layer.LockField) :=
  Prog ((BareQ H expandA p L ⊕ Oracle p L) ⊕ Cell p) (Two (Two (BareR H expandA p L) Oracle.Reply) (Cell.Value L))
/-- A read of a cell. -/
def read (c : Cell p) : Code H expandA p L (c.Value L) :=
  call (R := Two (Two (BareR H expandA p L) Oracle.Reply) (Cell.Value L)) (.inr c)
/-- The answer to a move: read the two cells, if the move has them, and answer as `simAnswer` does on `tableOf` them. -/
def answer (g n : ℕ) (pk : (Rho × Mat) × Vec 6 Fq) (mv : Move p L) (z : SimState p L) :
    Code H expandA p L (mv.Reply × SimState p L) := do
  let b : Seat p → Fq ← (batchOf z.s mv).elim (pure 0) fun rid => read H expandA (.inl rid)
  let k : Keys p L ← (runOf z.s mv).elim (pure 0) fun r => read H expandA (.inr r)
  (simAnswer H expandA sl g n pk (tableOf b k) mv z).via fun x =>
    call (R := Two (Two (BareR H expandA p L) Oracle.Reply) (Cell.Value L)) (.inl x)
/-- The adversary, run once against these answers. -/
def code (g n : ℕ) (𝒜 : Adversary p L) (pk : (Rho × Mat) × Vec 6 Fq) : Code H expandA p L (Bytes × Sig) :=
  (·.1.2) <$> 𝒜.serve (answer H expandA sl g n pk) ⟨State.empty, false, 0, fun _ => none⟩
/-- **The simulator on cells**: the code, with each cell and each entry of a private oracle drawn when it is first read. -/
def toBare (g n : ℕ) (𝒜 : Adversary p L) : Bare.Forger H expandA (Name p) L p.N := fun pk =>
  aside Oracle.law (aside Cell.law (code H expandA sl g n 𝒜 pk))
/-- Passes each call on, and notes the cells that are read. -/
def noting : (x : (BareQ H expandA p L ⊕ Oracle p L) ⊕ Cell p) → Finset (Cell p) →
    Code H expandA p L (Two (Two (BareR H expandA p L) Oracle.Reply) (Cell.Value L) x × Finset (Cell p))
  | .inl x, S => (·, S) <$> call (R := Two (Two (BareR H expandA p L) Oracle.Reply) (Cell.Value L)) (.inl x)
  | .inr c, S => (·, insert c S) <$> read H expandA c
end Simulator

/-! ## The claims -/

/-- **One distribution.** Under every host, the simulator on cells has the distribution of the simulator on the whole table. -/
def Same : Prop := ∀ (p : Setup) (L : Layer.LockField) (sl : Key.Slots L) (H : Bytes → Out) (expandA : Rho → Mat)
    (𝒜 : Adversary p L) (g n : ℕ), p.Ok → L.ℓ * sl.d ≤ 3124 → ∀ pk,
  (toBare H expandA sl g n 𝒜 pk).Same (Engine.toBare H expandA sl g n 𝒜 pk)
/-- A move other than a call of the coin hash or of `G`. -/
def acts : Move p L → Bool | .coin _ | .oracle _ => false | _ => true
/-- **Few reads.** Against an adversary with at most `a` such moves, the simulator makes at most `2a` reads of cells. -/
def Reads : Prop := ∀ (p : Setup) (L : Layer.LockField) (sl : Key.Slots L) (H : Bytes → Out) (expandA : Rho → Mat)
    (𝒜 : Adversary p L) (g n a : ℕ), 𝒜.Calls acts a → ∀ pk, (code H expandA sl g n 𝒜 pk).Calls Sum.isRight (2 * a)
/-- **Cells follow starts.** Against an adversary with at most `b` moves that start a batch and `r` that start a key generation, at any
party, the simulator reads the cells of at most `b` batches and `r` runs. -/
def Started : Prop := ∀ (p : Setup) (L : Layer.LockField) (sl : Key.Slots L) (H : Bytes → Out) (expandA : Rho → Mat)
    (𝒜 : Adversary p L) (g n b r : ℕ), 𝒜.Calls (fun mv => mv matches .start ..) b → 𝒜.Calls (fun mv => mv matches .keygen ..) r →
  ∀ pk, Leaves (fun y => #y.2.toLeft ≤ b ∧ #y.2.toRight ≤ r) ((code H expandA sl g n 𝒜 pk).serve (noting H expandA) ∅)
/-- The field elements in a batch's cell and in a run's cell, at most. -/
def batchSize (M : ℕ) : ℕ := 24 * M ^ 2 * 2 ^ 27
def runSize (M N : ℕ) : ℕ := 8 * (M + N) ^ 2 * ((M + 8) * 2 ^ 30) + 3124 * N + 16 * M
/-- **Small cells.** A cell takes at most `q` to its size many values, and the figures above hold. -/
def Small : Prop :=
  (∀ (p : Setup) (L : Layer.LockField) (sl : Key.Slots L), L.ℓ * sl.d ≤ 3124 → ∀ c : Cell p,
    Finite (c.Value L) ∧ Nat.card (c.Value L) ≤ q ^ c.elim (fun _ => batchSize p.M) fun _ => runSize p.M p.N) ∧
  ∀ x ∈ [(25, 41, 50, 110), (128, 46, 57, 117), (1024, 52, 66, 126)], batchSize x.1 < 2 ^ x.2.1 ∧ runSize x.1 x.1 < 2 ^ x.2.2.1 ∧
    2 ^ 64 * x.1 * batchSize x.1 + 2 ^ 32 * (2 * x.1) * runSize x.1 x.1 < 2 ^ x.2.2.2

section Joined
open Common.Regularity
/-- **Unforgeability of the engine**, as `Engine.Unforgeable`, with the simulator on cells inside each solver. -/
def Unforgeable : Prop := ∀ (p : Setup) (lock : Layer.LockField) (sl : Key.Slots lock) (H : Bytes → Out) (expandA : Rho → Mat)
    (𝒜 : Adversary p lock) (count n Qc QG Qb Rk passes : ℕ), p.Ok → lock.ℓ * sl.d ≤ 3124 → Bounded 𝒜 Qc QG Qb Rk →
    6 ≤ passes →
  let W : World := .plain H expandA
  let B₁ (g : ℕ) := Layer.toOnline H expandA p.T (Bare.toLayer H expandA lock p.Cs (toBare H expandA sl g n 𝒜))
  let B₂ (g : ℕ) := Online.toWrapped H expandA (B₁ g)
  W.Pr (game H expandA sl count n 𝒜) ≤ ∑ g ∈ range count, (W.euf65 true passes (prep.toStock H expandA passes (B₂ g)) +
      ∑ τ ∈ range n, (W.mlwe maskKey (Online.lieTest H expandA true (B₁ g) τ) -
        W.mlwe maskKey (Online.lieTest H expandA false (B₁ g) τ) + W.mlwe maskKey (prep.test H expandA passes (B₂ g) τ)) +
      n * (𝔼 rho, min 1 (7 / 4 * fine (expandA rho))) + n / 2 ^ 299 + 2 * QG / Fintype.card lock.F) + luck p Qc Qb Rk
/-- **The same onto ML-DSA-65's own MLWE**, as `Engine.Unforgeable65`. -/
def Unforgeable65 : Prop := ∀ (p : Setup) (lock : Layer.LockField) (sl : Key.Slots lock) (H : Bytes → Out)
    (expandA : Rho → Mat)
    (𝒜 : Adversary p lock) (count n Qc QG Qb Rk passes : ℕ), p.Ok → lock.ℓ * sl.d ≤ 3124 → Bounded 𝒜 Qc QG Qb Rk →
    6 ≤ passes →
  let W : World := .plain H expandA
  let B₁ (g : ℕ) := Layer.toOnline H expandA p.T (Bare.toLayer H expandA lock p.Cs (toBare H expandA sl g n 𝒜))
  let B₂ (g : ℕ) := Online.toWrapped H expandA (B₁ g)
  W.Pr (game H expandA sl count n 𝒜) ≤ ∑ g ∈ range count, (W.euf65 true passes (prep.toStock H expandA passes (B₂ g)) +
      ∑ τ ∈ range n, (W.mlwe65 (Ladder.widenM widening (Online.lieTest H expandA true (B₁ g) τ)) -
        W.mlwe65 (Ladder.widenM widening (Online.lieTest H expandA false (B₁ g) τ)) +
        W.mlwe65 (Ladder.widenM widening (prep.test H expandA passes (B₂ g) τ))) +
      n * (𝔼 rho, min 1 (7 / 4 * fine (expandA rho))) + n / 2 ^ 299 + 2 * QG / Fintype.card lock.F) + luck p Qc Qb Rk
/-- **Signatures asked for**: each forger of the stock signer in these bounds asks for at most `n` signatures. -/
def Asks : Prop := ∀ (p : Setup) (lock : Layer.LockField) (sl : Key.Slots lock) (H : Bytes → Out) (expandA : Rho → Mat)
    (𝒜 : Adversary p lock) (n Qc QG Qb Rk passes g : ℕ), p.Ok → lock.ℓ * sl.d ≤ 3124 → Bounded 𝒜 Qc QG Qb Rk → ∀ pk,
  (prep.toStock H expandA passes (Online.toWrapped H expandA (Layer.toOnline H expandA p.T
    (Bare.toLayer H expandA lock p.Cs (toBare H expandA sl g n 𝒜)))) pk).Calls Sum.isRight n
end Joined
end GyreHelped.Engine.Lazy
