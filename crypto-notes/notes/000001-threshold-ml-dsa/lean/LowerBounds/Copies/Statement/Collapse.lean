import Common.Oracle
/-! # The collapse: live parties form a signer of their own

Let signing be safe against `f` corrupt parties under any delays, and let it finish beside silent parties. An attacker may
follow the protocol up to any time and then delay all parties outside a set `L` for ever. From then on the parties of `L`, grouped
into blocks, are a protocol of their own, whose dealer hands out the states of that time. This file writes that protocol
out. An attack on it is an attack on the first protocol, and it signs whenever the first does beside the silent parties. -/
noncomputable section
namespace LowerBounds.Copies.Collapse
open Classical Common Function

/-- A signing protocol among the parties `ι`, who may call the oracles `O`. A value of `X` is a message with a signature. An input
may tell a party to approve a message, and the set-up may count some messages as approved already. -/
structure Protocol (O : Type) (RO : O → Type) (ι Pub X : Type) where
  (St In Out : Type)
  setup : Prog O RO (Pub × (ι → St))
  step : ι → In → St → Prog O RO (Out × St)
  valid : Pub → X → Prog O RO Prop
  approves : In → X → Prop
  excused : Pub → X → Prop

namespace Protocol
variable {O ι κ Pub X ρ : Type} {RO : O → Type} (P : Protocol O RO ι Pub X)

/-- The answers to the moves of the network: an oracle's value, or the output of a party if it answers. -/
abbrev Reply : O ⊕ ι × P.In → Type := Two RO fun _ => Option P.Out
/-- The network with the coordinators. It calls oracles and hands inputs to parties, in any order. -/
abbrev Network (α : Type) := Prog (O ⊕ ι × P.In) P.Reply α
/-- An attacker is a network that starts from the public data and the states of the corrupt parties. -/
abbrev Attacker := Pub → (ι → Option P.St) → P.Network X

/-- How a move is answered. The parties `off` take no step. The game keeps the states and the inputs that were served. -/
def answer (off : Set ι) : (x : O ⊕ ι × P.In) → (ι → P.St) × List P.In → Prog O RO (P.Reply x × (ι → P.St) × List P.In)
  | .inl o, g => (·, g) <$> call o
  | .inr (i, m), g => if i ∈ off then pure (none, g) else
      (fun r => (some r.1, update g.1 i r.2, m :: g.2)) <$> P.step i m (g.1 i)

/-- The chance that an attacker with the corrupt parties `C` gives a valid signature on a message that was not approved. -/
def forges (E : Env O RO) (C : Set ι) (A : P.Attacker) : ℝ := E.Pr do
  let (pub, st) ← P.setup
  let (x, g) ← (A pub fun i => if i ∈ C then some (st i) else none).serve (P.answer C) (st, [])
  pure ((← P.valid pub x) ∧ ¬ P.excused pub x ∧ ∀ m ∈ g.2, ¬ P.approves m x)

/-- The chance that a network gives a valid signature, with nobody corrupt. -/
def signs (E : Env O RO) (A : Pub → P.Network X) : ℝ := E.Pr do
  let (pub, st) ← P.setup
  let (x, _) ← (A pub).serve (P.answer ∅) (st, [])
  P.valid pub x

/-! The network `early` runs first, with all parties following the protocol, and keeps a record of type `ρ`. Then each party
`i` joins the block `block i`, or falls silent if that is `none`. -/
variable (early : Pub → P.Network ρ) (block : ι → Option κ)

/-- The chance that the network `late` gives a valid signature after the early run, beside the silent parties. -/
def signsLate (E : Env O RO) (late : Pub × ρ × List P.In → P.Network X) : ℝ := E.Pr do
  let (pub, st) ← P.setup
  let (r, g) ← (early pub).serve (P.answer ∅) (st, [])
  let (x, _) ← (late (pub, r, g.2)).serve (P.answer {i | block i = none}) (g.1, [])
  P.valid pub x

/-- The protocol of the blocks. Its dealer plays the set-up and the early run, publishes the record, and gives each block the
states of its parties. A block runs the code of the party that an input names. Keys and verifier are unchanged, and
messages that were approved early stay approved. -/
abbrev blocks : Protocol O RO κ (Pub × ρ × List P.In) X where
  St := ι → Option P.St
  In := ι × P.In
  Out := Option P.Out
  setup := do
    let (pub, st) ← P.setup
    let (r, g) ← (early pub).serve (P.answer ∅) (st, [])
    pure ((pub, r, g.2), fun b i => if block i = some b then some (g.1 i) else none)
  step _ m s := match s m.1 with
    | some t => (fun r => (some r.1, update s m.1 (some r.2))) <$> P.step m.1 m.2 t
    | none => pure (none, s)
  valid p := P.valid p.1
  approves m := P.approves m.2
  excused p x := P.excused p.1 x ∨ ∃ m ∈ p.2.2, P.approves m x

/-- The parties of the blocks `B`. -/
def held (block : ι → Option κ) (B : Set κ) : Set ι := {i | ∃ b ∈ B, block i = some b}

/-- In the early run the reduction runs the code of its own parties, passes other moves on, and notes each input. -/
def follow : (x : O ⊕ ι × P.In) → (ι → Option P.St) × List P.In → P.Network (P.Reply x × (ι → Option P.St) × List P.In)
  | .inl o, k => (·, k) <$> call (R := P.Reply) (.inl o)
  | .inr (i, m), k => match k.1 i with
    | some t => (fun r => (some r.1, update k.1 i (some r.2), m :: k.2)) <$>
        (P.step i m t).via fun o => call (R := P.Reply) (.inl o)
    | none => (fun y => (y, k.1, m :: k.2)) <$> call (R := P.Reply) (.inr (i, m))

/-- Later it hands an input for an honest block to the party that the input names. Silent parties get nothing. -/
def toParty (B : Set κ) : (x : O ⊕ κ × ι × P.In) → P.Network ((P.blocks early block).Reply x)
  | .inl o => call (R := P.Reply) (.inl o)
  | .inr (b, i, m) => if b ∈ B then pure none else
      if block i = some b then some <$> call (R := P.Reply) (.inr (i, m)) else pure (some none)

/-- The reduction: it holds the parties of the blocks `B`, follows the early run, and then runs the attacker `A` once. -/
def reduce (B : Set κ) (A : (P.blocks early block).Attacker) : P.Attacker := fun pub st => do
  let (r, k) ← (early pub).serve P.follow (st, [])
  (A (pub, r, k.2) fun b => if b ∈ B then some fun i => if block i = some b then k.1 i else none else none).via
    (P.toParty early block B)

/-- A move of the late network, as a move among blocks. -/
def toBlock : (x : O ⊕ ι × P.In) → (P.blocks early block).Network (P.Reply x)
  | .inl o => call (R := (P.blocks early block).Reply) (.inl o)
  | .inr (i, m) => match block i with
    | some b => Option.join <$> call (R := (P.blocks early block).Reply) (.inr (b, i, m))
    | none => pure none
end Protocol

/-- **The collapse.** For each early run and each grouping, with any oracles: an attacker that holds the blocks `B` forges no
more often than the reduction that holds their parties, and the blocks sign at least as often as the live parties do
beside the silent ones. -/
def Collapses : Prop :=
  ∀ (O ι κ Pub X ρ : Type) (RO : O → Type) (P : Protocol O RO ι Pub X) (early : Pub → P.Network ρ) (block : ι → Option κ)
    (E : Env O RO),
    (∀ B A, (P.blocks early block).forges E B A ≤ P.forges E (Protocol.held block B) (P.reduce early block B A)) ∧
    ∀ late, P.signsLate early block E late ≤ (P.blocks early block).signs E fun p => (late p).via (P.toBlock early block)

/-- **How many blocks.** A set `L` of `T > f` live parties splits into `⌊T / (T - f)⌋` blocks such that all blocks but any one hold
at most `f` parties. So these blocks form a signer with all but one corrupt. If `f` of `N` parties are silent and
`2 f < N ≤ 3 f`, there are two blocks or more, and at `N = 2 f + 1` each live party is a block. -/
def BlockCount : Prop :=
  (∀ (ι : Type) (L : Finset ι) (f : ℕ), f < L.card → ∃ block : ι → Option (Fin (L.card / (L.card - f))),
    (∀ i, block i ≠ none ↔ i ∈ L) ∧ ∀ b, (Protocol.held block {b}ᶜ).ncard ≤ f) ∧
  ∀ N f : ℕ, 2 * f < N → N ≤ 3 * f →
    2 ≤ (N - f) / (N - f - f) ∧ (N = 2 * f + 1 → (N - f) / (N - f - f) = N - f)
end LowerBounds.Copies.Collapse
