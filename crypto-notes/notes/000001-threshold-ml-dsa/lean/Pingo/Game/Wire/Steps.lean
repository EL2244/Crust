import Pingo.Game.Wire.Good

/-! # Pingo: the steps of `Follows`

`Both` relates a piece of a real step to the same piece of the mirror, on one table. Each move keeps `Good` or ends in `Broken`. -/
noncomputable section
namespace Pingo.Game
open Classical Finset Function
open Common Common.Threshold Coin Relation
variable {Γ : Family} {α β : Type}

/-- What stays fixed in a step: the table, the corrupt set, the public values, the parts, and the signer's layout and place. -/
structure Ctx (Γ : Family) where
  (g : Table Γ) (C : Finset (Party Γ)) (p : Public Γ.X) (part : Party Γ → Finset (Party Γ) → Part)
  (row : Lasting.OnLine Γ.row) (few : #C ≤ Γ.row.f)
namespace Ctx
variable (X : Ctx Γ)
/-- Code of the honest party `i` in the real game, on the resources `z`. -/
def real (i : Party Γ) (c : Code Γ α) (z : Ideal Γ) : PMF (α × Ideal Γ) :=
  fixed X.g (c.serve ((scheme Γ).link (· ∈ X.C) i) z)
/-- The real piece `r` and the mirror's piece `m` have a coupling under which the likeness ends or `Q` holds. -/
def Both (r : PMF α) (m : M Γ β) (s : Mir Γ) (L : Rec Γ) (Q : α → β → Mir Γ → Rec Γ → Prop) : Prop :=
  Coupled (fun a b => Broken X.C b.1.2 b.2 ∨ Q a b.1.1 b.1.2 b.2) 1 0 r (M.run X.g m s L)
/-- The public steps `code` on the real vault `v` and resources `z`. -/
def vaulted (Y : Layout Γ) (j : Place Γ) (code : Acts Γ α) (v : Vault Γ) (z : Ideal Γ) : PMF ((α × Vault Γ) × Ideal Γ) :=
  X.real (Y.S j) (code.serve (Vault.serve X.p.key.1.2 (X.part (Y.S j)) Y j) v) z
/-- The same steps in the mirror, in a step with the message `y` on the stage `u`. -/
def mirrored (Y : Layout Γ) (j : Place Γ) (y : Option (In Γ)) (u : Stage Γ) (msg : Bytes) (code : Acts Γ α) : M Γ α := fun s =>
  code.serve (fun | .inl c => M.oracle X.C X.p.key X.part c | .inr a => M.vault X.C X.p.key X.part Y j y u msg a) s
def Fine (c : Config (scheme Γ)) (s : Mir Γ) (L : Rec Γ) : Prop := Good X.g X.C s L X.p X.part c
/-- The move keeps the likeness, or ends it. -/
def Keeps (x : Move (scheme Γ)) : Prop := ∀ c s L, X.Fine c s L →
  X.Both (fixed X.g ((Model.static fun _ => Γ.row.f).answer x c)) (M.move X.C X.p X.part x) s L
    fun a b s' L' => a.1 = b ∧ X.Fine a.2 s' L'
end Ctx

/-- The calls that test a guess. -/
def tries : Inner Γ → Prop | .tryLeaf .. | .trySd .. | .tryTurn .. | .tryGate .. | .tryKey .. | .read .. => True | _ => False
/-- The state has changed only by calls of oracles, guesses and allowed reads: the table has grown, and the ledger has such calls in
front. -/
structure Quiet (C : Finset (Party Γ)) (s : Mir Γ) (L : Rec Γ) (s' : Mir Γ) (L' : Rec Γ) : Prop where
  record : L <:+ L'
  table : ∀ z a, s.book.table z = some a → s'.book.table z = some a
  book : s'.book = { s.book with table := s'.book.table, calls := s'.book.calls }
  ledger : ∃ l, s'.ledger = l ++ s.ledger ∧ ∀ e ∈ l, tries e.1
  reads : ∀ G c, s'.ledger.Has (.read G c) → s.ledger.Has (.read G c) ∨ ¬ Disjoint G C
  foul : s'.foul = s.foul
  truth : s'.truth = { s.truth with bad := s'.truth.bad }

/-- **A broken likeness stays broken**, records grow, and tapes stay, under each move and under FIPS 204's hash. -/
def Stays : Prop := ∀ (Γ : Family) (X : Ctx Γ) (x : Move (scheme Γ)) s L, ∀ r ∈ (M.run X.g (M.move X.C X.p X.part x) s L).support,
  L <:+ r.2 ∧ r.1.2.truth.tapes = s.truth.tapes ∧ (Broken X.C s L → Broken X.C r.1.2 r.2)
/-- **A call of an oracle** gives the value of the table and is quiet. An input under commit or pad asks that its state is shut. -/
def Calls : Prop := ∀ (Γ : Family) (X : Ctx Γ) (z : Ora Γ) s L h, ¬ s.truth.bad → Tabs X.g X.C X.p.key s L →
  Names X.g X.C X.p.key s L h → (Shut X.C s ∨ ∀ y, z = .other y → ¬ s.Hit X.C y) →
  ∀ r ∈ (M.run X.g (M.oracle X.C X.p.key X.part z) s L).support, Broken X.C r.1.2 r.2 ∨
    r.1.1 = X.g z ∧ ¬ r.1.2.truth.bad ∧ Tabs X.g X.C X.p.key r.1.2 r.2 ∧ Quiet X.C s L r.1.2 r.2 ∧
    match z with
    | .other (.fips y) => ⟨.fips y, hashOn X.g y⟩ ∈ r.2
    | z => r.1.2.book.table z = some (X.g z)
/-- **Quiet changes keep the invariants on names and desks.** -/
def Unmoved : Prop := ∀ (Γ : Family) (X : Ctx Γ) s L s' L' h, Quiet X.C s L s' L' →
  (Names X.g X.C X.p.key s L h → Names X.g X.C X.p.key s' L' h) ∧ (Shut X.C s → Shut X.C s') ∧
  (∀ n Y j u, StageOk X.g s L h n Y j u → StageOk X.g s' L' h n Y j u) ∧
  (∀ Y j pid tr b u, BlockOk X.g s L Y j pid tr b u → BlockOk X.g s' L' Y j pid tr b u) ∧
  (∀ c, Match X.C s X.p X.part c → Match X.C s' X.p X.part c)

/-- The moves, by kind. -/
def KeepsOracle : Prop := ∀ (Γ : Family) (X : Ctx Γ) z, X.Keeps (.oracle z)
def KeepsIdeal : Prop := ∀ (Γ : Family) (X : Ctx Γ), (∀ who x, X.Keeps (.ideal who x)) ∧ ∀ i, X.Keeps (.corrupt i)
def KeepsCommand : Prop := ∀ (Γ : Family) (X : Ctx Γ) i n t, X.Keeps (.step i n (.inl t))
def KeepsCoins : Prop := ∀ (Γ : Family) (X : Ctx Γ) i n y, X.Keeps (.step i n (.inr (.coins y)))
def KeepsRoots : Prop := ∀ (Γ : Family) (X : Ctx Γ) i n, X.Keeps (.step i n (.inr .roots))
def KeepsToss : Prop := ∀ (Γ : Family) (X : Ctx Γ) i n m, X.Keeps (.step i n (.inr (.toss m)))
def KeepsReady : Prop := ∀ (Γ : Family) (X : Ctx Γ) i n a, X.Keeps (.step i n (.inr (.ready a)))
def KeepsCommit : Prop := ∀ (Γ : Family) (X : Ctx Γ) i n b, X.Keeps (.step i n (.inr (.commit b)))
def KeepsReveal : Prop := ∀ (Γ : Family) (X : Ctx Γ) i n m b cm x, X.Keeps (.step i n (.inr (.reveal m b cm x)))
def KeepsScore : Prop := ∀ (Γ : Family) (X : Ctx Γ) i n b sd, X.Keeps (.step i n (.inr (.score b sd)))
def KeepsProve : Prop := ∀ (Γ : Family) (X : Ctx Γ) i n b k o, X.Keeps (.step i n (.inr (.prove b k o)))
def KeepsAnswer : Prop := ∀ (Γ : Family) (X : Ctx Γ) i n b k c o π, X.Keeps (.step i n (.inr (.answer b k c o π)))
/-- **The join of the moves**, with the first state and the verdict. -/
def Assembles : Prop := Stays → (∀ (Γ : Family) (X : Ctx Γ) x, X.Keeps x) → Follows
end Pingo.Game
