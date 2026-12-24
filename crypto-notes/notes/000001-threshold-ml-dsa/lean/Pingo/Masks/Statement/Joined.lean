import Pingo.Masks.Statement.Hidden
import Pingo.Bound.Statement.Figures

/-! # Pingo, Game 5: from the table of entries to the hop of the theorem

The chain of games asks for Game 5 in the form `Bound.Masked`, and it reads the sure total off Table 2 and off counts of blocks
and pools. This file joins these ends. `Priced` bounds the pieces and squares of a block and of a pool. `Counted` leads from a
ledger by blocks and pools, drawn up at the end of each path, to the premise `Keeps`. `Hop` and `HopFromStreams` lead from
`Keeps` to the hop, and `OnRow` puts these steps together on the rows. That honest entries meet the table, and that the calls
of Game 4 fall into at most `Q_s` blocks and `Q_p` pools with these numbers of provers, are premises. -/
noncomputable section
namespace Pingo.Masks
open Common Finset Function Classical
variable {Q X α σ : Type} {R : Q → Type}

/-- The entries `u` are among those of at most `min(T', T - f)` proofs on one kept piece, or of `T'` proofs on two, and each proof
meets Table 2. -/
def IsBlock (ρ : Coin.Row) (u : Multiset Entry) : Prop :=
  ∃ (two : Bool) (n : ℕ) (known : Fin n → Fin 13 → ℤ) (s : Fin n → Relation.Shared ℤ),
    (∀ i, Squares.Table (known i) (s i)) ∧ n ≤ (if two then ρ.active else min ρ.active (ρ.T - ρ.f)) ∧
    u ≤ ∑ i, ∑ e, {Bound.proofEntry (known i) (s i) two e}

/-- The entries `u` are among those of at most `T - f` signers on one kept piece, or of `T` signers on two, each with one `κ` for
each active set, and the squares of each `κ` sum to at most `B̃²/49`. -/
def IsPool (ρ : Coin.Row) (u : Multiset Entry) : Prop :=
  ∃ (two : Bool) (n : ℕ) (κ : Fin n → Fin (Bound.turns ρ) → Fin 128 → ℤ),
    (∀ i s, ∑ j, (κ i s j : ℝ) ^ 2 ≤ (ρ.Bt : ℝ) ^ 2 / 49) ∧ n ≤ (if two then ρ.T else ρ.T - ρ.f) ∧
    u ≤ ∑ i, ∑ s, ∑ j, {Bound.kappaEntry (κ i s) two j}

/-- The entries have at most `n` kept pieces, and their squares sum to at most `x`. -/
def Within (n : ℕ) (x : ℝ) (u : Multiset Entry) : Prop := (u.map Entry.pieces).sum ≤ n ∧ (u.map Entry.square).sum ≤ x

/-- **The prices of a block and of a pool**, in kept pieces and in squares. -/
def Priced : Prop := ∀ (ρ : Coin.Row) (u : Multiset Entry),
  (IsBlock ρ u → Within (2 * (ρ.active * Bound.entries)) (Bound.sBlock ρ) u) ∧
  (IsPool ρ u → Within (2 * (ρ.T * Bound.turns ρ * 128)) (Bound.sPool ρ) u)

/-- At the end of each path, the list of all calls for masked entries meets `ok`. The list `l` holds the calls so far. -/
def Logs (h : (x : Q) → σ → PMF (R x × σ)) (ok : List X → Prop) : Masking Q R X α → σ → List X → Prop
  | .ret _, _, l => ok l
  | .draw p k, s, l => ∀ b ∈ p.support, Logs h ok (k b) s l
  | .ask (.inl x) k, s, l => ∀ r ∈ (h x s).support, Logs h ok (k r.1) r.2 l
  | .ask (.inr c) k, s, l => ∀ v, Logs h ok (k v) s (c :: l)

/-- Each shift of the list is in range, and the calls can be sorted into at most `Qs` groups whose entries meet `block` and at
most `Qp` groups whose entries meet `pool`. -/
def Booked (entry : X → Entry) (Qs Qp : ℕ) (block pool : Multiset Entry → Prop) (l : List X) : Prop :=
  (∀ c ∈ l, |(entry c).D| ≤ 2 ^ ((entry c).m + 4)) ∧ ∃ B B' : List (Multiset Entry),
    (l.map entry : Multiset Entry) = B.sum + B'.sum ∧ B.length ≤ Qs ∧ B'.length ≤ Qp ∧ (∀ u ∈ B, block u) ∧ ∀ u ∈ B', pool u

/-- **Counts of blocks and pools give the sure total.** -/
def Counted : Prop := ∀ (Q : Type) (R : Q → Type) (X σ α : Type) (entry : X → Entry) (h : (x : Q) → σ → PMF (R x × σ))
  (p : Masking Q R X α) (s : σ) (Qs Qp n n' : ℕ) (x x' : ℝ), 0 ≤ x → 0 ≤ x' →
  Logs h (Booked entry Qs Qp (Within n x) (Within n' x')) p s [] → Keeps entry h p s (Qs * n + Qp * n') (Qs * x + Qp * x')

/-- **The hop of the chain**, with fresh pieces. -/
def Hop : Prop := ∀ (Q : Type) (R : Q → Type) (X : Type) (entry : X → Entry) (E : Env Q R) (p : Masking Q R X Prop) (N : ℕ)
  (t : Bound.Terms), 2 ≤ t.α₁ → t.α₁ ≤ 2 ^ 12 → J ≤ t.J → (N : ℝ) ≤ 2 ^ (77.6 : ℝ) →
  (∀ s ∈ E.start.support, Keeps entry E.answer p s N (t.Qs * t.sBlock + t.Qp * t.sPool)) →
  Bound.Masked t ((masked E fun c => (entry c).real).law p) ((masked E fun c => (entry c).ideal).law p)

/-- **The hop of the chain**, from pieces in streams. -/
def HopFromStreams : Prop := ∀ (Q : Type) (R : Q → Type) (G X : Type) [Fintype G] (L : ℕ) (P : Layout G X L) (E : Env Q R)
  (p : (G → Stream) → Reading Q R X Prop) (N : ℕ) (t : Bound.Terms),
  2 ≤ t.α₁ → t.α₁ ≤ 2 ^ 12 → J ≤ t.J → (N : ℝ) ≤ 2 ^ (77.6 : ℝ) →
  (∀ st, ∀ s ∈ E.start.support,
    P.Once E.answer (p st) s ∅ ∧ Keeps P.entry (P.plain E).answer (p st) s N (t.Qs * t.sBlock + t.Qp * t.sPool)) →
  Bound.Masked t (P.real E p) (P.fresh E Entry.ideal p)

/-- **The hop on a row**, from single use and a ledger by blocks and pools that meet Table 2 and the bound on `κ`. The count
of kept pieces and the sure total are no premises here. -/
def OnRow : Prop := ∀ ρ ∈ Coin.rows, ∀ (t : Bound.Terms) (Q : Type) (R : Q → Type) (G X : Type) [Fintype G] (L : ℕ)
  (P : Layout G X L) (E : Env Q R) (p : (G → Stream) → Reading Q R X Prop),
  t.OnRow ρ → t.sBlock = Bound.sBlock ρ → t.sPool = Bound.sPool ρ → 2 ≤ t.α₁ → t.α₁ ≤ 2 ^ 12 →
  (∀ st, ∀ s ∈ E.start.support, P.Once E.answer (p st) s ∅ ∧
    Logs (P.plain E).answer (Booked P.entry t.Qs t.Qp (IsBlock ρ) (IsPool ρ)) (p st) s []) →
  Bound.Masked t (P.real E p) (P.fresh E Entry.ideal p)

end Pingo.Masks
