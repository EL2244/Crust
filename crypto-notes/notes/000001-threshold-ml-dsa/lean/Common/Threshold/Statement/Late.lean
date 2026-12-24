import Common.Oracle
/-! # A toy whose proof for fixed committees fails for committees named late

Parties hold secrets in `ZMod p`. With each message an honest party sends its secret `x` masked as `x + ⟨a, r⟩`, where
`a = O(label)` is a random-oracle value in `GF(p)^k` at the committee's label and `r` is fresh and uniform. If `a ≠ 0` the
mask hides `x`; if `a = 0` the secret shows. For prime `p`, a label fixed before the first query gives `a = 0` with chance
`p^-k`, so it changes any verdict by at most `p^-k`, and a guess of the secret wins with chance at most `1/p + p^-k`.

An adversary that queries `q` labels and names the first whose value is zero, or else a new label, reads the secret with
chance exactly `1/p + (1 - 1/p)(1 - (1 - p^-k)^(q+1))`. For odd `p` and `k ≥ 1` this passes `1/p + p^-k` already at
`q = 1`. No adversary does much better: one whose first part makes `q` queries wins with chance at most
`1/p + (q + 1) p^-k`. So naming the label late multiplies the term `p^-k` by at most `q + 1`, which is a loss in the
bound and not a break.

The toy stands outside the game of `Threshold`: it has labels, secrets and an oracle, and no committees. -/
noncomputable section
namespace Common.Threshold.Late
open Classical Finset Function Common

variable {p k : ℕ} [NeZero p]

/-- The oracle's value at a label. -/
abbrev Value (p k : ℕ) := Fin k → ZMod p
/-- Programs that query the oracle at labels. -/
abbrev P (p k : ℕ) := Prog ℕ fun _ => Value p k
/-- The oracle's table: the values drawn so far. -/
abbrev Table (p k : ℕ) := ℕ → Option (Value p k)
/-- The oracle's host: a label seen before keeps its value, and a new label gets a fresh uniform value. -/
def host (x : ℕ) (T : Table p k) : PMF (Value p k × Table p k) := match T x with
  | some v => .pure (v, T)
  | none => (unif (Value p k)).map fun v => (v, update T x (some v))
/-- The oracle: a random function of the labels, as `Env.random` draws it. -/
abbrev oracle (p k : ℕ) [NeZero p] : Env ℕ fun _ => Value p k := ⟨Table p k, .pure fun _ => none, host⟩
def dot (a r : Value p k) : ZMod p := ∑ i, a i * r i
/-- What an honest party sends at a label: its secret, masked. -/
def masked (ℓ : ℕ) (x : ZMod p) : P p k (ZMod p) := do
  let a ← call ℓ; let r ← sample (unif (Value p k)); pure (x + dot a r)

/-- The game with committees named late: the adversary queries, names a label, sees the masked secret and guesses it. -/
def late (A₁ : P p k ℕ) (A₂ : ℕ → ZMod p → P p k (ZMod p)) : P p k Prop := do
  let ℓ ← A₁; let x ← sample (unif (ZMod p)); let y ← masked ℓ x; let g ← A₂ ℓ y; pure (g = x)

/-- The search that queries at most `n` labels from `i` on, and names the first whose value is zero, or else the next
label. -/
def search : ℕ → ℕ → P p k ℕ
  | 0, i => pure i
  | n + 1, i => do let a ← call i; if a = 0 then pure i else search n (i + 1)

/-- **A label fixed first hides the secret**, except with chance `p^-k`: for prime `p` and any two secrets, the oracle's value
and the masked message have distributions within `p^-k` in statistical distance. -/
def Hides : Prop := ∀ (p k : ℕ) [Fact p.Prime] (x₀ x₁ : ZMod p),
  let view (x : ZMod p) : PMF (Value p k × ZMod p) := do
    let a ← unif (Value p k); let r ← unif (Value p k); pure (a, x + dot a r)
  ∀ E : Set (Value p k × ZMod p), ((view x₀).toOuterMeasure E).toReal - ((view x₁).toOuterMeasure E).toReal ≤ (p : ℝ)⁻¹ ^ k

/-- **Naming the label late reveals the secret, with this exact chance.** For prime `p`, the adversary that searches
`q` labels makes at most `q` queries and wins with chance exactly `1/p + (1 - 1/p)(1 - (1 - p^-k)^(q+1))`. The named
label's value is zero with chance `1 - (1 - p^-k)^(q+1)`, and then echoing the masked message wins. Otherwise the masked
message is uniform, and echoing it wins as a blind guess does. -/
def LateReads : Prop := ∀ (p k q : ℕ) [Fact p.Prime], (search (p := p) (k := k) q 0).Calls (fun _ => true) q ∧
  (oracle p k).Pr (late (search q 0) fun _ y => pure y) =
    (p : ℝ)⁻¹ + (1 - (p : ℝ)⁻¹) * (1 - (1 - (p : ℝ)⁻¹ ^ k) ^ (q + 1))

/-- **Naming the label late gains at most a factor.** For prime `p`, an adversary whose first part makes at most `q`
queries, and whose second part queries as it likes, wins with chance at most `1/p + (q + 1) p^-k`. The value at the named
label is zero only if one of the queried values is zero or a new value is, each with chance `p^-k`. Otherwise the masked
message is uniform and says nothing of the secret. -/
def LateBounded : Prop := ∀ (p k q : ℕ) [Fact p.Prime] (A₁ : P p k ℕ) (A₂ : ℕ → ZMod p → P p k (ZMod p)),
  A₁.Calls (fun _ => true) q → (oracle p k).Pr (late A₁ A₂) ≤ (p : ℝ)⁻¹ + (q + 1) * (p : ℝ)⁻¹ ^ k

/-- **A label named late breaks the bound for a fixed label.** For prime `p` above 2, `k ≥ 1` and `q ≥ 1`, the search
wins with chance above `1/p + p^-k`. That is the most a guess wins at a label fixed first, by `FixedSafe`, since with
uniform values in place of masked ones a guess wins with chance `1/p`. -/
def LateBeatsFixed : Prop := ∀ (p k q : ℕ) [Fact p.Prime], 2 < p → 1 ≤ k → 1 ≤ q →
  (p : ℝ)⁻¹ + (p : ℝ)⁻¹ ^ k < (oracle p k).Pr (late (search q 0) fun _ y => pure y)

/-- A game, with its adversary, that queries the oracle at labels of its choice and has honest parties send secrets,
as often as it likes and in any order. It ends with a verdict. -/
abbrev Game (p k : ℕ) := Prog (ℕ ⊕ ZMod p) (Two (fun _ => Value p k) fun _ => ZMod p) Prop
/-- A query goes to the oracle, and a party that holds the secret `x` sends `send x`. -/
def route (send : ZMod p → P p k (ZMod p)) : (c : ℕ ⊕ ZMod p) → P p k (Two (fun _ => Value p k) (fun _ => ZMod p) c)
  | .inl ℓ => call ℓ
  | .inr x => send x
/-- The game in which a party that holds the secret `x` sends `send x`. -/
def sending (send : ZMod p → P p k (ZMod p)) (G : Game p k) : P p k Prop := G.via (route send)

/-- **A label fixed first changes a verdict by at most `p^-k`.** For prime `p`, a label fixed before the game and any game,
sending each secret masked at that label changes the chance of the verdict by at most `p^-k` from sending uniform
values, which say nothing of the secrets. -/
def FixedSafe : Prop := ∀ (p k : ℕ) [Fact p.Prime] (ℓ : ℕ) (G : Game p k),
  |(oracle p k).Pr (sending (masked ℓ) G) - (oracle p k).Pr (sending (fun _ => sample (unif (ZMod p))) G)| ≤ (p : ℝ)⁻¹ ^ k

/-- The case of one message: the adversary queries, sees what `send` makes of the `n` secrets `x`, and queries again. -/
def once {n : ℕ} {σ : Type} (send : ZMod p → P p k (ZMod p)) (x : Fin n → ZMod p) (A₁ : P p k σ)
    (A₂ : σ → (Fin n → ZMod p) → P p k Prop) : P p k Prop := do
  let s ← A₁; let y ← each n fun j => send (x j); A₂ s y
/-- **Secrets masked at a label fixed first look uniform**, except with chance `p^-k`, to an adversary that queries the
oracle before and after it sees them. -/
def FixedSafeOnce : Prop := ∀ (p k n : ℕ) [Fact p.Prime] (σ : Type) (ℓ : ℕ) (x : Fin n → ZMod p) (A₁ : P p k σ)
  (A₂ : σ → (Fin n → ZMod p) → P p k Prop),
  |(oracle p k).Pr (once (masked ℓ) x A₁ A₂) - (oracle p k).Pr (once (fun _ => sample (unif (ZMod p))) x A₁ A₂)| ≤ (p : ℝ)⁻¹ ^ k
end Common.Threshold.Late
