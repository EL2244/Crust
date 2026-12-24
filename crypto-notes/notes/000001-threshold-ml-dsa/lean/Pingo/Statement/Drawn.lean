import Pingo.Statement.Claim

/-! # Pingo: what the step to the game on attempts asks of the draws

`Middle` is stated for exact draws. Its proof reads two facts of the draws alone (`Family.Drawn`): `u` is uniform and independent of the
rest of step 3, and given nonce and score the entries of a proof fail with a chance of at most `2⁻¹⁵⁹`. `MiddleDrawn` is `Middle` for all draws
with these facts, and the exact draws have them (`ExactDrawn`). Forgery counts at approval, as in `Statement/Claim`. -/
noncomputable section
namespace Pingo
open Classical Finset Real
open Common Common.Threshold Coin Relation

/-- The leaf of a rounded direction and an integer `u`. -/
def leafOf (a : Fin 257 → ℤ) (u : ℤ) : Leaf → ℤ | .dir t => a t | .u => u
/-- The rounded direction and the hidden state after step 3. -/
def Draws.start {W : Type} (S : Draws W) : PMF ((Fin 257 → ℤ) × S.Held) := S.fix.map fun f => (fun t => f.1 (.dir t), f.2)
/-- Nonce, score, rounded direction and radius of one attempt, for a given `u`. -/
def Draws.run {W : Type} (S : Draws W) (A : Mat) (x : Part) (w : W) (u : ℤ) (c : Challenge) :
    PMF (Nonce × ℤ × (Fin 257 → ℤ) × ℤ) := do
  let s ← S.start; let y ← S.commit A x w (leafOf s.1 u) s.2; let n ← S.score x c y.2
  pure (y.1, n.1, s.1, ← S.radius n.2)
/-- The entries are missing, or they miss an equation or a bound of the table. -/
def Fails (r : Row) (P : Relation.Public) (known : Fin 13 → ℤ) (x : Squares.Secrets) : Prop :=
  ¬ ∃ val ∈ x.entries r P, Holds r P val ∧ Squares.Table known val

/-- The two facts. The second holds at a matrix with even cosets, for a part that passes the key check, an admissible challenge and
a rotation that is not void. Here `sums` are the sums of the bits of the mask, `known` those without the hidden bit, and `o` is the score `n` less
its mask. -/
structure Family.Drawn (Γ : Family) : Prop where
  apart : Γ.draws.fix = do let u ← Scores.shift; let s ← Γ.draws.start; pure (leafOf s.1 u, s.2)
  proves : ∀ A (x : Part) w (u : ℤ) c y (n : ℤ) sums known, Smoothing.Even (1 / 2 ^ 110) (√32 * 1183) 1183 A → x.Passes Γ.row →
    JointTest.Fit c → ¬ Γ.tw.void w → 0 ≤ u ∧ u < 2 ^ 32 → Squares.Known known sums →
    let o := Coin.shown n (∑ l : Fin 13, 2 ^ l.val * (sums l % 2) : ℤ)
    mean (Γ.draws.run A x w u c) (fun z => ind (z.1 = y ∧ z.2.1 = n ∧
      Fails Γ.row (publicOf c w o) known ⟨x.kappa, z.2.2.1, u, z.2.2.2, n, sums⟩)) ≤
    2⁻¹ ^ 159 * mean (Γ.draws.run A x w u c) fun z => ind (z.1 = y ∧ z.2.1 = n)

/-- `Family.Proper` with these facts in place of exact draws. -/
structure Family.Sound (Γ : Family) (C : Finset (Party Γ)) (h : Handed Γ) (deal : PMF (Dealt Γ × Pair)) : Prop where
  row : Γ.row ∈ rows
  few : #C ≤ Γ.row.f
  draws : Γ.Drawn
  twists : Γ.tw.Fit
  deal : Γ.deal = deal.map Prod.swap
  fits : ∀ d ∈ Γ.deal.support, h.Fits C d.2 d.1

/-- **The exact draws have the two facts.** -/
def ExactDrawn : Prop := ∀ Γ : Family, Γ.row ∈ rows → Γ.draws = exact Γ.row Γ.tw → Γ.tw.Fit → Γ.Drawn

/-- **The protocol is a player of the game on attempts, for all such draws.** -/
def MiddleDrawn : Prop := ∀ (Γ : Family) (C : Finset (Party Γ)) (h : Handed Γ) (some : 0 < Γ.row.active)
  (deal : PMF (Dealt Γ × Pair)) (A : Adversary (scheme Γ) (Forgery (types Γ))) (N : Budget) (L : ℕ) (α : ℝ),
  Γ.Sound C h deal → N.Holds A → 2 ≤ α → α ≤ 2 ^ 12 →
  forgery Γ C A ≤ N.small + exp (N.masks Γ.row α) *
    (test Γ C h some).forgery ⟨N.a, N.r, L⟩ deal (reduction C h some A) ^ (1 - 1 / α)
end Pingo
