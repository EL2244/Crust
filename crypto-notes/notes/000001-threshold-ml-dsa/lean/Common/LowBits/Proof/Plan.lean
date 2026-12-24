import Common.LowBits.Statement
/-! # The plan of the proof, with one proposition for each step -/
noncomputable section
namespace Common.LowBits
open Classical Finset Regularity
open scoped BigOperators Matrix
variable {α : Type}

/-- The probability of the event `E` under `p`. -/
def chance (p : PMF α) (E : α → Prop) : ℝ := (p.toOuterMeasure {x | E x}).toReal
/-- Coefficient `j` of the product `c δ` in `ℝ[X]/(X^256 + 1)`. -/
def times (c : Fin 256 → ℤ) (δ : Fin 256 → ℝ) (j : Fin 256) : ℝ :=
  ∑ e, (if e ≤ j then (c (j - e) : ℝ) else -(c (j - e) : ℝ)) * δ e
def ShortKey (s : Pair) : Prop := size s.1 ≤ 4 ∧ size s.2 ≤ 4

/-! ## The signer under a fixed hash function -/
abbrev Closed := Prog Empty fun _ => Unit
def still (H : Bytes → Out) : Bytes → Closed Out := fun x => pure (H x)
def run (p : Closed α) : PMF α := fixed (fun _ => ()) p
def attemptLaw (H : Bytes → Out) (A : Mat) (s : Pair) (mu : Bytes) : PMF (Option Sig) :=
  run (Stock.attempt (still H) 55 A s mu)
def signLaw (H : Bytes → Out) (L : ℕ) (a : Rho × Mat) (s : Pair) (m : Bytes) : PMF (Option Sig) :=
  run (Stock.sign (still H) 55 L a s m)
def rowOf (H : Bytes → Out) (A : Mat) (s : Pair) (σ : Sig) : Row :=
  .of A (scaleUp (high (image A s))) σ (sampleInBall (H σ.ct))
def probeLaw (H : Bytes → Out) (pre : Bytes) (L : ℕ) (a : Rho × Mat) (s : Pair) : PMF (Option Row) :=
  (message pre).bind fun m => (signLaw H L a s m).map (Option.map (rowOf H a.2 s))
/-- The chance that a probe brings no row, or a row with a zero challenge. -/
def failAt (H : Bytes → Out) (pre : Bytes) (L : ℕ) (a : Rho × Mat) (s : Pair) : ℝ :=
  chance (probeLaw H pre L a s) fun r => ∀ x ∈ r, x.c = 0
/-- The row excludes each point `t₀ + x δ` with `x > 0`, where `δ` stands in element `i`. -/
def Cuts (t0 : Vec 6 ℤ) (i : Fin 6) (δ : Fin 256 → ℝ) (r : Row) : Prop := ∃ j : Fin 256,
  (r.u (finProdFinEquiv (i, j)) - scale r.c t0 (finProdFinEquiv (i, j)) = 261691 ∧ times r.c δ j < 0) ∨
  (r.u (finProdFinEquiv (i, j)) - scale r.c t0 (finProdFinEquiv (i, j)) = -261691 ∧ 0 < times r.c δ j)

/-! ## The steps -/
/-- A nonzero integer polynomial is no zero divisor in `ℝ[X]/(X^256 + 1)`. -/
def NoZeroDivisor : Prop := ∀ c ≠ 0, ∀ δ ≠ 0, ∃ j, times c δ j ≠ 0
/-- At place `k`, `n k` passing values take no hint and `h k` take one. Patterns with at most 55 hints weigh at most 19
times as much as those with at most 54 hints away from `j`. -/
def Ratio : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (n h : ι → ℝ) (j : ι), Fintype.card ι ≤ 1536 →
  (∀ k, 0 ≤ h k ∧ 322875 * h k ≤ 200508 * n k) →
  ∑ b : ι → Bool with #{k | b k} ≤ 55, ∏ k, (if b k then h k else n k) ≤
    19 * (n j + h j) * ∑ b : ι → Bool with b j = false ∧ #{k | b k} ≤ 54, ∏ k ∈ univ.erase j, (if b k then h k else n k)
/-- Independent samples each bring rows, some of them as constraints `row · δ ≥ 0` (up) or `row · δ ≤ 0` (down). If each
direction breaks a constraint with chance `p`, few samples leave no direction. -/
def ConeBound : Prop := ∀ (Ω : Type) (P : PMF Ω) (N : ℕ) (row : Ω → Fin 256 → Fin 256 → ℝ) (up down : Ω → Fin 256 → Prop)
    (p : ℝ), p ≤ 1 →
  (∀ δ ≠ 0, p ≤ chance P fun ω => ∃ j, (up ω j ∧ row ω j ⬝ᵥ δ < 0) ∨ (down ω j ∧ 0 < row ω j ⬝ᵥ δ)) →
  chance (each N fun _ => P) (fun ω => ∃ δ ≠ 0, ∀ n, ¬ ∃ j,
      (up (ω n) j ∧ row (ω n) j ⬝ᵥ δ < 0) ∨ (down (ω n) j ∧ 0 < row (ω n) j ⬝ᵥ δ))
    ≤ 2 * (256 * N + 1) ^ 255 * (1 - p) ^ (N - 255)
/-- Each signature shows `c t₀` up to the bound on the low bits. -/
def Sound : Prop := ∀ H A s mu σ, ShortKey s → some σ ∈ (attemptLaw H A s mu).support →
  ∀ k, |(rowOf H A s σ).u k - scale (rowOf H A s σ).c (low (image A s)) k| ≤ 261691
/-- One attempt cuts a given direction with a fixed share of its chance to sign. -/
def AttemptCut : Prop := ∀ H A s mu i δ, ShortKey s → δ ≠ 0 →
  chance (attemptLaw H A s mu) (fun x => ∃ σ ∈ x, sampleInBall (H σ.ct) ≠ 0) / (19 * 523383) - fine A ≤
    chance (attemptLaw H A s mu) fun x => ∃ σ ∈ x, Cuts (low (image A s)) i δ (rowOf H A s σ)
/-- The true `t₀` fits the rows of all probes. -/
def AlwaysFits : Prop := ∀ H pre L a s N, ShortKey s → ∀ rows ∈ (each N fun _ => probeLaw H pre L a s).support,
  Fits (List.ofFn rows).reduceOption fun k => low (image a.2 s) k
/-- For a matrix with `L 2^27 fine A ≤ 1` and a key that signs, another point fits only with a small chance. -/
def Pinned : Prop := ∀ H pre (L : ℕ) a s N, ShortKey s → L * 2 ^ 27 * fine a.2 ≤ 1 → failAt H pre L a s ≤ 1 / 2 →
  chance (each N fun _ => probeLaw H pre L a s)
    (fun rows => ∃ x, Fits (List.ofFn rows).reduceOption x ∧ x ≠ fun k => (low (image a.2 s) k : ℝ)) ≤ cone N
end Common.LowBits
