import Common.Hops.Game
import Common.OracleGames.Statement.Rules
import Common.OracleGames.Statement.ReprogramMany
/-! # What an adversary gains from its oracle calls

`Gains` packs the bounds of five steps on random oracles: hiding a set of points, a search, a collision, reprogramming of
fresh points, and replacing a function by one of small range. It holds no step for extraction from oracle calls or for
rewinding. A
theorem that takes `v.Bounds o A` as its only premise on oracle calls holds for classical adversaries with
`Gains.counted` and for quantum ones with `Gains.quantum` (`Hop.Meets`). -/
noncomputable section
namespace Common
open Classical
variable {I Q α : Type} {R : Q → Type}

/-- What an adversary gains in each game on oracles, behind a relay that answers an oracle call by `k` calls and makes `n`
calls of its own. Fields that end in `X` and `E` are the two terms of `Near`: `√p ≤ √(p' + E) + X`. -/
structure Gains where
  (hideX hideE search collide : (k n : ℕ) → ℝ → ℝ) (freshX freshE : (k n m : ℕ) → ℝ → ℝ) (factor : (k n M : ℕ) → ℝ)
/-- The adversary `A`, whose oracle calls `o` marks, gains no more than `v` says. -/
def Gains.Bounds (v : Gains) (o : Q → Bool) (A : I → Prog Q R α) : Prop := ∀ k n : ℕ, let o' := Frame.mark o
  (∀ μ, 0 ≤ μ → Hide.ResistsBy o' (framed A) k n μ (v.hideX k n μ) (v.hideE k n μ) ∧
    Search.Resists o' (framed A) k n μ (v.search k n μ) ∧ Collide.Resists o' (framed A) k n μ (v.collide k n μ) ∧
    ∀ m, ReprogramMany.Resists o' (framed A) k n m μ (v.freshX k n m μ) (v.freshE k n m μ)) ∧
  ∀ M, 0 < M → SmallRange.Resists o' (framed A) k n M 0 (v.factor k n M)
/-- The gains of a classical program with at most `q` oracle calls. -/
def Gains.counted (q : ℕ) : Gains where
  hideX _ _ _ := 0
  hideE k n μ := (k * q + n) * μ
  search k n μ := (k * q + n) * μ
  collide k n μ := (k * q + n) * (k * q + n - 1) / 2 * μ
  freshX _ _ _ _ := 0
  freshE k n m μ := (k * q + n) * m * μ
  factor k n M := (k * q + n) * (k * q + n - 1) / 2 / M
/-- The gains of a quantum adversary with `q` quantum calls in `d` layers and `h` classical calls. The term `collide` is
cubic in all calls, the relay's own `n` among them: at `n = 2^70` it gives `2^-46` for marks of 256 bits, so it serves
marks of 384 bits or more. The term `factor` is cubic in all calls too: about `2^-44` at `n = 2^70` and `M = 2^256`. -/
def Gains.quantum (q d h : ℕ) : Gains where
  hideX k _ μ := 2 * √(k * d * q * μ)
  hideE k n μ := (n + k * h) * μ
  search k n μ := (√((n + k * h) * μ) + 2 * √(k * d * q * μ)) ^ 2
  collide k n μ := let i : ℝ := max (2 * k - 1) 0; let c := i * q + k * h
    (2 * √(2 * (i * d + k * h) * c) + n) ^ 2 * ((c + n) * μ)
  freshX k n m μ := √((k * q + (n + k * h)) * m * μ)
  freshE k n m μ := (k * q + (n + k * h)) * m * μ
  factor k n M := Real.pi ^ 2 * (2 * k * q + (n + k * h)) ^ 3 / (3 * M)
/-- The gains of the program that a layer with profile `c` and `n₀` calls of its own makes of an adversary with gains `v`. -/
def Gains.under (v : Gains) (c : ℕ → ℕ) (n₀ : ℕ) : Gains where
  hideX k n := v.hideX (c k) (n + k * n₀)
  hideE k n := v.hideE (c k) (n + k * n₀)
  search k n := v.search (c k) (n + k * n₀)
  collide k n := v.collide (c k) (n + k * n₀)
  freshX k n := v.freshX (c k) (n + k * n₀)
  freshE k n := v.freshE (c k) (n + k * n₀)
  factor k n := v.factor (c k) (n + k * n₀)
end Common
