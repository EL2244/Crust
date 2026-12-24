import Rime.Estimates.Repair.Statement.Numbers
/-! # Keys from seeds and repair: values of the bound with numbers

With T - 1 corrupt parties, Q_h = 2^128, Q_m = 2^93 and all advantages at 0, the right side has the values below. They
show what the hash terms cost, and that the premises can be met. They are no security margin. -/
noncomputable section
namespace Rime.Estimates.Repair.Closed
open Classical Finset Shared.Games Shared.GamesRime Common
open Rime.Estimates.Repair.Reductions
open Rime.Estimates.Bound (Fit)
open Rime.Model.Closed (eps)
/-- All advantages are 0. -/
def nothing : Advantages := ⟨0, 0, 0, 0, 0, 0, 0⟩
/-- With g counted runs, the given number of runs in all, and at most m new seeds and m messages of helpers, toy
primitives and an adversary that does nothing meet the premises with all advantages at 0, and the right side is at
most 2^-k for each win. -/
def IdleAt (ρ : Row) (g runs m k : ℕ) : Prop := ∀ [M : Caps], M.devices ≤ m → M.messages ≤ m → M.restores ≤ 2 ^ 64 →
  ∃ (W : World ρ.n) (U : PieceSet (setting ρ W)) (dl : Fin ρ.n) (w : Encoding.Wire (setting ρ W)) (A : Outer w),
    (#W.C + 1 = ρ.t ∧ W.qG = g ∧ W.qRun = runs ∧ W.qOff = 2 ^ 94 ∧ W.qC = 2 ^ 68 ∧ W.qS = 2 ^ 64) ∧ Fit U dl ∧ Capped W ∧
    Whole.Wired w "rime/flags-65/" ∧ (∀ i, Law.Calls (Wide.Ask.isOra Whole.Ask.isOra) (A i) (2 ^ 128)) ∧
    Sends (Wide.Ask.isOra Whole.Ask.isOra) A (2 ^ 93) ∧ let ε := eps (size ρ (2 ^ 128) (2 ^ 93))
    ∀ c, Covers U dl c (direct A) ε nothing ∧ side ρ W c ε nothing ≤ 1 / 2 ^ k
/-- The exponents k, for one run at each party and for 2^24 runs. -/
def printed (ρ : Row) : ℕ × ℕ :=
  if ρ.n ≤ 5 then (117, 76) else if ρ.n ≤ 7 then (115, 74) else if ρ.n ≤ 9 then (109, 68) else (106, 65)
/-- At Q_g = 1, Q_run = N and m = 16 the right side is at most 2^-117 for N ≤ 5, and 2^-115, 2^-109 and 2^-106 for N = 7,
9 and 10. At Q_g = Q_run = m = 2^24 it is at most 2^-76, 2^-74, 2^-68 and 2^-65. -/
def Idle : Prop := ∀ ρ ∈ rows, IdleAt ρ 1 ρ.n 16 (printed ρ).1 ∧ IdleAt ρ (2 ^ 24) (2 ^ 24) (2 ^ 24) (printed ρ).2
/-- At Q_g = Q_run = 2^64 and Q_h = 2^128, within the caps, the right side is at least 1, so the bound says nothing there. -/
def Reaches : Prop := ∀ [Caps], ∀ ρ ∈ rows, ∀ (W : World ρ.n) (U : PieceSet (setting ρ W)) dl c B N a, W.qG = 2 ^ 64 → W.qRun = 2 ^ 64 →
  let ε := eps (size ρ (2 ^ 128) N); Covers U dl c B ε a → 1 ≤ side ρ W c ε a
end Rime.Estimates.Repair.Closed
