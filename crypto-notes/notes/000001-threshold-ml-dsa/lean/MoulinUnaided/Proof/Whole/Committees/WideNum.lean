import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Moulin.Proof.Chain.DitherCoset
import Moulin.Proof.Chain.EndAll
import Moulin.Proof.Engine.Inner
import Moulin.Proof.Gauss.Core.OneJoinBase
import MoulinUnaided.Proof.Box.AlgRingRoot
import MoulinUnaided.Proof.Box.BaseRows
import MoulinUnaided.Whole.Parts.Family
open Moulin
noncomputable section
namespace MoulinUnaided.Whole.Committees.Solvers.Wide
open Classical Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join Finset _root_.Real
open Moulin.Engine
open MoulinUnaided.Whole.KeyStore (Store)
open MoulinUnaided.Whole.CrsLayer (naming)
open Common.Gains (quantum)
open _root_.Common (Gains)
open Moulin.Proof.Chain (toKey toSis)
open Moulin.Proof.Box (X)
set_option exponentiation.threshold 6000
variable {G : Box.Setup} {s : Split G}

theorem checks_le (hR : G.R ≤ 2 ^ 23) (hh : G.Rh ≤ 2 ^ 22) (hb : G.B ≤ 2 ^ 64) (ho : G.N ≤ 2 ^ 64) :
    0 ≤ checks G ∧ checks G ≤ 0.913 / 2 ^ 66 := by
  have hR : (G.R : ℝ) ≤ 2 ^ 23 := by exact_mod_cast hR
  have hh : (G.Rh : ℝ) ≤ 2 ^ 22 := by exact_mod_cast hh
  have hb : (G.B : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hb
  have ho : (G.N : ℝ) ≤ 2 ^ 64 := by exact_mod_cast ho
  refine ⟨by unfold checks; positivity, ?_⟩
  rw [checks, show ((Moulin.P : ℕ) : ℝ) ^ 3 = 4473015916374495204181341739233727610881 by norm_num [Moulin.P]]
  linarith
theorem root_le {P W H u t x f r s E : ℝ} (P0 : 0 ≤ P) (W0 : 0 ≤ W - u) (H0 : 0 ≤ H - t) (u0 : 0 ≤ u)
    (u1 : u ≤ 1 / 2 ^ 230) (t0 : 0 ≤ t) (t1 : t ≤ 1 / 2 ^ 71) (x0 : 0 ≤ x) (f0 : 0 ≤ f) (f1 : f ≤ 0.711 / 2 ^ 66) (r0 : 1 ≤ r)
    (r1 : r ≤ 1.0005) (s0 : 0 ≤ s) (s1 : s ≤ 1 / 2 ^ 140) (e1 : 0 ≤ E) (e2 : E ≤ 1 / 2 ^ 60) :
    1.000001 * (√(W + f + r * (H + x) + (P + s)) + E) ^ 2 ≤ 0.743 / 2 ^ 66 + 1.001 * (P + (W - u + (H - t)) + x) := by
  have g : r * (H + x) ≤ 1.0005 * (H + x) := mul_le_mul_of_nonneg_right r1 (by linarith)
  have g0 : 0 ≤ r * (H + x) := mul_nonneg (by linarith) (by linarith)
  have a := sq_sqrt (show 0 ≤ W + f + r * (H + x) + (P + s) by linarith)
  have b : E ^ 2 ≤ (1 / 2 ^ 60) ^ 2 := pow_le_pow_left₀ e1 e2 2
  have c : (√(W + f + r * (H + x) + (P + s)) + E) ^ 2 ≤ (1 + 1 / 2 ^ 20) * (W + f + r * (H + x) + (P + s)) + (1 + 2 ^ 20) * E ^ 2 := by
    nlinarith [sq_nonneg (√(W + f + r * (H + x) + (P + s)) / 2 ^ 10 - 2 ^ 10 * E)]
  generalize (√(W + f + r * (H + x) + (P + s)) + E) ^ 2 = y at *
  generalize r * (H + x) = z at *
  generalize E ^ 2 = e at *
  norm_num at *
  linarith
end MoulinUnaided.Whole.Committees.Solvers.Wide
