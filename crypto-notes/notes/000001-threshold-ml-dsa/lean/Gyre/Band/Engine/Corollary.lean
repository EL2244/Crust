import Gyre.Band.Engine.Main
import Common.LowBits.Main
/-! # The engine with wide masks, against the game with `t₁` alone in the public key

The term `LowBits.atypical` is a premise for fixed functions, and `Common.LowBits.Mean` bounds its mean over random ones. The term `cone n`
is small from `n = 2^38` on. The forger asks for `n` more signatures and solves the linear programs of `Common.LowBits`. -/
noncomputable section
namespace Gyre.Band.Engine
open Common Classical Gyre.Engine
open Finset hiding image
open scoped BigOperators

/-- The bound with `e` for luck. -/
def BelowHigh {p : Setup} (H : Bytes → Out) (E : Rho → Mat) (𝒜 : Adversary p) (NG N L n : ℕ) (pre : Bytes) (S : LowBits.Solver) (e : ℝ) : Prop :=
  let W := World.plain H E
  W.Pr (Gyre.Engine.game band H E NG N 𝒜) ≤ ∑ g ∈ range NG, W.euf65 false L (LowBits.reduce W pre S n (toStock W L (toBand H E g N 𝒜))) +
    NG * (LowBits.atypical W pre Stock.key L + LowBits.cone n + n / 2 ^ 512) +
    NG * ((𝔼 rho, min 1 (N * (Band.irregular (E rho) + 7 / 4 * Regularity.fine (E rho)))) + N / 2 ^ 299) + e
def FromHighBits : Prop := ∀ (p : Setup) H E (𝒜 : Adversary p) (NG N qG a L n : ℕ) pre S, p.Ok → Bounded 𝒜 qG a → 6 ≤ L →
  BelowHigh H E 𝒜 NG N L n pre S ((qG + p.N * a) * luck p)
/-- The same for a quantum adversary. This form names no circuit, and `QuantumToStock` does. -/
def QuantumHigh : Prop := ∀ (p : Setup) H E (A : Quantum.Attacker Unit (Move p) (fun _ => List Fq) (Name p × Bytes × Sig))
  (NG N a q d h L n : ℕ) pre S, p.Ok → A.Caps hashes 1 q d h → Law.Calls driving (A.shadow ()) a → 6 ≤ L →
  BelowHigh H E (A.shadow ()) NG N L n pre S ((8 * d * q + 2 * (h + p.N * a)) * luck p)
theorem fromHighBits : FromHighBits := fun p H E 𝒜 NG N qG a L n pre S ok hb hL => by
  have h := Main.unforgeable p H E 𝒜 NG N qG a L ok hb hL
  have hB := fun g => (LowBits.Main.forTypicalKeys H E Stock.key L pre S n (let W := World.plain H E; toStock W L (toBand H E g N 𝒜))
    fun s hs => Stock.key_short hs).1
  unfold BelowHigh
  dsimp only at h hB ⊢
  refine h.trans (add_le_add_left (add_le_add_left ((sum_le_sum fun g _ => hB g).trans_eq ?_) _) _)
  simp only [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
  ring
theorem quantumHigh : QuantumHigh := fun p H E A NG N a q d k L n pre S ok caps ha hL => by
  have h := Main.againstQuantum p H E A NG N a q d k L ok caps ha hL
  have hB := fun g => (LowBits.Main.forTypicalKeys H E Stock.key L pre S n
    (let W := World.plain H E; toStock W L (toBand H E g N (A.shadow ()))) fun s hs => Stock.key_short hs).1
  unfold BelowHigh
  dsimp only at h hB ⊢
  refine h.trans (add_le_add_left (add_le_add_left ((sum_le_sum fun g _ => hB g).trans_eq ?_) _) _)
  simp only [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
  ring
end Gyre.Band.Engine
