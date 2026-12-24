import Gyre.Band.Reshare.Main
import Gyre.Band.Corollary
/-! # The engine with resharing and wide masks, against the standard's game with `t₁` alone in the public key -/
noncomputable section
namespace Gyre.Band.Reshare
open Common Classical Gyre.Reshare
open Gyre.Engine (Setup)
open Gyre.Band.Engine (band)
open Finset hiding image
open scoped BigOperators

/-- The term `LowBits.atypical` is the share of keys whose signer gives up, or signs with a zero challenge, on more than half of
the messages that are `pre` and 64 more bytes, or whose matrix has `L 2^27 fine A > 1`. Its size is a premise for fixed functions, and `Random.lean` takes the mean over random ones. -/
def FromHighBits : Prop := ∀ (p : Setup) H E (𝒜 : Adversary p) (NG N qG a L n : ℕ) (pre : Bytes) (S : LowBits.Solver),
  Bounded 𝒜 qG a → 6 ≤ L →
  let W := World.plain H E
  let low : ℝ := LowBits.atypical W pre Stock.key L + LowBits.cone n + n / 2 ^ 512
  W.Pr (Gyre.Reshare.game band H E NG N 𝒜) ≤ ∑ g ∈ range NG, (W.euf65 false L (LowBits.reduce W pre S n (toStock W L (toBand H E g N 𝒜)))) +
    NG * low + NG * ((𝔼 rho, min 1 (N * (irregular (E rho) + 7 / 4 * Regularity.fine (E rho)))) + N / 2 ^ 299) + (qG + p.T * a) * luck p
theorem fromHighBits : FromHighBits := fun p H E 𝒜 NG N qG a L n pre S hb hL => by
  have h := Main.unforgeable p H E 𝒜 NG N qG a L hb hL
  have hB := fun g => (LowBits.Main.forTypicalKeys H E Stock.key L pre S n (let W := World.plain H E; toStock W L (toBand H E g N 𝒜))
    fun s hs => Stock.key_short hs).1
  dsimp only at h hB ⊢
  refine h.trans (add_le_add_left (add_le_add_left ((sum_le_sum fun g _ => hB g).trans_eq ?_) _) _)
  simp only [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
  ring
/-- The same for a quantum adversary. This form names no circuit, and `QuantumToStock` does. -/
def QuantumHigh : Prop := ∀ (p : Setup) H E (A : Quantum.Attacker Unit (Move p) (fun _ => List Fq) (Name p × Bytes × Sig))
  (NG N a q d h L n : ℕ) (pre : Bytes) (S : LowBits.Solver), A.Caps hashes 1 q d h → Law.Calls driving (A.shadow ()) a → 6 ≤ L →
  let W := World.plain H E
  W.Pr (Gyre.Reshare.game band H E NG N (A.shadow ())) ≤
    ∑ g ∈ range NG, W.euf65 false L (LowBits.reduce W pre S n (toStock W L (toBand H E g N (A.shadow ())))) +
    NG * (LowBits.atypical W pre Stock.key L + LowBits.cone n + n / 2 ^ 512) +
    NG * ((𝔼 rho, min 1 (N * (Band.irregular (E rho) + 7 / 4 * Regularity.fine (E rho)))) + N / 2 ^ 299) + (8 * d * q + 2 * (h + p.T * a)) * luck p
theorem quantumHigh : QuantumHigh := fun p H E A NG N a q d k L n pre S caps ha hL => by
  have h := Main.againstQuantum p H E A NG N a q d k L caps ha hL
  have hB := fun g => (LowBits.Main.forTypicalKeys H E Stock.key L pre S n
    (let W := World.plain H E; toStock W L (toBand H E g N (A.shadow ()))) fun s hs => Stock.key_short hs).1
  dsimp only at h hB ⊢
  refine h.trans (add_le_add_left (add_le_add_left ((sum_le_sum fun g _ => hB g).trans_eq ?_) _) _)
  simp only [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
  ring

/-- For a uniform ExpandA the statistical loss is at most `N / 2 ^ 199 + N / 2 ^ 299` in the mean. The adversary may depend on ExpandA. -/
def UniformExpand : Prop := ∀ (p : Setup) H (𝒜 : (Rho → Mat) → Adversary p) (NG N qG a L : ℕ), (∀ E, Bounded (𝒜 E) qG a) → 6 ≤ L →
  (𝔼 E, (World.plain H E).Pr (Gyre.Reshare.game band H E NG N (𝒜 E))) ≤ ∑ g ∈ range NG, (𝔼 E, (World.plain H E).euf65 true L (toStock _ L (toBand H E g N (𝒜 E)))) +
    NG * (N / 2 ^ 199 + N / 2 ^ 299) + (qG + p.T * a) * luck p
theorem uniformExpand : UniformExpand := fun p H 𝒜 NG N qG a L hb hL => by
  have h := fun E => Main.realizes p H E (𝒜 E) NG N qG a (hb E)
  have h2 := fun g => (Band.uniformExpand H N L _ (fun E => (h E).2 g) hL).1
  refine (expect_le_expect fun E _ => (h E).1).trans ?_
  rw [expect_add_distrib, expect_const univ_nonempty, expect_sum_comm]
  refine add_le_add_left ((sum_le_sum fun g _ => h2 g).trans_eq ?_) _
  simp only [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
  ring
end Gyre.Band.Reshare
