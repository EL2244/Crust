import Gyre.Band.Reshare.Strong.Main
import Gyre.Band.Corollary
import Common.LowBits.Mean.Main
/-! # The strong form with resharing and wide masks, against the standard's game with `t₁` alone in the public key,
and in the mean over random functions -/
noncomputable section
namespace Gyre.Reshare.BandStrong
open Common Classical MeasureTheory
open Gyre.Engine (Setup)
open Finset hiding image
open scoped BigOperators

/-- The term `LowBits.atypical` is the share of keys whose signer gives up, or signs with a zero challenge, on more than half of
the messages that are `pre` and 64 more bytes, or whose matrix has `L 2^27 fine A > 1`. Its size is a premise for fixed functions. The forger asks for `n` more
signatures and solves the linear programs of `Common.LowBits`. -/
def FromHighBits : Prop := ∀ (p : Setup) H E (𝒜 : Adversary p) (NG N qG a L n : ℕ) (pre : Bytes) (S : LowBits.Solver),
  Bounded 𝒜 qG a → 6 ≤ L →
  let W := World.plain H E
  let low : ℝ := LowBits.atypical W pre Stock.key L + LowBits.cone n + n / 2 ^ 512
  W.Pr (game H E NG N 𝒜) ≤ ∑ g ∈ range NG, (W.suf65 false L (LowBits.reduce W pre S n (Band.toStock W L (Band.Released.toBand W (toReleased H E g N 𝒜))))) +
    NG * low + NG * ((𝔼 rho, min 1 (N * (Band.irregular (E rho) + 7 / 4 * Regularity.fine (E rho)))) + N / 2 ^ 299 + N * L / 2 ^ 25600 +
      N / 2 ^ 2000) + (qG + p.T * a) * luck p
theorem fromHighBits : FromHighBits := fun p H E 𝒜 NG N qG a L n pre S hb hL => by
  have h := unforgeable p H E 𝒜 NG N qG a L hb hL
  have hB := fun g => (LowBits.Main.forTypicalKeys H E Stock.key L pre S n (let W := World.plain H E; Band.toStock W L (Band.Released.toBand W (toReleased H E g N 𝒜)))
    fun s hs => Stock.key_short hs).2
  unfold BelowStock at h
  dsimp only at h hB ⊢
  refine h.trans (add_le_add_left (add_le_add_left ((sum_le_sum fun g _ => hB g).trans_eq ?_) _) _)
  simp only [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
  ring
/-- The same for a quantum adversary. This form names no circuit, and `QuantumToStock` does. -/
def QuantumHigh : Prop := ∀ (p : Setup) H E (A : Quantum.Attacker Unit (Move p) (fun _ => List Fq) (Name p × Bytes × Sig))
  (NG N a q d h L n : ℕ) (pre : Bytes) (S : LowBits.Solver), A.Caps hashes 1 q d h → Law.Calls driving (A.shadow ()) a → 6 ≤ L →
  let W := World.plain H E
  W.Pr (game H E NG N (A.shadow ())) ≤ ∑ g ∈ range NG, W.suf65 false L (LowBits.reduce W pre S n
      (Band.toStock W L (Band.Released.toBand W (toReleased H E g N (A.shadow ()))))) +
    NG * (LowBits.atypical W pre Stock.key L + LowBits.cone n + n / 2 ^ 512) +
    NG * ((𝔼 rho, min 1 (N * (Band.irregular (E rho) + 7 / 4 * Regularity.fine (E rho)))) + N / 2 ^ 299 + N * L / 2 ^ 25600 +
      N / 2 ^ 2000) + (8 * d * q + 2 * (h + p.T * a)) * luck p
theorem quantumHigh : QuantumHigh := fun p H E A NG N a q d k L n pre S caps ha hL => by
  have h := (againstQuantum p H E A NG N a q d k caps ha).2 L hL
  have hB := fun g => (LowBits.Main.forTypicalKeys H E Stock.key L pre S n (let W := World.plain H E
    Band.toStock W L (Band.Released.toBand W (toReleased H E g N (A.shadow ())))) fun s hs => Stock.key_short hs).2
  unfold BelowStock at h
  dsimp only at h hB ⊢
  refine h.trans (add_le_add_left (add_le_add_left ((sum_le_sum fun g _ => hB g).trans_eq ?_) _) _)
  simp only [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
  ring
/-- For a uniform ExpandA, on which the adversary may depend in any way, the statistical term is a number. -/
def UniformExpand : Prop := ∀ (p : Setup) (H : Bytes → Out) (𝒜 : (Rho → Mat) → Adversary p) (NG N qG a L : ℕ),
  (∀ E, Bounded (𝒜 E) qG a) → 6 ≤ L →
  (𝔼 E, (World.plain H E).Pr (game H E NG N (𝒜 E))) ≤
    (𝔼 E, ∑ g ∈ range NG, (World.plain H E).suf65 true L
      (Band.toStock _ L (Band.Released.toBand _ (toReleased H E g N (𝒜 E))))) +
    NG * (N / 2 ^ 199 + N / 2 ^ 299 + N * L / 2 ^ 25600 + N / 2 ^ 2000) + (qG + p.T * a) * luck p
theorem uniformExpand : UniformExpand := fun p H 𝒜 NG N qG a L hb hL => by
  have hs : 𝔼 E : Rho → Mat, 𝔼 rho, min 1 (N * (Band.irregular (E rho) + 7 / 4 * Regularity.fine (E rho))) ≤ (N : ℝ) / 2 ^ 199 := by
    rw [Finset.expect_comm]
    rw [Finset.expect_congr rfl fun rho _ => Online.expect_seed (fun A => min 1 (N * (Band.irregular A + 7 / 4 * Regularity.fine A))) rho,
      Finset.expect_const univ_nonempty]
    have h := Finset.expect_le_expect (s := univ) fun A _ => Band.min_mul_le N (x := Band.irregular A + 7 / 4 * Regularity.fine A)
    rw [← Finset.mul_expect] at h
    have h' := mul_le_mul_of_nonneg_left Band.small (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
    calc _ ≤ _ := h
      _ ≤ _ := h'
      _ = _ := by ring
  have h := Finset.expect_le_expect (s := univ) fun E _ => unforgeable p H E (𝒜 E) NG N qG a L (hb E) hL
  refine h.trans ?_
  simp only [Finset.expect_add_distrib, Finset.expect_const univ_nonempty, ← Finset.mul_expect]
  have : (0 : ℝ) ≤ NG := Nat.cast_nonneg _
  gcongr
/-- For a random table of `H` and a uniform ExpandA, the terms on atypical keys and on the matrix become numbers. The integrals are
lower integrals, so the bound limits adversaries whose chance is measurable in the table (`Common.LowBits.Mean`). -/
def AtRandom : Prop := ∀ (p : Setup) (𝒜 : (Bytes → Out) → (Rho → Mat) → Adversary p) (NG N qG a L : ℕ) (pre : Bytes)
    (S : LowBits.Solver), (∀ H E, Bounded (𝒜 H E) qG a) → 814 ≤ L → L ≤ 2 ^ 64 →
  ∫⁻ H, .ofReal (𝔼 E, (World.plain H E).Pr (game H E NG N (𝒜 H E))) ∂LowBits.Mean.tables ≤
    ∫⁻ H, .ofReal (𝔼 E, ∑ g ∈ range NG, (World.plain H E).suf65 false L (LowBits.reduce _ pre S (2 ^ 38)
      (Band.toStock _ L (Band.Released.toBand _ (toReleased H E g N (𝒜 H E)))))) ∂LowBits.Mean.tables +
    .ofReal (NG * (1 / 2 ^ 202 + N / 2 ^ 199 + N / 2 ^ 299 + N * L / 2 ^ 25600 + N / 2 ^ 2000) + (qG + p.T * a) * luck p)
set_option exponentiation.threshold 600 in
set_option maxRecDepth 100000 in
theorem atRandom : AtRandom := fun p 𝒜 NG N qG a L pre S hb lo hi => by
  have hs : 𝔼 E : Rho → Mat, 𝔼 rho, min 1 (N * (Band.irregular (E rho) + 7 / 4 * Regularity.fine (E rho))) ≤ (N : ℝ) / 2 ^ 199 := by
    rw [Finset.expect_comm]
    rw [Finset.expect_congr rfl fun rho _ => Online.expect_seed (fun A => min 1 (N * (Band.irregular A + 7 / 4 * Regularity.fine A))) rho,
      Finset.expect_const univ_nonempty]
    have h := Finset.expect_le_expect (s := univ) fun A _ => Band.min_mul_le N (x := Band.irregular A + 7 / 4 * Regularity.fine A)
    rw [← Finset.mul_expect] at h
    have h' := mul_le_mul_of_nonneg_left Band.small (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
    calc _ ≤ _ := h
      _ ≤ _ := h'
      _ = _ := by ring
  have l : 0 ≤ luck p := by unfold luck; positivity
  have c : LowBits.cone (2 ^ 38) ≤ 1 / 2 ^ 256 := LowBits.Main.count
  have n0 : (0 : ℝ) ≤ NG := Nat.cast_nonneg _
  have hx : (0 : ℝ) ≤ N * L / 2 ^ 25600 := by positivity
  have hy : (0 : ℝ) ≤ N / 2 ^ 2000 := by positivity
  have f := fun H E => fromHighBits p H E (𝒜 H E) NG N qG a L (2 ^ 38) pre S (hb H E) (by omega)
  dsimp only at f
  generalize (N * L / 2 ^ 25600 : ℝ) = x at *
  generalize (N / 2 ^ 2000 : ℝ) = y at *
  refine (LowBits.Mean.closes pre L NG _ _ (NG * (1 / 2 ^ 203 + N / 2 ^ 199 + N / 2 ^ 299 + x + y) + (qG + p.T * a) * luck p) lo hi
    (by positivity) fun H => ?_).trans_eq (congrArg _ (congrArg _ (by ring)))
  refine (expect_le_expect fun E _ => f H E).trans ?_
  simp only [expect_add_distrib, expect_const univ_nonempty, ← mul_expect, LowBits.Mean.share]
  have w : (1 / 2 ^ 256 + ((2 ^ 38 : ℕ) : ℝ) / 2 ^ 512) ≤ 1 / 2 ^ 203 := by norm_num
  have := mul_le_mul_of_nonneg_left hs n0
  have := mul_le_mul_of_nonneg_left ((add_le_add_left c _).trans w) n0
  linarith
end Gyre.Reshare.BandStrong
