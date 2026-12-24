import Gyre.Band.Engine.Strong.Main
import Gyre.Band.Corollary
import Common.LowBits.Main
/-! # The strong form of the engine with wide masks, against the standard's game with `t₁` alone in the public key,
and in the mean over a uniform ExpandA -/
noncomputable section
namespace Gyre.Engine.BandStrong
open Common Classical 
open Finset hiding image
open scoped BigOperators

/-- The term `LowBits.atypical` is the share of keys whose signer gives up, or signs with a zero challenge, on more than half of
the messages that are `pre` and 64 more bytes, or whose matrix has `L 2^27 fine A > 1`. Its size is a premise for fixed functions, and `Common.LowBits.Mean`
bounds its mean over random ones. The term `cone n` is small from
`n = 2^38` on, and the forger then solves the linear programs of `Common.LowBits`. The game has ideal draws and decoded signatures. -/
def FromHighBits : Prop := ∀ (p : Setup) H E (𝒜 : Adversary p) (NG N qG a L n : ℕ) (pre : Bytes) (S : LowBits.Solver),
  p.Ok → Bounded 𝒜 qG a → 6 ≤ L →
  let W := World.plain H E
  let low : ℝ := LowBits.atypical W pre Stock.key L + LowBits.cone n + n / 2 ^ 512
  W.Pr (game H E NG N 𝒜) ≤ ∑ g ∈ range NG, (W.suf65 false L (LowBits.reduce W pre S n (Band.toStock W L (Band.Released.toBand W (toReleased H E g N 𝒜))))) +
    NG * low + NG * ((𝔼 rho, min 1 (N * (Band.irregular (E rho) + 7 / 4 * Regularity.fine (E rho)))) + N / 2 ^ 299 + N * L / 2 ^ 25600 +
      N / 2 ^ 2000) + (qG + p.N * a) * luck p
theorem fromHighBits : FromHighBits := fun p H E 𝒜 NG N qG a L n pre S ok hb hL => by
  have h := unforgeable p H E 𝒜 NG N qG a L ok hb hL
  have hB := fun g => (LowBits.Main.forTypicalKeys H E Stock.key L pre S n (let W := World.plain H E; Band.toStock W L (Band.Released.toBand W (toReleased H E g N 𝒜)))
    fun s hs => Stock.key_short hs).2
  dsimp only at h hB ⊢
  refine h.trans (add_le_add_left (add_le_add_left ((sum_le_sum fun g _ => hB g).trans_eq ?_) _) _)
  simp only [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
  ring
/-- That forger asks for at most `N + n` signatures. -/
def AsksHigh : Prop := ∀ (p : Setup) H E (𝒜 : Adversary p) (g N L n : ℕ) (pre : Bytes) (S : LowBits.Solver) pk,
  let W := World.plain H E
  (LowBits.reduce W pre S n (Band.toStock W L (Band.Released.toBand W (toReleased H E g N 𝒜))) pk).Calls Sum.isRight (N + n)
theorem asksHigh : AsksHigh := fun p H E 𝒜 g N L n pre S pk =>
  LowBits.Main.asks _ pre S n _ N (fun k => asks p H E 𝒜 g N L k) pk
/-- The same bound for a quantum adversary. This form names no circuit, and `QuantumToStock` does. -/
def QuantumHigh : Prop := ∀ (p : Setup) H E (A : Quantum.Attacker Unit (Move p) (fun _ => List Fq) (Name p × Bytes × Sig))
  (NG N a q d h L n : ℕ) (pre : Bytes) (S : LowBits.Solver), p.Ok → A.Caps hashes 1 q d h → Law.Calls driving (A.shadow ()) a → 6 ≤ L →
  let W := World.plain H E
  W.Pr (game H E NG N (A.shadow ())) ≤ ∑ g ∈ range NG, W.suf65 false L (LowBits.reduce W pre S n
      (Band.toStock W L (Band.Released.toBand W (toReleased H E g N (A.shadow ()))))) +
    NG * (LowBits.atypical W pre Stock.key L + LowBits.cone n + n / 2 ^ 512) +
    NG * ((𝔼 rho, min 1 (N * (Band.irregular (E rho) + 7 / 4 * Regularity.fine (E rho)))) + N / 2 ^ 299 + N * L / 2 ^ 25600 +
      N / 2 ^ 2000) + (8 * d * q + 2 * (h + p.N * a)) * luck p
theorem quantumHigh : QuantumHigh := fun p H E A NG N a q d k L n pre S ok caps ha hL => by
  have h := (againstQuantum p H E A NG N a q d k ok caps ha).2 L hL
  have hB := fun g => (LowBits.Main.forTypicalKeys H E Stock.key L pre S n (let W := World.plain H E
    Band.toStock W L (Band.Released.toBand W (toReleased H E g N (A.shadow ())))) fun s hs => Stock.key_short hs).2
  unfold BelowStock at h
  dsimp only at h hB ⊢
  refine h.trans (add_le_add_left (add_le_add_left ((sum_le_sum fun g _ => hB g).trans_eq ?_) _) _)
  simp only [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
  ring
/-- For a uniform ExpandA, on which the adversary may depend in any way, the statistical term is a number. -/
def UniformExpand : Prop := ∀ (p : Setup) (H : Bytes → Out) (𝒜 : (Rho → Mat) → Adversary p) (NG N qG a L : ℕ), p.Ok →
  (∀ E, Bounded (𝒜 E) qG a) → 6 ≤ L →
  (𝔼 E, (World.plain H E).Pr (game H E NG N (𝒜 E))) ≤
    (𝔼 E, ∑ g ∈ range NG, (World.plain H E).suf65 true L
      (Band.toStock _ L (Band.Released.toBand _ (toReleased H E g N (𝒜 E))))) +
    NG * (N / 2 ^ 199 + N / 2 ^ 299 + N * L / 2 ^ 25600 + N / 2 ^ 2000) + (qG + p.N * a) * luck p
theorem uniformExpand : UniformExpand := fun p H 𝒜 NG N qG a L hp hb hL => by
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
  have h := Finset.expect_le_expect (s := univ) fun E _ => unforgeable p H E (𝒜 E) NG N qG a L hp (hb E) hL
  refine h.trans ?_
  simp only [Finset.expect_add_distrib, Finset.expect_const univ_nonempty, ← Finset.mul_expect]
  have : (0 : ℝ) ≤ NG := Nat.cast_nonneg _
  gcongr
end Gyre.Engine.BandStrong
