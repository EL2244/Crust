import Gyre.Band.Records.Statement
import Gyre.Records.Proof.Standard
import Gyre.Band.Corollary
import Common.LowBits.Mean.Main
/-! # Wide masks on real links with resharing: the claims from the one on the ideal service -/
noncomputable section
namespace Gyre.Band.Records
open Common Classical Fips204 Gyre.Records
open Finset hiding image
open Gyre.Engine (Setup)
open Gyre.Band.Engine (band)
open scoped BigOperators

theorem unforgeable_of (h : Hides band) : Unforgeable := by
  intro p π _ enc H E 𝒜 NG N Q a L ok hL W B F
  have hb := (h p π enc H E 𝒜 NG N Q a ok).2
  refine ⟨?_, fun g => asksOnce' _ L N _ ((Reshare.Main.realizes p H E _ 0 N _ _ hb).2 g)⟩
  have h₁ := toIdeal h p π enc H E 𝒜 NG N Q a ok
  have h₂ := Reshare.Main.unforgeable p H E _ NG N _ a L hb hL
  dsimp only at h₂
  rw [luck_eq] at h₂; rw [oracleTerms]; linarith
theorem fromHighBits_of (u : Unforgeable) : FromHighBits := by
  intro p π _ enc H E 𝒜 NG N Q a L n pre R ok hL W B F
  obtain ⟨h, c⟩ := u p π enc H E 𝒜 NG N Q a L ok hL
  refine ⟨h.trans (add_le_add_left (add_le_add_left (add_le_add_left ((sum_le_sum fun g _ =>
    (LowBits.Main.forTypicalKeys H E Stock.key L pre R n _ fun s hs => Stock.key_short hs).1).trans_eq ?_) _) _) _),
    fun g => LowBits.Main.asks W pre R n _ N (c g)⟩
  simp only [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, mul_add]
  rfl
theorem toStandard_of (u : Unforgeable) : ToStandard := by
  intro p π _ enc X b 𝒜 NG N Q a n pre R ok hL hb H E F
  obtain ⟨h, c⟩ := u p π enc H E (decoded 𝒜) NG N Q a b.tries ok hL
  have step g := Standard.toStandard (X := X) hb pre R n N false (F g) (c g)
  refine ⟨(onBytes_le hb _ enc NG N 𝒜).trans ?_, fun g => (step g).2⟩
  have hs := sum_le_sum (s := range NG) fun g _ => (step g).1
  simp only [Fixed.ideal, Bool.false_eq_true, if_false] at hs
  simp only [Standard.bandLoss] at h ⊢
  linarith
attribute [local irreducible] irregular Regularity.fine in
set_option exponentiation.threshold 600 in
/-- The term on ExpandA, in the mean over functions with uniform values. -/
theorem expand_mean {Ω : Type} [Fintype Ω] [Nonempty Ω] (E : Ω → Rho → Mat) (hE : ∀ (g : Mat → ℝ) rho, 𝔼 ω, g (E ω rho) = 𝔼 A : Mat, g A)
    (N : ℕ) : 𝔼 ω, 𝔼 rho, min 1 (N * (irregular (E ω rho) + 7 / 4 * Regularity.fine (E ω rho))) ≤ (N : ℝ) / 2 ^ 199 := by
  rw [expect_comm]
  rw [expect_congr rfl fun rho _ => hE (fun A => min 1 (N * (irregular A + 7 / 4 * Regularity.fine A))) rho,
    expect_const univ_nonempty]
  have h := expect_le_expect (s := univ) fun A _ => min_mul_le N (x := irregular A + 7 / 4 * Regularity.fine A)
  rw [← mul_expect] at h
  have h' := mul_le_mul_of_nonneg_left Band.small (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
  rw [mul_one_div] at h'
  exact h.trans h'
attribute [local irreducible] irregular Regularity.fine in
set_option exponentiation.threshold 600 in
theorem uniformExpand_of (u : Unforgeable) : UniformExpand := by
  intro Ω _ _ E hE p π _ enc H 𝒜 NG N Q a L fair hL B F
  refine ⟨?_, fun ω => (u p (π ω) (enc ω) (H ω) (E ω) (𝒜 ω) NG N Q a L (fair ω) hL).2⟩
  have h := expect_le_expect (s := univ) fun ω _ => (u p (π ω) (enc ω) (H ω) (E ω) (𝒜 ω) NG N Q a L (fair ω) hL).1
  have hs' := mul_le_mul_of_nonneg_left (expand_mean E hE N) (Nat.cast_nonneg NG : (0 : ℝ) ≤ NG)
  simp only [expect_add_distrib, Fintype.expect_const, ← mul_expect] at h ⊢
  rw [mul_add (NG : ℝ)] at h ⊢
  simp only [B, F]
  linarith
theorem gathered (G S A c₁ c₂ M n₁ n₂ K O u : ℝ) (h₁ : G * M ≤ G * n₁) (h₂ : G * (c₁ + c₂) ≤ G * u) :
    S + G * (A + c₁ + c₂) + G * (M + n₂) + K + O ≤ S + K + O + G * A + G * (u + n₁ + n₂) := by nlinarith
attribute [local irreducible] irregular Regularity.fine in
set_option exponentiation.threshold 600 in
set_option maxRecDepth 100000 in
/-- The bound at one table, in the mean over ExpandA. -/
theorem at_table (u : FromHighBits) {p : Setup} {π : (Bytes → Out) → (Rho → Mat) → Primitives} [∀ H E, Inhabited (π H E).sig.Sig]
    {enc : ∀ H E, Text p (π H E) → Bytes} {𝒜 : ∀ H E, Adversary p (π H E)} (NG N : ℕ) {Q a L : ℕ} (pre) (R : LowBits.Solver)
    (fair : ∀ H E, Fair p (π H E) (enc H E) (𝒜 H E) Q a) (lo : 814 ≤ L) (H) : winsAt p π enc 𝒜 NG N H ≤
      termsAt p π enc 𝒜 NG N Q a L pre R H + NG * LowBits.Mean.share pre L H + NG * (1 / 2 ^ 203 + N / 2 ^ 199 + N / 2 ^ 299) := by
  have hs := expand_mean (fun E : Rho → Mat => E) (fun g rho => Online.expect_seed g rho) N
  have c : LowBits.cone (2 ^ 38) ≤ 1 / 2 ^ 256 := LowBits.Main.count
  have n0 : (0 : ℝ) ≤ NG := Nat.cast_nonneg _
  refine (expect_le_expect fun E _ => (u p (π H E) (enc H E) H E (𝒜 H E) NG N Q a L (2 ^ 38) pre R (fair H E) (by omega)).1).trans ?_
  simp only [termsAt, expect_add_distrib, expect_const univ_nonempty, ← mul_expect, LowBits.Mean.share]
  have w : (1 / 2 ^ 256 + ((2 ^ 38 : ℕ) : ℝ) / 2 ^ 512) ≤ 1 / 2 ^ 203 := by norm_num
  exact gathered _ _ _ _ _ _ _ _ _ _ _ (mul_le_mul_of_nonneg_left hs n0) (mul_le_mul_of_nonneg_left ((add_le_add_left c _).trans w) n0)
theorem atRandom_of (u : FromHighBits) : AtRandom := fun p π _ enc 𝒜 NG N Q a L pre R fair lo hi =>
  ⟨(LowBits.Mean.closes pre L NG _ _ _ lo hi (by positivity) (at_table u NG N pre R fair lo)).trans_eq (congrArg _ (congrArg _ (by ring))),
    fun H E => (u p (π H E) (enc H E) H E (𝒜 H E) NG N Q a L (2 ^ 38) pre R (fair H E) (by omega)).2⟩
theorem atRandomOuter_of (u : FromHighBits) : AtRandomOuter := fun _ _ _ _ _ NG N _ _ L pre R fair lo hi G m h => by
  obtain ⟨F, mF, hF, b⟩ := LowBits.Mean.outer pre L NG _ G _ lo hi (by positivity) m fun H =>
    (at_table u NG N pre R fair lo H).trans (add_le_add_left (add_le_add_left (h H) _) _)
  exact ⟨F, mF, hF, b.trans_eq (congrArg _ (congrArg _ (by ring)))⟩
theorem atRandomSigned_of (u : FromHighBits) : AtRandomSigned := fun _ _ _ _ _ NG N _ _ L pre R fair lo hi i j =>
  (LowBits.Mean.signed pre L NG _ _ _ lo hi (at_table u NG N pre R fair lo) i j).trans_eq (by ring)
end Gyre.Band.Records
