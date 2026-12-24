import Common.Regularity.Main
import Common.LowBits.Proof.Typical
import Common.LowBits.Proof.Pinned
import Common.LowBits.Proof.SignsPlan
/-! # The premises can be met, and the bound on the low bits is sharp

Under a constant hash function and the zero key the signer still signs, so a typical key exists at `L = 814`. For each
typical key some signatures reach the bound `B`, so the inequalities with `B - 1` would exclude the true `t₀`. -/
noncomputable section
namespace Common.LowBits.Witness
open Classical Finset Regularity
open scoped BigOperators

/-- A hash function, a matrix and a short key that are typical in the sense of `ForTypicalKeys`. -/
def TypicalKey : Prop := ∀ pre, ∃ H expandA rho s, (size s.1 ≤ 4 ∧ size s.2 ≤ 4) ∧
  failKey (.plain H expandA) pre 814 (rho, expandA rho) s ≤ 1 / 2 ∧ 814 * 2 ^ 27 * fine (expandA rho) ≤ 1
/-- Under a typical key, a probe shows a value at distance exactly `B` from `c t₀` with a positive chance. -/
def Sharp : Prop := ∀ H expandA pre (L : ℕ) a s, (size s.1 ≤ 4 ∧ size s.2 ≤ 4) →
  failKey (.plain H expandA) pre L a s ≤ 1 / 2 → L * 2 ^ 27 * fine a.2 ≤ 1 →
  0 < chance (probeLaw H pre L a s) fun x => ∃ r ∈ x, ∃ k, |r.u k - scale r.c (low (image a.2 s)) k| = 261691

theorem sharp (cut : AttemptCut) : Sharp := by
  intro H E pre L a s hs hf hA
  rw [failKey_plain] at hf
  have := (rate hf hA).trans (probe_cut cut Main.meanFine.1 H pre L a hs 0 (δ := 1) one_ne_zero)
  refine lt_of_lt_of_le (by norm_num) (this.trans (chance_mono fun x _ h => ?_))
  obtain ⟨r, hr, j, ⟨e, -⟩ | ⟨e, -⟩⟩ := h
  exacts [⟨r, hr, _, by rw [e]; rfl⟩, ⟨r, hr, _, by rw [e]; rfl⟩]

theorem loop_none {α : Type} (P : PMF (Option α)) (n : ℕ) : chance (loop P n) (· = none) = chance P (· = none) ^ n := by
  have flip (Q : PMF (Option α)) : chance Q (fun x => ∃ a ∈ x, True) = 1 - chance Q (· = none) := by
    rw [← chance_not]
    exact chance_congr fun x _ => by cases x <;> simp
  induction n with
  | zero => simp [loop, chance_pure]
  | succ n ih =>
    have := chance_loop P n fun _ => True
    rw [flip, flip, flip, ih] at this
    rw [pow_succ]
    linarith

theorem ball_zero_ne : sampleInBall 0 ≠ 0 := fun h => absurd (congrFun h 0) (by decide +kernel)

theorem big (n : ℕ) (h : 14 ≤ n) : (10000 : ℝ) ≤ 2 ^ n := le_trans (by norm_num) (pow_le_pow_right₀ one_le_two h)

theorem typicalKey (signs : FixedChallenge) : TypicalKey := by
  intro pre
  obtain ⟨A, -, hA⟩ := exists_le_of_expect_le univ_nonempty Main.meanFine.2
  have short : ShortKey 0 := by simp [ShortKey, size]
  refine ⟨fun _ => 0, fun _ => A, default, 0, short, ?_, ?_⟩
  · rw [failKey_plain, failAt, probeLaw]
    refine chance_bind_le fun m _ => ?_
    have zero : low (image A 0) = 0 := by
      have e (n : ℕ) : modq (0 : Vec n ℤ) = 0 := funext fun _ => Int.cast_zero
      funext k
      rw [low_form, image, Prod.fst_zero, Prod.snd_zero, e, e, app_zero, add_zero, Pi.zero_apply, ZMod.val_zero]
      rfl
    have one := signs A 0 (muOf (fun _ => 0) (default, A) 0 m) 0 short (by simp [zero, energy, scale, ringMul])
    rw [chance_not] at one
    have small : fine A ≤ 1 / 10000 := hA.trans (one_div_le_one_div_of_le (by norm_num) (big 395 (by norm_num)))
    rw [chance_map, chance_congr (F := (· = none)) fun x _ => by cases x <;> simp [show ∀ σ, (rowOf (fun _ => 0) A 0 σ).c = sampleInBall 0 from fun _ => by rw [rowOf, Row.of], ball_zero_ne],
      signLaw_eq, loop_none]
    refine (pow_le_pow_left₀ (chance_nonneg _ _) (show _ ≤ (0.991 : ℝ) by linarith) _).trans ?_
    refine (pow_le_pow_of_le_one (by norm_num) (by norm_num) (show 100 ≤ 814 by norm_num)).trans (by norm_num)
  · refine (mul_le_mul_of_nonneg_left hA (by positivity)).trans ?_
    rw [show (395 : ℕ) = 368 + 27 from rfl, pow_add, mul_one_div, div_le_one (by positivity)]
    exact mul_le_mul_of_nonneg_right (le_trans (by norm_num) (big 368 (by norm_num))) (by positivity)
end Common.LowBits.Witness
