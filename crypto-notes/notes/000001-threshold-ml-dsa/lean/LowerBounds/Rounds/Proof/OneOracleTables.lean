import LowerBounds.Rounds.Proof.OneOracleTies
import LowerBounds.Rounds.Proof.BalanceGood
/-! # Good tables from the least bound of Appendix C

From 221 bytes on, a table of streams is balanced but for a share $2^{-1000}$, and a share of at most $2^{-340}$ of its
hash values runs out on average. By Markov's bound, all but a share $2^{-120}$ of the tables leave at most $2^{-220}$ of
the hash values without a challenge. On one oracle the table of streams is a uniform table, so the same holds there. -/
noncomputable section
namespace LowerBounds.Rounds
open Classical Function Finset LowerBounds.Oracle Fips204
attribute [local irreducible] challenges
set_option exponentiation.threshold 1100

/-- A table of streams is *fit* if its format is balanced, and at most a share $2^{-220}$ of the hash values runs out. -/
def FitTable (X : Xof) (b : Bound) (c₀ : Chal) {n : ℕ} (G : Str 48 → Fin n → Fin 256) : Prop :=
  (∀ pk, (ballFmt (withStream X G) b c₀ pk).Balanced (0.999 / ballSize 49) (1.001 / ballSize 49)) ∧
    pr (fun y : Str 48 => sampleInBall ml65 (withStream X G) b y.1 = none) ≤ 1 / 2 ^ 220

/-- Markov's bound for a chance. -/
theorem pr_gt_le {α : Type} [Fintype α] [Nonempty α] (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) {a : ℝ} (ha : 0 < a) :
    pr (fun x => a < f x) ≤ avg f / a := by
  rw [pr_eq, le_div_iff₀ ha, ← avg_mul_right]
  refine avg_mono fun x => ?_
  by_cases h : a < f x
  · rw [ind_pos h, one_mul]; exact h.le
  · rw [ind_neg h, zero_mul]; exact hf x

theorem fit_tables (X : Xof) (b : Bound) (n : ℕ) (c₀ : Chal) (h1 : 221 ≤ b.ball) (h2 : b.ball ≤ n) :
    1 - 1 / 2 ^ 119 ≤ pr fun G : Str 48 → Fin n → Fin 256 => FitTable X b c₀ G := by
  have hbal := balance_proof X b n c₀ [] h1 h2
  have nb := pr_not fun G : Str 48 → Fin n → Fin 256 =>
    (ballFmt (withStream X G) b c₀ []).Balanced (0.999 / ballSize 49) (1.001 / ballSize 49)
  let f : (Str 48 → Fin n → Fin 256) → ℝ := fun G => pr fun y : Str 48 => sampleInBall ml65 (withStream X G) b y.1 = none
  have hmean : avg f ≤ 1 / 2 ^ 340 := by
    simp only [f, pr_eq]
    rw [avg_comm]
    refine avg_le fun y => ?_
    rw [← pr_eq]
    simp_rw [sib_withStream]
    rw [pr_row (fun o => ballOf b o = none) y, pr_none]
    exact (miss_le h1 h2).2
  have mk := pr_gt_le f (fun G => pr_nonneg _) (a := 1 / 2 ^ 220) (by positivity)
  have hm : avg f / (1 / 2 ^ 220) ≤ 1 / 2 ^ 120 := by
    rw [div_le_iff₀ (by positivity)]
    calc avg f ≤ 1 / 2 ^ 340 := hmean
      _ = 1 / 2 ^ 120 * (1 / 2 ^ 220) := by norm_num
  have sub : ∀ G : Str 48 → Fin n → Fin 256, ¬ FitTable X b c₀ G →
      ¬ (ballFmt (withStream X G) b c₀ []).Balanced (0.999 / ballSize 49) (1.001 / ballSize 49) ∨ 1 / 2 ^ 220 < f G := by
    intro G h
    by_cases hb : (ballFmt (withStream X G) b c₀ []).Balanced (0.999 / ballSize 49) (1.001 / ballSize 49)
    · right
      by_contra k
      exact h ⟨fun pk => (balanced_chal _ b c₀ pk _ _).2 ((balanced_chal _ b c₀ [] _ _).1 hb), not_lt.1 k⟩
    · exact Or.inl hb
  have := (pr_mono sub).trans (pr_or_le _ _)
  have := pr_not (FitTable X b c₀ (n := n))
  have : (1 : ℝ) / 2 ^ 1000 + 1 / 2 ^ 120 ≤ 1 / 2 ^ 119 := by norm_num
  linarith

/-- The values of a uniform table at distinct points form a uniform table. -/
theorem pr_comp_inj {X Y ι : Type} [Fintype X] [DecidableEq X] [Fintype Y] [Nonempty Y] [Fintype ι] [DecidableEq ι]
    {e : ι → X} (he : Injective e) (E : (ι → Y) → Prop) : pr (fun H : X → Y => E (H ∘ e)) = pr E := by
  rw [pr_eq, pr_eq, avg_extend he]
  have k : ∀ (H : X → Y) (T : ι → Y), extend e T H ∘ e = T := fun H T => funext fun i => he.extend_apply T H i
  simp only [k]
  exact avg_const _

theorem streamsOf_eq {ℓ nb : ℕ} (hℓ : 48 ≤ ℓ) (O : Input ℓ → Answer nb) :
    streamsOf O = O ∘ fun y : Str 48 => (⟨y.1, by rw [y.2]; exact hℓ⟩ : Input ℓ) := by
  funext y; simp [streamsOf, hℓ]

/-- **Fit tables on one oracle.** The table of streams of a uniform oracle is fit, but for a share $2^{-119}$. -/
theorem fit_oracle {ℓ nb : ℕ} (hℓ : 48 ≤ ℓ) (X : Xof) (b : Bound) (c₀ : Chal) (h1 : 221 ≤ b.ball) (h2 : b.ball ≤ nb) :
    1 - 1 / 2 ^ 119 ≤ pr fun O : Input ℓ → Answer nb => FitTable X b c₀ (streamsOf O) := by
  have he : Injective fun y : Str 48 => (⟨y.1, by rw [y.2]; exact hℓ⟩ : Input ℓ) := fun y y' h =>
    List.Vector.eq _ _ (congrArg (fun x : Input ℓ => x.1) h)
  simp only [streamsOf_eq hℓ]
  rw [pr_comp_inj he (FitTable X b c₀)]
  exact fit_tables X b nb c₀ h1 h2

end LowerBounds.Rounds
