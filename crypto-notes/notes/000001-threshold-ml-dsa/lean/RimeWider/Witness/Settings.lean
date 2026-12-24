import RimeWider.Main
/-! # Witnesses: the settings of proofs/rime-wider.md meet the premises, and controls fail

* A ramp at 17 of 25 with eight corrupt parties has `n = 17` honest parties and holder sets of `g = 9`, and at 7 of 10
  with three corrupt `n = 7` and `g = 4`. Both meet `RampWidths` with pairs and triples, and at 17 of 25 the precision
  of the hidden sum is `1/(24310 v) + (162/17)/σ₂² + (882/85)/σ₃²`.
* On a ramp with seven parties, five signers and two corrupt, the ten hidden pieces match the ten honest sets of three.
* The premise of Lemma 1 can be met for every family of groups. Draws are counted with repeats: a family that draws
  one group twice has `N_G = 2`. A control: with that family, noises of width `ρ` and `γ = 2`, so that
  `1/γ + N_G/σ₀² = 5/2`, a corrupt set that the group misses has precision above 1 in units of `1/ρ²`, and the bound
  fails without its premise. A group that meets the corrupt set carries none of its piece.
* Noises of several widths: two draws of squared widths `5/2` and `10`, one class each, meet the premise of part 3 with
  equality at `γ = 2`, and the corrupt set that both miss has precision exactly `1/ρ²`. No single least width `σ₀`
  meets the premise of part 4, since both draws miss that set.
* The even split meets `Splits` when the signer set has `T` parties. -/
noncomputable section
namespace RimeWider.Witness
open Finset RimeWider

theorem ramp_17_of_25 : RampWidths 17 9 1 (fun _ => 1) {2, 3} where
  pos := one_pos
  noise _ _ := one_ne_zero
  small k hk := by simp only [mem_insert, mem_singleton] at hk; omega
  holders := by norm_num

theorem ramp_7_of_10 : RampWidths 7 4 1 (fun _ => 1) {2, 3} where
  pos := one_pos
  noise _ _ := one_ne_zero
  small k hk := by simp only [mem_insert, mem_singleton] at hk; omega
  holders := by norm_num

theorem precision_17_of_25 (v : ℝ) (σ : ℕ → ℝ) :
    sumPrecision 17 9 v σ {2, 3} = 1 / (24310 * v) + 162 / 17 / σ 2 ^ 2 + 882 / 85 / σ 3 ^ 2 := by
  have h1 : Nat.choose 17 9 = 24310 := by decide
  have h2 : Nat.choose 9 2 = 36 := by decide
  have h3 : Nat.choose 17 2 = 136 := by decide
  have h4 : Nat.choose 9 3 = 84 := by decide
  have h5 : Nat.choose 17 3 = 680 := by decide
  unfold sumPrecision
  rw [sum_pair (by norm_num), h1, h2, h3, h4, h5]
  push_cast
  ring

theorem hidden_seven : (hiddenSets 7 5 {0, 1}).card = 10 ∧ (honestSets 7 5 {0, 1}).card = 10 := by
  decide

/-- Widths that meet Lemma 1's premise for any family with at least one draw that misses some set: `γ = 2` and every
noise of width `σ₀ ρ` with `σ₀ = √(2 N_G)`. -/
theorem group_premise {N T : ℕ} {ι : Type} [Fintype ι] (G : ι → Finset (Fin N)) (h : 0 < largestCount N T G)
    {ρ : ℝ} (hρ : ρ ≠ 0) :
    GroupWidths 2 ρ (fun _ : ι => √(2 * largestCount N T G)) ∧
      1 / (2 : ℝ) + largestCount N T G / √(2 * largestCount N T G) ^ 2 ≤ 1 := by
  have hpos : (0 : ℝ) < largestCount N T G := by exact_mod_cast h
  refine ⟨⟨two_pos, fun _ => (Real.sqrt_pos.2 (by positivity)).ne', hρ⟩, ?_⟩
  rw [Real.sq_sqrt (by positivity)]
  field_simp
  norm_num

/-- The one set of one of three parties, `{1}`. -/
def one : PieceSet 3 2 := ⟨{1}, rfl⟩

/-- A family that draws the group `{0}` twice. -/
def twice : Fin 2 → Finset (Fin 3) := fun _ => {0}

/-- Both draws miss `{1}`, so they count twice, and `N_G = 2` though the family has one distinct group. -/
theorem control_repeats : nStar twice one = 2 ∧ largestCount 3 2 twice = 2 := by
  decide

/-- Without the premise the bound fails: `1/2 + 2/1 = 5/2 > 1`. -/
theorem control_precision : 1 < groupPrecision 2 1 (fun _ => 1) twice one := by
  have h : (missing twice one).card = 2 := control_repeats.1
  unfold groupPrecision info
  simp only [one_pow, inv_one, sum_const, nsmul_eq_mul, mul_one, h]
  norm_num

/-- The group `{0, 1}` meets the corrupt set `{1}`, so its bare estimate is its noise alone. -/
theorem control_bare (s : PieceSet 3 2 → ℤ) (ζ : ℤ) :
    estimate s ζ {0, 1} - held (Function.update s one 0) {0, 1} = ζ := by
  rw [(groupPosterior 3 2 (Fin 2) twice).1 s ζ one {0, 1}, if_neg (by decide), zero_add]

/-- Two draws, of the groups `{0}` and `{2}`, both of which miss the corrupt set `{1}`. -/
def two : Fin 2 → Finset (Fin 3) := fun j => if j = 0 then {0} else {2}

/-- Their noise widths, in units of `ρ`: squares `5/2` and `10`. -/
def widths : Fin 2 → ℝ := fun j => if j = 0 then √(5 / 2) else √10

theorem counts_two : largestCount 3 2 two = 2 ∧ largestCountOf 3 2 two id 0 = 1 ∧ largestCountOf 3 2 two id 1 = 1 ∧
    missing two one = univ := by
  decide

/-- Each draw in a class of its own meets part 3's premise with equality, and the precision at `{1}` is exactly
`1/ρ²` with `ρ = 1`; no least width meets part 4's premise, since `N_G = 2` and `σ₀² ≤ 5/2`. -/
theorem several_widths : 1 / (2 : ℝ) + ∑ c, (largestCountOf 3 2 two id c : ℝ) / widths c ^ 2 = 1 ∧
    groupPrecision 2 1 widths two one = 1 ∧
    ∀ σ₀ : ℝ, σ₀ ≠ 0 → (∀ j, σ₀ ^ 2 ≤ widths j ^ 2) → 1 < 1 / (2 : ℝ) + largestCount 3 2 two / σ₀ ^ 2 := by
  obtain ⟨h2, h0, h1, hm⟩ := counts_two
  have hw0 : widths 0 ^ 2 = 5 / 2 := by
    simp only [widths, if_true]
    rw [Real.sq_sqrt (by norm_num)]
  have hw1 : widths 1 ^ 2 = 10 := by
    simp only [widths, if_neg (by decide : (1 : Fin 2) ≠ 0)]
    rw [Real.sq_sqrt (by norm_num)]
  refine ⟨?_, ?_, fun σ₀ hσ₀ hle => ?_⟩
  · rw [Fin.sum_univ_two, h0, h1, hw0, hw1]
    norm_num
  · unfold groupPrecision info
    rw [hm, Fin.sum_univ_two, hw0, hw1]
    norm_num
  · have hs := hle 0
    rw [hw0] at hs
    have hpos : 0 < σ₀ ^ 2 := by positivity
    have h45 : (4 : ℝ) / 5 ≤ 2 / σ₀ ^ 2 := by
      rw [le_div_iff₀ hpos]
      nlinarith
    rw [h2]
    push_cast
    linarith

/-- Part 3 applies to these two widths, and bounds the precision at every corrupt set. -/
theorem several_widths_bound (C : PieceSet 3 2) : groupPrecision 2 1 widths two C ≤ 1 / 1 ^ 2 := by
  have hne : ∀ j, widths j ≠ 0 := fun j => by
    unfold widths
    split_ifs <;> exact (Real.sqrt_pos.2 (by norm_num)).ne'
  exact ((groupPosterior 3 2 (Fin 2) two).2 2 1 widths ⟨two_pos, hne, one_ne_zero⟩).2.1 (Fin 2) id widths hne
    (fun _ => le_rfl) several_widths.1.le C

/-- The even split: each holder in `S` takes an equal part of the piece. -/
theorem even_splits {N T : ℕ} (hT : 0 < T) (S : Finset (Fin N)) (hS : S.card = T) :
    Splits (T := T) S (fun U (x : ℝ) _ => x / (S \ U.1).card) := by
  intro U x
  have hpos : 0 < (S \ U.1).card := by
    have := le_card_sdiff U.1 S
    rw [hS, U.2] at this
    omega
  rw [sum_const, nsmul_eq_mul]
  have : ((S \ U.1).card : ℝ) ≠ 0 := by exact_mod_cast hpos.ne'
  field_simp

end RimeWider.Witness
