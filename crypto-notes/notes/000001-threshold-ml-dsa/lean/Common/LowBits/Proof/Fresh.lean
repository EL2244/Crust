import Common.LowBits.Proof.FreshGame
/-! # The claim for stock keys -/
set_option exponentiation.threshold 1300
noncomputable section
namespace Common.LowBits
open Classical Finset Regularity
open scoped BigOperators ENNReal
variable {W : World}

theorem mem_boxInt {n : ℕ} {v : Vec n ℤ} (h : v ∈ (boxInt n (-4) 8).support) : size v ≤ 4 := by
  obtain ⟨u, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h
  refine size_le_iff.2 fun i => abs_le.2 ?_
  have := (u i).2
  constructor <;> push_cast <;> omega
theorem short_key : Short Stock.key := fun s hs => by
  obtain ⟨s1, h1, hs⟩ := (PMF.mem_support_bind_iff ..).1 hs
  obtain ⟨s2, h2, hs⟩ := (PMF.mem_support_bind_iff ..).1 hs
  obtain rfl : s = (s1, s2) := (PMF.mem_support_pure_iff ..).1 hs
  exact ⟨mem_boxInt h1, mem_boxInt h2⟩

theorem irregular_le : mean (unif Mat) (fun A => oneIf (¬ fine A ≤ 1 / 2 ^ 190)) ≤ .ofReal (1 / 2 ^ 205) := by
  refine le_trans (mean_mono (g := fun A => .ofReal (2 ^ 190 * fine A)) fun A => ?_) ?_
  · unfold oneIf
    split_ifs with c
    · exact zero_le
    · rw [ENNReal.one_le_ofReal, ← div_le_iff₀' (by positivity)]
      exact (not_le.1 c).le
  · rw [mean_unif_ofReal fun A => mul_nonneg (by positivity) (Main.meanFine.1 A), ← mul_expect]
    exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left Main.meanFine.2 (by positivity)).trans (by norm_num))

theorem power_le : (2 ^ 1200 * .ofReal 0.443 ^ 1200 : ℝ≥0∞) ≤ .ofReal (1 / 2 ^ 205) := by
  have (m : ℕ) (e : m = 6 * 200) : (2 ^ m * .ofReal 0.443 ^ m : ℝ≥0∞) ≤ .ofReal (1 / 2 ^ 205) := by
    rw [← mul_pow, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_pow (by norm_num), e, pow_mul]
    refine ENNReal.ofReal_le_ofReal ((pow_le_pow_left₀ (by positivity)
      (show ((2 : ℝ) * 0.443) ^ 6 ≤ 0.484 by norm_num) 200).trans ?_)
    rw [show 200 = 40 * 5 from rfl, pow_mul]
    exact (pow_le_pow_left₀ (by positivity) (show (0.484 : ℝ) ^ 40 ≤ 1 / 2 ^ 41 by norm_num) 5).trans (by norm_num)
  exact this 1200 rfl

theorem table_le {L : ℕ} (hi : L ≤ 2 ^ 64) : 0 + 1200 * (2 * L + 3) ≤ 2 ^ 80 := by omega

theorem miss_stock {T : Settles W (unif (Rho × Mat))} (Z : Lazy T) (fits : AlwaysFits) (pinned : Pinned)
    (keys : MostKeysLight) (moment : BallMoment) (zero : BallZero) (fixedC : FixedChallenge) {L : ℕ} (lo : 814 ≤ L)
    (hi : L ≤ 2 ^ 64) (pre : Bytes) (S : Solver) (N : ℕ) : ∀ s ∈ W.env.start.support,
    mean (unif (Rho × Mat)) (fun a => mean Stock.key fun k => missAt W pre L S N a k s) ≤ .ofReal (1 / 2 ^ 200 + cone N) := by
  intro s hs
  have few : Few T s 0 := ⟨∅, le_rfl, fun x o h => absurd h (Z.start s hs x o)⟩
  have each (a : Rho × Mat) : mean Stock.key (fun k => missAt W pre L S N a k s) ≤
      mean Stock.key (fun k => oneIf (¬ Light (low (image a.2 k)))) + (oneIf (¬ fine a.2 ≤ 1 / 2 ^ 190) +
        (.ofReal (1 / 2 ^ 205) + .ofReal (cone N))) := by
    rw [← mean_const Stock.key (oneIf _ + _), ← mean_add]
    refine mean_mono_on fun k hk => ?_
    have one : missAt W pre L S N a k s ≤ 1 := val_le fun _ => oneIf_le_one _
    by_cases light : Light (low (image a.2 k)); swap
    · exact one.trans (le_trans (if_pos light).ge le_self_add)
    by_cases hA : fine a.2 ≤ 1 / 2 ^ 190; swap
    · exact one.trans (le_trans (if_pos hA).ge (le_self_add.trans le_add_self))
    refine le_trans ?_ (le_add_self.trans le_add_self)
    have regular : L * 2 ^ 27 * fine a.2 ≤ 1 := by
      have : (L : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hi
      have f0 := Main.meanFine.1 a.2
      calc _ ≤ 2 ^ 64 * 2 ^ 27 * (1 / 2 ^ 190 : ℝ) :=
            mul_le_mul (mul_le_mul_of_nonneg_right this (by positivity)) hA f0 (by positivity)
        _ ≤ 1 := by norm_num
    refine (miss_pow T fits pinned pre L a (short_key k hk) regular S N 1200 s).trans (add_le_add (le_trans ?_ power_le) le_rfl)
    exact mul_le_mul_right (probes_fail Z moment zero fixedC (short_key k hk) light hA pre lo hi 1200 few (table_le hi)) _
  have heavy : mean (unif Mat) (fun A => mean Stock.key fun k => oneIf (¬ Light (low (image A k)))) ≤
      .ofReal (1 / 2 ^ 205) := by
    refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal keys)
    rw [← mean_oneIf, mean_bind]
    exact congrArg _ (funext fun A => (mean_map Stock.key (fun s => low (image A s)) fun t => oneIf (¬ Light t)).symm)
  refine (mean_mono each).trans ?_
  rw [mean_add, mean_add, mean_const, Common.mean_unif_prod, Common.mean_unif_prod]
  dsimp only
  rw [mean_const, mean_const]
  refine (add_le_add heavy (add_le_add irregular_le le_rfl)).trans ?_
  have c0 := cone_nonneg N
  rw [← ENNReal.ofReal_add (by positivity) c0, ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have : (1 / 2 ^ 205 + 1 / 2 ^ 205 + 1 / 2 ^ 205 : ℝ) ≤ 1 / 2 ^ 200 := by norm_num
  linarith

theorem forStockKeys (fits : AlwaysFits) (pinned : Pinned) (keys : MostKeysLight) (moment : BallMoment) (zero : BallZero)
    (fixedC : FixedChallenge) : ForStockKeys := by
  intro L lo hi Tight
  have main {W : World} {T : Settles W (unif (Rho × Mat))} (Z : Lazy T) : Tight W := by
    intro pre S N 𝒜
    have c0 := cone_nonneg N
    have miss := miss_stock Z fits pinned keys moment zero fixedC lo hi pre S N
    refine ⟨?_, ?_⟩
    · refine (euf_eq ..).trans_le (le_trans (play_le_miss T pre S N (by positivity) miss 𝒜 fun x l log a b c => ?_)
        (add_le_add_left (euf_eq ..).ge _))
      rw [List.map_append] at c
      exact (List.mem_append.1 c).elim b a
    · refine (suf_eq ..).trans_le (le_trans (play_le_miss T pre S N (by positivity) miss 𝒜 fun x l log a b c => ?_)
        (add_le_add_left (suf_eq ..).ge _))
      exact (List.mem_append.1 c).elim b fun d => a (List.mem_map.2 ⟨_, d, rfl⟩)
  exact ⟨main lazyRom, fun _ _ ν => main (lazyRomWith ν)⟩
end Common.LowBits
