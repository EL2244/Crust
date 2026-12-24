import LowerBounds.Rounds.Proof.BalanceSets
/-! # Witnesses for the balance at the three sets

At the 256 bytes of the code, the premise on balance of `Level` is met at each set. The controls show what the fixed challenge
and the bound of 230 bytes are needed for at ML-DSA-87. -/
noncomputable section
namespace LowerBounds.Rounds.Sets.Witness
open Classical Common Fips204 LowerBounds.Oracle LowerBounds.Rounds
open scoped ENNReal
attribute [local irreducible] challenges
set_option exponentiation.threshold 2100

/-- At 256 bytes, each set is balanced for all tables but a share $2^{-1000}$. -/
theorem balanced_at_256 (p : Params) (hp : Stock p) (X : Xof) (b : Bound) (hb : b.ball = 256) (c₀ : Chal p) (pk : Bytes) :
    1 - 1 / 2 ^ 1000 ≤ pr fun G : Hash p → Fin 256 → Fin 256 =>
      (ballFmt p (withStream p X G) b c₀ pk).Balanced (0.999 / ballSize p.tau) (1.001 / ballSize p.tau) :=
  balance_proof p hp X b 256 c₀ pk (by unfold cap; split_ifs <;> omega) hb.le

/-- At ML-DSA-65 the format is that of `Statement/Balance`. -/
theorem same_at_65 (X : Xof) (b : Bound) (c₀ : Chal ml65) (pk : Bytes) :
    ballFmt ml65 X b c₀ pk = Rounds.ballFmt X b c₀ pk := rfl

theorem st87 : Stock ml87 := Or.inr (Or.inr rfl)

theorem miss_ge {b : Bound} {n e m : ℕ} (h1 : 8 ≤ b.ball) (h2 : b.ball ≤ n) (hm : b.ball - 8 = m)
    (r : 256 ^ m ≤ misses 256 (255 - ·) m (256 - 60) 60 * 2 ^ e) : 1 / 2 ^ e ≤ miss ml87 b n := by
  subst hm
  have eq : ballOn ml87 b n [] none = missRate 256 (255 - ·) (b.ball - 8) (256 - 60) 60 :=
    (Count.ballExact ml87 st87 b n [] h1 h2).1
  rw [miss, eq, missRate, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_pow, ENNReal.toReal_natCast,
    div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact_mod_cast r

theorem low_221 : 256 ^ 213 ≤ misses 256 (255 - ·) 213 (256 - 60) 60 * 2 ^ 259 := by
  rw [Count.misses_fast]; decide +kernel
theorem low_256 : 256 ^ 248 ≤ misses 256 (255 - ·) 248 (256 - 60) 60 * 2 ^ 332 := by
  rw [Count.misses_fast]; decide +kernel
theorem ball60_ge : (2 : ℝ) ^ 257 ≤ ballSize 60 := by
  have : 2 ^ 257 ≤ ballSize 60 := by rw [ball60]; decide +kernel
  exact_mod_cast this
theorem card87 : (Fintype.card (Hash ml87) : ℝ) = 2 ^ 512 := by
  rw [card_hash, show ml87.lambda / 4 = 64 from rfl]; norm_num

theorem ind_getD {C : Type} (x : Option C) (c : C) : ind (x.getD c = c) = ind (x = some c) + ind (x = none) := by
  cases x <;> simp [ind]

/-- **Control.** At ML-DSA-87 and the 221 bytes of Appendix C, the fixed challenge takes too large a share, and at most a
share $2^{-2000}$ of the tables is balanced. -/
theorem least_unbalanced (X : Xof) (b : Bound) (hb : b.ball = 221) (c₀ : Chal ml87) (pk : Bytes) :
    pr (fun G : Hash ml87 → Fin 221 → Fin 256 =>
      (ballFmt ml87 (withStream ml87 X G) b c₀ pk).Balanced (0.999 / ballSize 60) (1.001 / ballSize 60)) ≤ 1 / 2 ^ 2000 := by
  have h8 : 8 ≤ b.ball := by omega
  have lo := miss_ge h8 hb.le (by omega) low_221
  have hi := miss_of_rate st87 h8 hb.le (Count.rare.1 b.ball hb.ge).2.2
  have B1 := ball60_ge
  have B2 := ball60_le
  have B0 : (0 : ℝ) < ballSize 60 := lt_of_lt_of_le (by positivity) B1
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = 2 ^ 512 / ballSize 60 := ⟨_, rfl⟩
  have hN : (2 : ℝ) ^ 512 = r * ballSize 60 := by rw [hr]; field_simp
  have r0 : (2 : ℝ) ^ 254 ≤ r := by rw [hr, le_div_iff₀ B0]; linarith
  let E (o : Fin 221 → Fin 256) : Prop := (rowChal st87 b o).getD c₀ = c₀
  have mass : pr E = (1 - miss ml87 b 221) / ballSize 60 + miss ml87 b 221 := by
    have s := pr_some st87 h8 hb.le c₀
    have n := pr_none (p := ml87) b 221
    rw [show ml87.tau = 60 from rfl] at s
    rw [← s]
    nth_rewrite 1 [← n]
    rw [pr_eq, pr_eq, pr_eq, ← avg_add]
    refine congrArg avg (funext fun o => ?_)
    rw [← rowChal_none st87]
    exact ind_getD _ _
  have mean : 1.2 * r ≤ Fintype.card (Hash ml87) * pr E := by
    have m1 : 1 / 4 ≤ miss ml87 b 221 * ballSize 60 :=
      le_trans (by norm_num) (mul_le_mul lo B1 (by positivity) (le_trans (by positivity) lo))
    have m2 : miss ml87 b 221 ≤ 0.01 := hi.trans (by norm_num)
    have e (B m : ℝ) (h : 0 < B) : r * B * ((1 - m) / B + m) = r * (1 - m + m * B) := by field_simp
    rewrite [card87, hN, mass, e _ _ B0]
    have : (0 : ℝ) ≤ r := le_trans (by positivity) r0
    nlinarith
  refine le_trans (pr_mono fun G h => ?_) (below (A := Hash ml87) E (s := 0.1) (t := 1.001 * r) (by norm_num) (by norm_num) mean
    (by linarith [show (10 : ℝ) ^ 6 ≤ 2 ^ 254 by norm_num]))
  have up := (h c₀).2
  have e : (ballFmt ml87 (withStream ml87 X G) b c₀ pk).chal = fun y => (rowChal st87 b (G y)).getD c₀ :=
    funext (chalOf_row st87 X G b c₀)
  rw [e] at up
  have up' : pr (fun y => E (G y)) ≤ 1.001 / ballSize 60 := up
  rw [pr_rows E G, card87, div_le_div_iff₀ (by positivity) B0, hN] at up'
  exact le_of_mul_le_mul_right (by linarith) B0

/-- **Control.** At ML-DSA-87 and 256 bytes, the format `stockFin`, which counts a failure as a challenge, is balanced on at
most a share $2^{-1999}$ of the tables. Some hash values run out, and they are too few to be the share of a challenge. -/
theorem stock_unbalanced (X : Xof) (b : Bound) (hb : b.ball = 256) (pk : Bytes) :
    pr (fun G : Hash ml87 → Fin 256 → Fin 256 =>
      (stockFin ml87 (withStream ml87 X G) b pk).Balanced (0.999 / ballSize 60) (1.001 / ballSize 60)) ≤ 1 / 2 ^ 1999 := by
  have h8 : 8 ≤ b.ball := by omega
  have lo := miss_ge h8 hb.le (by omega) low_256
  have hi := miss_of_rate st87 h8 hb.le (Count.rare.2.1 b.ball hb.ge).2.2
  have B2 := ball60_le
  have B0 : (0 : ℝ) < ballSize 60 := lt_of_lt_of_le (by positivity) ball60_ge
  let E (o : Fin 256 → Fin 256) : Prop := ballOf ml87 b o = none
  have mass : pr E = miss ml87 b 256 := pr_none b 256
  have few := below (A := Hash ml87) E (s := 0.5) (μ := 2 ^ 180) (t := 0) (by norm_num) (by norm_num)
    (by rw [card87, mass]; linarith) (by norm_num)
  have many := above (A := Hash ml87) E (s := 1) (μ := 2 ^ 181) (t := 2 ^ 253) (by norm_num) (by norm_num)
    (by rw [card87, mass]; linarith) (by norm_num)
  refine le_trans (pr_mono fun G h => ?_) ((pr_or_le _ _).trans ((add_le_add few many).trans (by norm_num)))
  by_cases z : ∃ y, E (G y)
  · obtain ⟨y, hy⟩ := z
    right
    have low : 0.999 / (ballSize 60 : ℝ) ≤ pr fun y' => E (G y') := (h ⟨_, y, rfl⟩).1.trans (pr_mono fun y' h' =>
      (sib_withStream X G b y').symm.trans ((congrArg Subtype.val h').trans ((sib_withStream X G b y).trans hy)))
    rw [pr_rows E G, card87, div_le_div_iff₀ B0 (by positivity)] at low
    have h0 : (0 : ℝ) ≤ hits E G := Nat.cast_nonneg _
    have := mul_le_mul_of_nonneg_left B2 h0
    linarith
  · left
    rw [hits_eq]
    exact (Finset.sum_eq_zero fun y _ => ind_neg fun hy => z ⟨y, hy⟩).le

end LowerBounds.Rounds.Sets.Witness
