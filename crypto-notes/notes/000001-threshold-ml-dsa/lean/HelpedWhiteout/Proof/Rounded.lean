import HelpedWhiteout.Proof.All
import HelpedWhiteout.Proof.RoundedBridge
import HelpedWhiteout.Proof.RoundedRow
/-! # The bound on rung 3 -/
noncomputable section
namespace HelpedWhiteout.Rounded
open Common Common.Hop
set_option exponentiation.threshold 600

theorem lattice_ge {G : Setting} {w n : ℕ} {eS η a1 a2} (h : Meets G eS η a1 a2) (B : Sessions.Caller G w)
    (s : Sends Sessions.Call.isAsk B n) : Nonces.chance G.row G.π1 G.π2 (Sessions.player Sessions.won B) ≤ lattice η a1 a2 n B := by
  refine (hidden _ _ _ _ _ _ _ h.2.1 h.2.2 _ n (Sessions.Plan.asks G w n B s _ _)).1.trans ?_
  have := Sessions.Plan.ends G w B
  unfold lattice nonceTerms toKey Flurry.rounding
  gcongr
theorem unforgeable : Unforgeable := by
  intro G eS η a1 a2 fit w q qS 𝒜 s c n Q
  have l := lattice_ge fit _ (Plan.passing G w qS 𝒜 s).2.1
  refine (core G eS fit.1 w qS 𝒜 _ s ((meets _ _ _ _ _).1 𝒜 q c) _ l).trans ?_
  rw [add_assoc]
  exact add_le_add le_rfl (counted_le G fit.1.bits.2.2 (le_trans ENNReal.toReal_nonneg l) w q qS)
theorem lattice_le {n : ℕ} (h : (n : ℝ) ≤ 2 ^ 64) {x y : ℝ} (x0 : 0 ≤ x) (y0 : 0 ≤ y) :
    nonceTerms (1 / 2 ^ 220) n x y ≤ 1 / 2 ^ 155 + 1.00001 * (x + y) := by
  have r1 : Flurry.rounding n ≤ 1.000001 := Rows.exp_small (by positivity) (by rw [div_le_iff₀ (by positivity)]; linarith)
  have r0 : 1 ≤ Flurry.rounding n := Real.one_le_exp (by positivity)
  have e1 : Real.exp (n / 2 ^ 97) ≤ 1.000001 := Rows.exp_small (by positivity) (by rw [div_le_iff₀ (by positivity)]; linarith)
  unfold nonceTerms
  generalize Flurry.rounding n = r at *
  have b : r * (x + r * y) ≤ 1.000001 * (1.000001 * (x + y)) :=
    calc _ ≤ r * (1.000001 * (x + y)) := mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
      _ ≤ _ := by gcongr
  have c : (n : ℝ) * (1 / 2 ^ 220) ≤ 1 / 2 ^ 156 := by linarith
  refine ((mul_le_mul_of_nonneg_left (add_le_add c b) (Real.exp_pos _).le).trans
    (mul_le_mul_of_nonneg_right e1 (by positivity))).trans ?_
  linarith
theorem figures : Figures := by
  intro N T f m most C pick h1 h2 h3 h4 h5 G w q qS 𝒜 s c hQ hn
  refine (unforgeable G _ _ _ _ (rowFits.1 N T f m most C pick h1 h2 h3 h4 h5) w q qS 𝒜 s c).trans ?_
  have S64 : (qS : ℝ) ≤ 2 ^ 64 := by
    have : qS ≤ 2 ^ 64 := le_trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)) hn
    exact_mod_cast this
  have N7 : (G.N : ℝ) ≤ 128 := by exact_mod_cast h3
  have Q128 : (hashes G q qS w : ℝ) ≤ 2 ^ 128 := by exact_mod_cast hQ
  have n64 : (requests G qS : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hn
  have x0 : 0 ≤ mlweR 8.48 1.299 (toKey 8.48 1.299 (front 𝒜)) := abs_nonneg _
  have y0 : 0 ≤ World.rom.stmsis65 (Sessions.toSis (front 𝒜)) := ENNReal.toReal_nonneg
  have l := lattice_le n64 x0 y0
  have p := Rows.samplers n64
  have L0 := add_nonneg x0 y0
  unfold lattice
  generalize mlweR 8.48 1.299 (toKey 8.48 1.299 (front 𝒜)) + World.rom.stmsis65 (Sessions.toSis (front 𝒜)) = L at *
  have Q0 : (0 : ℝ) ≤ hashes G q qS w := by positivity
  generalize (hashes G q qS w : ℝ) = Q at *
  have a1 : (G.N : ℝ) * qS ≤ 128 * 2 ^ 64 := by gcongr
  have a2 : Q ^ 2 ≤ (2 ^ 128) ^ 2 := by gcongr
  have a3 : Q * requests G qS ≤ 2 ^ 128 * 2 ^ 64 := by gcongr
  have a4 : Q * requests G qS / 2 ^ 486 ≤ 1 / 2 ^ 294 := by linarith
  have inner := (mul_le_mul_of_nonneg_left (add_le_add (add_le_add_right a4 (1 / 2 ^ 500)) l) (by positivity)).trans
    (mul_le_mul_of_nonneg_right p (by positivity))
  rw [add_assoc (twinTerm 𝒜), add_assoc (twinTerm 𝒜)]
  refine add_le_add le_rfl ((add_le_add le_rfl inner).trans ?_)
  rw [mul_assoc 2 Q]
  linarith
end HelpedWhiteout.Rounded
