import MoulinHelped.Live.Proof.Link.Top
import MoulinHelped.Live.Proof.Signs
import MoulinHelped.Live.Proof.Starts
import MoulinHelped.Live.Rest
/-! # The honest network signs, in plain numbers

The network is the coordinator with corrupt parties that follow key generation and are left out of the batches. Each
batch runs one session on the message. The bound holds in the protocol's game. -/
open MoulinMajority MoulinMajority.Live
noncomputable section
namespace MoulinHelped.Live
open Classical Finset Shared.Games Moulin.Proof Common
open scoped ENNReal

/-- **The network signs.** If the hints fit, the network runs n batches to the end and gives no valid signature with
chance at most about (0.622 + δ)^n, plus ε for each key generation that it may run. M bounds the moves of the network. -/
def NetworkSigns : Prop := ∀ (G : Setup) (D : Driver G) (m : Bytes) (n : ℕ) (δ ε : ℝ), G.Ok → 0 ≤ δ → 0 ≤ ε →
  HintsFit (.ofReal δ) (.ofReal ε) → let M : ℝ := moves G D n
  (game (outLast (Missed (Done D.committee m n)))).chance (network D n) ≤ 2 * checkError G + G.maxKeys / 2 ^ 146 +
    samplerFactor G * ((0.622 + δ + (M + 1) / 2 ^ 368) ^ n + ((D.runs + n) * G.n : ℕ) / 2 ^ 82 + D.runs * (ε + 1 / 2 ^ 198 + M / 2 ^ 241))

theorem stale_le (M : ℕ) : oldPoints (1059 * M + 3) ≤ .ofReal ((M + 1) / 2 ^ 368) := by
  have d : Chain.dithered ≤ 2 := by
    have one : 1 ≤ Chain.dithered := by
      unfold Chain.dithered
      have (x : ℝ) : 1 ≤ 1 + (2 : ℝ) ^ x := le_add_of_nonneg_right (by positivity)
      exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (this _)) (one_le_pow₀ (this _))))
        (le_add_of_nonneg_right (by positivity))
    exact ((le_self_pow₀ one (n := 4 * 1) (by decide)).trans (Chain.dithered_le (k := 1) (by norm_num))).trans (by norm_num)
  have c : Chain.eCell ≤ 1 / 2 ^ 400 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have c0 : 0 ≤ Chain.eCell := by unfold Chain.eCell; positivity
  have e : (16 * ((1059 * M + 3 : ℕ) : ℝ≥0∞) + 256) / 2 ^ 384 = .ofReal ((16 * (1059 * M + 3 : ℕ) + 256) / 2 ^ 384) := by
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_natCast, ENNReal.ofReal_pow (by positivity)]
    simp
  rw [oldPoints, e, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine le_trans (add_le_add (mul_le_mul_left (ENNReal.ofReal_le_ofReal d) _) le_rfl) ?_
  rw [← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_add (mul_nonneg zero_le_two (mul_nonneg (Nat.cast_nonneg _) c0))
    (div_nonneg (add_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (by norm_num)) (pow_nonneg zero_le_two _))]
  refine ENNReal.ofReal_le_ofReal (le_trans (add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left c (Nat.cast_nonneg _)) zero_le_two) le_rfl) ?_)
  have : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  rw [show (2 : ℝ) ^ 400 = 2 ^ 368 * 2 ^ 32 by rw [← pow_add], show (2 : ℝ) ^ 384 = 2 ^ 368 * 2 ^ 16 by rw [← pow_add]]
  have p : (0 : ℝ) < 2 ^ 368 := by positivity
  generalize (2 : ℝ) ^ 368 = K at p
  push_cast
  rw [le_div_iff₀ p]
  field_simp
  nlinarith
/-- The bound in plain numbers, for each event E that links to n' committed batches and each bound ρ on the failure of an attempt. -/
theorem network_signs_of (rest : RestTailTask) {G : Setup} (D : Driver G) (m : Bytes) (n n' : ℕ) {ρ ε : ℝ} {E : Output G → Prop} (hG : G.Ok) (hρ : 0 < ρ)
    (hε : 0 ≤ ε) (fit : FailsFit (.ofReal ρ) (.ofReal ε)) (link : Link (network D n) E m n') : let M : ℝ := moves G D n
    (game (outLast (Missed E))).chance (network D n) ≤ 2 * checkError G + G.maxKeys / 2 ^ 146 +
      samplerFactor G * ((ρ + (M + 1) / 2 ^ 368) ^ n' + ((D.runs + n) * G.n : ℕ) / 2 ^ 82 + D.runs * (ε + 1 / 2 ^ 198 + M / 2 ^ 241)) := by
  intro M
  set r := (D.runs + n) * G.n
  have h := signs G (network D n) E m n' (moves G D n) _ _ _ _ (.ofReal (1 / 2 ^ 88)) hG (ENNReal.ofReal_pos.2 hρ).ne' fit
    (fun t ht => rest G t hG ht.1 _ (card_others hG ht).le) link (few_moves D n) (network_starts D n) (network_opens D n)
  have f0 : 0 ≤ checkError G := by unfold checkError; positivity
  have r0 : 0 ≤ samplerFactor G := (Real.exp_pos _).le
  have M0 : 0 ≤ M := Nat.cast_nonneg _
  have hM : (moves G D n : ℝ) = M := rfl
  clear_value M
  have hu : 0 ≤ 2 * checkError G + G.maxKeys / 2 ^ 146 := by positivity
  have hy : 0 ≤ (r : ℝ) / 2 ^ 82 := div_nonneg (Nat.cast_nonneg _) (pow_nonneg zero_le_two _)
  have hz : 0 ≤ D.runs * (ε + 1 / 2 ^ 198 + M / 2 ^ 241) := by positivity
  have b : (r : ℝ≥0∞) * (64 * .ofReal (1 / 2 ^ 88)) ≤ .ofReal (r / 2 ^ 82) := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_ofNat 64, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))
  have c : (D.runs : ℝ≥0∞) * (.ofReal Chain.eMatrix + .ofReal ε + (1024 * moves G D n : ℕ) * .ofReal (1 / 2 ^ 251)) ≤
      .ofReal (D.runs * (ε + 1 / 2 ^ 198 + M / 2 ^ 241)) := by
    have mat : Chain.eMatrix ≤ 1 / 2 ^ 198 := by
      have : (1 : ℝ) / 2 ^ 4400 ≤ 1 / 2 ^ 199 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
      refine (add_le_add le_rfl this).trans (le_of_eq ?_)
      norm_num
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add hε (by positivity), add_comm (ENNReal.ofReal ε), ← ENNReal.ofReal_natCast (1024 * _), ← ENNReal.ofReal_mul (by positivity)]
    gcongr
    push_cast
    exact le_of_eq (by rw [hM]; ring)
  have hx : 0 ≤ (ρ + (M + 1) / 2 ^ 368) ^ n' := pow_nonneg (add_nonneg hρ.le (div_nonneg (by linarith) (pow_nonneg zero_le_two _))) _
  have all := add_nonneg hu (mul_nonneg r0 (add_nonneg (add_nonneg hx hy) hz))
  rw [← ENNReal.ofReal_le_ofReal_iff all]
  refine h.trans ?_
  have a : (.ofReal ρ + oldPoints (1059 * moves G D n + 3) : ℝ≥0∞) ^ n' ≤ .ofReal ((ρ + (M + 1) / 2 ^ 368) ^ n') := by
    have w : 0 ≤ (M + 1) / 2 ^ 368 := div_nonneg (by linarith) (pow_nonneg zero_le_two _)
    rw [ENNReal.ofReal_pow (add_nonneg hρ.le w), ENNReal.ofReal_add hρ.le w]
    gcongr
    exact hM ▸ stale_le _
  rw [ENNReal.ofReal_add hu (mul_nonneg r0 (add_nonneg (add_nonneg hx hy) hz)), ENNReal.ofReal_mul r0, ENNReal.ofReal_add (add_nonneg hx hy) hz,
    ENNReal.ofReal_add hx hy]
  gcongr
theorem fails_of_hints (one : OneAttempt) {δ ε : ℝ} (hδ : 0 ≤ δ) (fit : HintsFit (.ofReal δ) (.ofReal ε)) : FailsFit (.ofReal (0.622 + δ)) (.ofReal ε) := by
  refine le_trans (mean_mono _ fun A _ => mean_mono _ fun k _ => ind_mono fun ⟨p, n⟩ => ⟨p, fun h => n fun G π rho i ok range pass => ?_⟩) fit
  rw [ENNReal.ofReal_add (by norm_num) hδ]
  exact (one G π rho A k i ok range pass).trans (add_le_add le_rfl (h G π rho i ok))
/-- The claim, from the chance of one attempt and the tail of the dithers that are not drawn afresh. -/
theorem network_signs (one : OneAttempt) (rest : RestTailTask) : NetworkSigns := fun G D m n δ ε hG hδ hε fit =>
  network_signs_of rest D m n n hG (by linarith) hε (fails_of_hints one hδ fit) (linked G D m n hG)
end MoulinHelped.Live
