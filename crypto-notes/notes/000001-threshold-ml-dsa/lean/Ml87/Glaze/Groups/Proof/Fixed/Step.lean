import Ml87.Glaze.Centred.Game.Proof.Fixed.Join
import Ml87.Glaze.Centred.Game.Proof.Fixed.RegularRare
import Ml87.Glaze.Centred.Game.Proof.Fixed.Score
import Ml87.Glaze.Centred.Game.Proof.Fixed.NormalCells
import Ml87.Glaze.Groups.Proof.Fixed.Exact
import Ml87.Glaze.Groups.Proof.Fixed.Lines
-- A copy of `Ml87.Glaze.Joined.Proof.Fixed.Step` for keys on small groups.
/-! # Nonce and widened score at one latent -/
noncomputable section
namespace Glaze.Game.Joined.Fix
open Common hiding Vec
open MeasureTheory Classical Glaze.Proof JointTest JointTest.Proof Real Finset Matrix
open Fixed (exists_frame proxy_gaussVec sum_sq_add_le)
open scoped ENNReal RealInnerProductSpace
variable {L : Line} {R : Rotation} {A : Mat} {x : Pair} {κ : Fin 128 → ℤ}

theorem devs_ge (h : L ∈ lines) (i : Fin (15 * 256)) : 1000 ≤ L.devs i := ((dev_mem (x := 0) (κ := 0) h).choose_spec.2 _).2.2.1
theorem lift_le (row : L ∈ lines) (pass : L.Passes x κ) (v) : ∑ i, (((L.checked x κ).party 0).lift *ᵥ v) i ^ 2 ≤ 44500 ^ 2 * ∑ t, v t ^ 2 := by
  have range := Rip.inRange (x := x) (κ := κ) row
  obtain ⟨V, -, hV⟩ := dev_mem (x := x) (κ := κ) row
  set K := L.checked x κ
  have a := weighted_le range pass.2 ((times K.kappa)⁻¹ *ᵥ v)
  rw [mulVec_mulVec, mulVec_mulVec, mul_nonsing_inv _ (isUnit_kappa pass.2), one_mulVec] at a
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (a.trans (mul_le_of_le_one_left (sum_nonneg fun _ _ => sq_nonneg _)
    (sub_le_self _ range.2.1))) (sq_nonneg _))
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  have p := range.1 i.divNat
  rw [← mul_div_assoc, le_div_iff₀ (pow_pos p 2), mul_comm]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ p.le (hV _).2.2.2 2) (sq_nonneg _)
theorem shapes (row : L ∈ lines) (pass : L.Passes x κ) {M} (even : Smoothing.Even (1 / 2 ^ 110) (√32 * 941) 941 A) (fills : L.Fills x κ M) :
    Shapes (images A) ((L.checked x κ).party 0) L.devs M ∧ (noise ((L.checked x κ).party 0)).PosDef := by
  obtain ⟨c, fit⟩ := Prem.exists_fit
  have h := (Rip.signer row (by rwa [inv_pow, ← one_div]) pass fit).honest
  rw [inv_pow, ← one_div] at h
  exact ⟨⟨le_rfl, devs_ge row, rfl, fills.1, fills.2, h.2.2, Pingo.Scores.Fixed.share_ge A⟩, h.2.1⟩
open Common.Subgaussian in
theorem regularRare (row : L ∈ lines) (x) : (gaussVec L.devs).toOuterMeasure {n | ¬ L.Regular x n} ≤ 2⁻¹ ^ 230 := by
  have pos (i) : 0 < L.devs i := lt_of_lt_of_le (by norm_num) (devs_ge row i)
  obtain ⟨r, hr, e, he, frame⟩ := exists_frame (diagonal (fun i => (L.devs i)⁻¹) * (L.toRow.checked x 0).matrix)
  let f (n : Nonce) : ℝ := ∑ k, (∑ i, e k i * (n i / L.devs i)) ^ 2
  have q := (proxy_gaussVec pos).quad (e := e) (fun k l => by convert he k l) (μ := fun _ => 3 / 4) (fun _ => by norm_num) fun _ => by norm_num
  have h2 : (√(1 - 1 * (3 / 4)) : ℝ)⁻¹ = 2 := by rw [show (1 - 1 * (3 / 4) : ℝ) = 2⁻¹ ^ 2 by norm_num, sqrt_sq (by norm_num), inv_inv]
  have hf (n) : ∑ k, 3 / 4 * (∑ i, e k i * (n i / L.devs i)) ^ 2 / 2 = 3 / 8 * f n := by
    rw [mul_sum]; exact sum_congr rfl fun k _ => by ring
  simp only [h2, hf, prod_const, card_univ, Fintype.card_fin] at q
  rw [← mean_ind]
  refine le_trans (mean_mono _ fun n _ => ?_) ((markov _ f (t := 3 / 8) (by norm_num) (30 ^ 2)).trans ((mul_le_mul_right q _).trans ?_))
  · split_ifs with h
    · refine (if_neg (not_not.2 fun v => ?_)).le
      have a := (frame v fun i => n i / L.devs i).trans (mul_le_mul_of_nonneg_right h (sum_nonneg fun _ _ => sq_nonneg _))
      simp only [← mulVec_mulVec, mulVec_diagonal] at a
      exact le_of_eq_of_le (congrArg (· ^ 2) (sum_congr rfl fun i _ => by ring)) (a.trans_eq (congrArg _ (sum_congr rfl fun i _ => by ring)))
    · exact ind_le_one _
  · rw [← ENNReal.ofReal_mul (exp_pos _).le, show (2⁻¹ : ℝ≥0∞) = .ofReal 2⁻¹ by simp, ← ENNReal.ofReal_pow (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    have a : exp (-(3 / 8 * 30 ^ 2)) ≤ 2⁻¹ ^ 486 := by
      rw [← exp_log (show (0 : ℝ) < 2⁻¹ by norm_num), ← exp_nat_mul, log_inv]
      exact exp_le_exp.2 (by push_cast; linarith [log_two_lt_d9])
    refine (mul_le_mul a (pow_le_pow_right₀ one_le_two hr) (by positivity) (by positivity)).trans_eq ?_
    rw [show 486 = 230 + 256 from rfl, pow_add, mul_assoc, ← mul_pow, inv_mul_cancel₀ two_ne_zero, one_pow, mul_one]

/-- Nonce and score of the programs at the latent `g`, with `n₀` from `base`. -/
def programAt (P : RowRoutine L.toRow R) (A : Mat) (x : Pair) (κ : Fin 128 → ℤ) (base : PMF Nonce) (c : Pair → Option Chal) (g : P.Latent) :
    PMF (Pair × ℤ) := do
  let y := parts (← programNonce (images A) base (P.centre x κ g) (P.keep x κ g))
  pure (y, ← (c y).elim (pure 0) ((signing P).scored x κ g))

/-- The price of nonce and score, where the latent moves by `μ`. -/
def cost (e μ : ℝ) : ℝ := (2 ^ (-81.05 : ℝ) + 2⁻¹ ^ 200 + 64 * (e + 53666 * μ) ^ 2 + 2⁻¹ ^ 92) / (1 - 2⁻¹ ^ 8) +
  (1.01 * 2 ^ 42 * (2⁻¹ ^ 65 + 0.18 * μ) ^ 2 + 2 ^ (-88.5 : ℝ))

theorem base_le : (2 : ℝ) ^ (-81.05 : ℝ) + 2⁻¹ ^ 200 ≤ 2⁻¹ ^ 80 := (add_le_add_left (Glaze.Proof.two_rpow_le 81 (by norm_num)) _).trans (by norm_num)
theorem widened_move (h : L ∈ lines) (pass : L.Passes x κ) {c} (fit : Fit c) {g g' : Vec 257} (n : ‖g‖ ≤ 24) (n' : ‖g'‖ ≤ 24) :
    |L.widened x κ c g - L.widened x κ c g'| ≤ 0.18 * ‖g - g'‖ := by
  obtain ⟨s1, s2⟩ := root_mem h
  have ok := (keyCheck' _ _ _ _ _ _ (Rip.inRange h) pass.2 (fit_admissible fit)).1
  have len : (Rip.partyAt L x κ c).len = L.B / √(1 + L.t) := rfl
  have B := (Rip.lineFacts h).B; have t := (Rip.lineFacts h).t
  have k : √(1 + L.t) * ‖(Rip.partyAt L x κ c).key‖ ≤ 0.15 := ((le_div_iff₀' (by linarith)).1
    (abs_le_of_sq_le_sq' ((Party.norm_key_sq _ ok).trans_le le_rfl) (div_nonneg (by linarith) (by linarith) : 0 ≤ L.B / √(1 + L.t))).2).trans B.2
  have a : |⟪(Rip.partyAt L x κ c).key, √(1 + L.t) • (g - g')⟫| ≤ 0.15 * ‖g - g'‖ := (abs_real_inner_le_norm ..).trans (by
    rw [norm_smul, Real.norm_of_nonneg (by linarith), ← mul_assoc, mul_comm ‖_‖]; exact mul_le_mul_of_nonneg_right k (norm_nonneg _))
  have b : |L.t * (‖g‖ ^ 2 - ‖g'‖ ^ 2) / 2| ≤ 0.03 * ‖g - g'‖ := by
    have d := abs_norm_sub_norm_le g g'
    rw [sq_sub_sq, abs_div, abs_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ L.t), abs_of_nonneg (by positivity : 0 ≤ ‖g‖ + ‖g'‖), abs_two]
    have := mul_le_mul t.2 (mul_le_mul (add_le_add n n') d (abs_nonneg _) (by norm_num)) (by positivity) (by norm_num)
    linarith [norm_nonneg (g - g')]
  rw [smul_sub, inner_sub_right] at a
  simp only [Line.widened, Party.padded]
  rw [abs_le] at a b ⊢
  constructor <;> linarith [a.1, a.2, b.1, b.2]

theorem renyi_programAt (h : L ∈ lines) (pass : L.Passes x κ) {P : RowRoutine L.toRow R} {M} (sh : Shapes (images A) ((L.checked x κ).party 0) L.devs M)
    (lift : ∀ v, ∑ i, (((L.checked x κ).party 0).lift *ᵥ v) i ^ 2 ≤ 44500 ^ 2 * ∑ t, v t ^ 2) {base : PMF Nonce}
    (hb : renyi 16384 base (gaussVec L.devs) ≤ .ofReal (exp (16383 * (2 ^ (-81.05 : ℝ) + 2⁻¹ ^ 200))))
    {g : P.Latent} {g' g₀ : Vec 257} {e μ : ℝ} (e0 : 0 ≤ e) (e1 : e ≤ 2⁻¹ ^ 42) (μ1 : μ ≤ 1.001 * 2⁻¹ ^ 57) (move : ‖g' - g₀‖ ≤ μ) (n' : ‖g'‖ ≤ 24) (n₀ : ‖g₀‖ ≤ 24)
    (centre : ∀ n ∈ base.support, (∀ i, JointTest.Keeps (P.centre x κ g n i) (P.keep x κ g n i)) ∧ ∑ i, (P.centre x κ g n i -
      (((L.checked x κ).party 0).lift *ᵥ (Party.head (m := 256) (√(1 + L.t) • g')).ofLp + M *ᵥ fun j => (n j : ℝ)) i) ^ 2 ≤ e ^ 2)
    (score : ∀ c, Fit c → |P.score κ g c - L.widened x κ c g'| ≤ 2⁻¹ ^ 65 ∧ ∀ v : Word 192, v.Kept → ∃ z',
      |z' - normalAt v| ≤ 2⁻¹ ^ 78 ∧ |P.units κ g c v - (P.score κ g c + 2⁻¹ ^ 14 * z' - 2⁻¹ ^ 29) / unit| ≤ 2⁻¹ ^ 56)
    {c : Pair → Option Chal} (fit : ∀ y, ∀ c' ∈ c y, Fit c') :
    renyi 16384 (programAt P A x κ base c g) (exactAt L A x κ c g₀) ≤ .ofReal (exp (16383 * cost e μ)) := by
  have a1 : (1 : ℝ) < 16384 := by norm_num
  obtain ⟨s1, s2⟩ := root_mem h
  have μ0 := (norm_nonneg _).trans move
  have head : ∑ t, (Party.head (m := 256) (√(1 + L.t) • g' - √(1 + L.t) • g₀)).ofLp t ^ 2 ≤ (1.001 * μ) ^ 2 := by
    refine le_trans ?_ (pow_le_pow_left₀ (norm_nonneg (√(1 + L.t) • g' - √(1 + L.t) • g₀)) (by
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg (by linarith)]; exact mul_le_mul s2 move (norm_nonneg _) (by norm_num)) 2)
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc (n := 256)]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have hN := noncePrice _ _ _ (images A) _ _ M (√(1 + L.t) • g₀) _ (e + 53666 * μ) base (P.centre x κ g) (P.keep x κ g) sh (by positivity) base_le
    ((pow_le_pow_left₀ (by positivity) (add_le_add e1 (mul_le_mul_of_nonneg_left μ1 (by norm_num))) 2).trans (by norm_num)) hb
    fun n hn => ⟨(centre n hn).1, le_trans (le_of_eq (sum_congr rfl fun i _ => ?_)) (sum_sq_add_le e0 (by positivity) (centre n hn).2
      ((lift _).trans ((mul_le_mul_of_nonneg_left head (by positivity)).trans (by nlinarith [sq_nonneg μ]))))⟩
  swap
  · rw [show (Party.head (m := 256) (√(1 + L.t) • g' - √(1 + L.t) • g₀)).ofLp = (Party.head (m := 256) (√(1 + L.t) • g')).ofLp - (Party.head (m := 256) (√(1 + L.t) • g₀)).ofLp from rfl,
      Matrix.mulVec_sub]
    simp only [Pi.add_apply, Pi.sub_apply]; ring
  rw [cost, mul_add, exp_add, ENNReal.ofReal_mul (exp_pos _).le]
  refine (renyi_bind_le_mul a1 _ _ fun y _ => (renyi_bind_left a1 _ _ _).trans ?_).trans (mul_le_mul_left hN _)
  cases e : c (parts y) with
  | none => exact (renyi_self a1 _).trans_le (ENNReal.one_le_ofReal.2 (one_le_exp (by positivity)))
  | some c' =>
    obtain ⟨t1, t2⟩ := score c' (fit _ _ e)
    exact Fixed.scorePart_of Fixed.normalCells _ _ _ _ ((abs_sub_le _ _ _).trans (add_le_add t1 ((widened_move h pass (fit _ _ e) n' n₀).trans (mul_le_mul_of_nonneg_left move (by norm_num)))))
      ((add_le_add_right (mul_le_mul_of_nonneg_left μ1 (by norm_num)) _).trans (by norm_num)) t2

end Glaze.Game.Joined.Fix
