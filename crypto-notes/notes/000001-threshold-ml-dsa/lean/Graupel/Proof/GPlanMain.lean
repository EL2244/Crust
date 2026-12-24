import Common.Tools.GaussTheta
import Graupel.Proof.GMixAll
import Graupel.Proof.GPlanReal
import Graupel.Proof.GRunAll
import Graupel.Proof.GateMain
import Graupel.Proof.StockKey
open Common Graupel.Rejection
noncomputable section
namespace Graupel.Proof.Plan
open Classical Finset Graupel.Proof.Games Mldsa.LawG Mldsa.LawG.Lb Mldsa.LawG.VG
open Graupel.Proof.Sign
open Graupel.Rejection.Abstract (rho)
open Graupel.Proof.Gate (s0 sig eps)
set_option synthInstance.maxSize 2048
set_option maxRecDepth 100000

theorem paired_zero (a b : ℤ) (x : Pair) : correlation a b x 0 = 0 := funext fun k => by simp [correlation, polyMul, polyConj, part]
theorem zero_passes : KeyTest 0 ∧ Stock.key 0 ≠ 0 := ⟨by simp [KeyTest, paired_zero, sideSum], Sign.zero_mem⟩
theorem given_meets {α : Type} {p : PMF α} {T : α → Prop} (h : ∃ x, T x ∧ p x ≠ 0) {x} (hx : x ∈ (given p T).support) : T x := by
  rw [given, dif_pos (show ∃ x ∈ {x | T x}, x ∈ p.support from h)] at hx
  exact ((PMF.mem_support_filter_iff _).1 hx).1
theorem each_meets {α : Type} {n : ℕ} {p : Fin n → PMF α} {v} (h : v ∈ (each n p).support) (i) : v i ∈ (p i).support := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    obtain ⟨a, ha, h⟩ := (PMF.mem_support_bind_iff ..).1 h
    obtain ⟨w, hw, h⟩ := (PMF.mem_support_bind_iff ..).1 h
    cases (PMF.mem_support_pure_iff ..).1 h
    exact i.cases ha fun j => ih hw j
theorem cut_meets {a : ℝ} {z : ℤ} (h : z ∈ (noisyRound a).support) : |z - a| ≤ 27 := by
  refine given_meets (T := fun z : ℤ => |z - a| ≤ 27)
    ⟨round a, (abs_sub_comm _ _).trans_le ((abs_sub_round a).trans (by norm_num)), ?_⟩ h
  have := Gauss.theta_pos two_pos a
  rw [Gauss.gauss_apply two_ne_zero, ne_eq, ENNReal.ofReal_eq_zero, not_le, Gauss.rho]; positivity

theorem noise_le {d w : ℝ} (hd : 0 ≤ d) (hw : 0 ≤ w) (h : d ^ 2 * (12531020 / 769 * 20480) ≤ w ^ 2) :
    0 ≤ d / grain ∧ d / grain * √(1 - rho ^ 2) ≤ w / √120 := by
  have g := grain_pos
  refine ⟨by positivity, (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 ?_⟩
  rw [mul_pow, div_pow, div_pow, grain_sq, rho_sq, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
  linarith

theorem unif_fst {X Y : Type} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y] : (unif (X × Y)).map Prod.fst = unif X := by
  ext x
  simp only [PMF.map_apply, PMF.uniformOfFintype_apply, tsum_fintype, Fintype.sum_prod_type, Fintype.card_prod]
  rw [sum_eq_single x (fun y _ h => by simp [h.symm]) (by simp)]
  simp only [if_true, sum_const, card_univ, nsmul_eq_mul, Nat.cast_mul]
  rw [ENNReal.mul_inv (.inl (by simp)) (.inl (by simp)), mul_left_comm, ENNReal.mul_inv_cancel (by simp) (by simp), mul_one]
theorem blocks (E : Engine) {K : ℕ} (Z : Band K) (dS) : (engine Z dS E).dist = (unif Seeds).map fun ω => blockOf ω.1 := by
  have : (unif Seeds).map Prod.fst = unif Residues := unif_fst
  show (unif Residues).map blockOf = _
  rw [← this, PMF.map_comp]; rfl

theorem concluded {K : ℕ} {Z : Band K} {dS c} (cert : Cert Z dS c) {s} (hs : s ∈ testedKey.support) {γ}
    (hγ : γ ∈ (roundedGamma (gammaCentre s)).support) : Inter.Ok (acts Z dS s γ) ∧ (∀ k a l, (acts Z dS s γ).g k a l ≤ 5675 / 10000) ∧
      Concl real rho (acts Z dS s γ) 450 s0 sig eps := by
  have src := source_holds
  obtain ⟨⟨b, top, zt, -, -, -, G⟩, M⟩ := Gate.model Co (Fin 7) Good tries mixer signLaw noiseChance K Z dS (use Z dS s γ) tiltFit c
    card_co (by simp) src.1 near cert.1.scale
    (facts cert src.2.1.1 (given_meets ⟨0, zero_passes⟩ hs) fun i => cut_meets (each_meets hγ i))
  exact ⟨⟨G.g_pos, fun k a l => (G.g_le k a l).trans_lt (by norm_num), G.P0_pos, G.P0_sum, fun _ _ _ _ => hit_nonneg ..,
    fun _ _ _ _ => hit_nonneg .., acts_total Z dS s γ⟩, G.g_le,
    M _ _ real (splits src.2.1) _ (averaged Z dS s γ src.2.1) (acts_total Z dS s γ)⟩

theorem bridge : Bridge := fun C E K Z dS c hC cert s hs γ hγ B => by
  have src := source_holds
  obtain ⟨ok, -, G⟩ := concluded cert hs hγ
  have run := Run.runBound C (engine Z dS E) Co State Seeds Good tries real rho (acts Z dS s γ) _ slot scales _ state _ _ 450
    s0 sig eps src.2.1.1 (fun _ _ => mem_image_of_mem _ (mem_univ _))
    (noise_le (by norm_num [step_eq]) (by norm_num) (by norm_num [step_eq]))
    (noise_le (by norm_num [step_eq]) (by norm_num) (by norm_num [step_eq])) (blocks E Z dS) src.2.2.1 ok
    (reads_real Z dS s γ src E) (reads_mock Z dS s γ src E ok) (by norm_num) (by norm_num [s0]) (by norm_num [sig])
    (by norm_num [eps]) G B
  obtain ⟨n1, n2⟩ := Gate.numbers C.blocks C.tries hC
  rw [show (((450 : ℕ) : ℝ) - 1) / (450 : ℕ) = 1 - 1 / 450 by norm_num, Nat.cast_ofNat] at run
  exact run.trans (add_le_add (mul_le_mul_of_nonneg_right n1 (Real.rpow_nonneg ENNReal.toReal_nonneg _)) n2)

theorem atPrinted : Printed := fun C E K Z dS c hC cert grid gamma one =>
  ⟨by simp only [printed]; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> positivity, grid, fun s hs γ hγ B =>
    (bridge C E K Z dS c hC cert s hs γ hγ B).trans (add_le_add (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)) (Real.rpow_nonneg ENNReal.toReal_nonneg _))
      (Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num))), gamma, one⟩
end Graupel.Proof.Plan
