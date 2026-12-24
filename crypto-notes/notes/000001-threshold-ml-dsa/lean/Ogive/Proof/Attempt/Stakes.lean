import Ogive.Proof.Plan.AttemptForms
import AllLive.Proof.Facts.Steer
import Rime.Proof.Figures.Rows
import Common.Tools.Ratio
/-! # Lemma 6: the stakes of three signers -/
noncomputable section
namespace Ogive.Three
open Classical Function Common Real
open Finset hiding image
open scoped ENNReal
open Rime.Constants (Good ec)
open AllLive (Filter)
open Core (Picked pickFrom pickLaw picked_of)
set_option exponentiation.threshold 300
variable {ρ : Row} {κ : Choice} {β : Type}

theorem filter_of_picked {c} (h : Picked ρ .three c) : ∃ o, c = sampleInBall o ∧ Filter (sampleInBall o) :=
  let ⟨_, _, o, j, hj, e⟩ := h; ⟨o j, e, AllLive.Proof.choose_filter (c := fun j => sampleInBall (o j)) hj⟩
theorem mean_ind_le {p : PMF β} {E : β → Prop} {x : ℝ} (h : chance p E ≤ x) : mean p (fun a => ind (E a)) ≤ .ofReal x := by
  rw [← ENNReal.ofReal_toReal (mean_ind_ne_top p E), mean_ind]; exact ENNReal.ofReal_le_ofReal h
theorem mean_ofReal (p : PMF β) {e : β → ℝ} {T : ℝ} (h : ∀ a, 0 ≤ e a ∧ e a ≤ T) :
    mean p (fun a => .ofReal (e a)) = .ofReal (∑' a, (p a).toReal * e a) := by
  have z (a) : 0 ≤ (p a).toReal * e a := mul_nonneg ENNReal.toReal_nonneg (h a).1
  rw [ENNReal.ofReal_tsum_of_nonneg z (.of_nonneg_of_le z (fun a => mul_le_mul_of_nonneg_left (h a).2 ENNReal.toReal_nonneg)
    ((ENNReal.summable_toReal p.tsum_coe_ne_top).mul_right T))]
  exact tsum_congr fun a => by rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (p.apply_ne_top a)]
theorem cutAt_le_one (h : ℕ) (n : ℤ) : cutAt ρ κ h n ≤ 1 := by
  unfold cutAt; split_ifs; exacts [le_rfl, mean_ind_le_one ..]
variable (F : Fit ρ κ)
include F
theorem Fit.outside : mean (ρ.normalCount 3) (fun n => ind ¬ (κ.low ≤ n ∧ n ≤ κ.high)) ≤ .ofReal (2 / 2 ^ 200) := by
  refine (mean_ind_mono _ (E' := fun n => n < κ.low ∨ κ.high < n) fun n _ h => by omega).trans ((mean_ind_or_le ..).trans ?_)
  refine (add_le_add (mean_ind_le F.range.2.2.1) (mean_ind_le F.range.2.2.2)).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
theorem Fit.cut_one (sm : Sums) : mean (ρ.normalCount 2) (cutAt ρ κ 1) ≤ .ofReal (3 / 2 ^ 200) := by
  refine (mean_mono _ (g' := fun a => ind (a < κ.cut) + mean (ρ.normalCount 1) fun b => ind ¬ (κ.low ≤ a + b ∧ a + b ≤ κ.high))
    fun a _ => ?_).trans ?_
  · unfold cutAt; split_ifs with c
    · rw [ind_pos c.2]; exact le_self_add
    · exact le_add_self
  rw [mean_add, ← (sm ρ fun n => ind ¬ (κ.low ≤ n ∧ n ≤ κ.high)).2.2]
  refine (add_le_add (mean_ind_le F.tails.1) F.outside).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
theorem Fit.cut_three : cutAt ρ κ 3 0 ≤ .ofReal (2 / 2 ^ 200) := by
  simpa only [cutAt, zero_add, show ¬ (3 = 1) by norm_num, false_and, if_false] using F.outside
variable (w : Weights)
include w
theorem Fit.excess_nonneg (h : ℕ) (n : ℤ) : 0 ≤ excess ρ κ h n := by
  unfold excess; split_ifs
  · exact le_rfl
  · exact sub_nonneg.2 (one_le_rpow ((w ρ h).2.2 n).2.2.2.1 (by linarith [F.sizes.2.2.2]))
theorem Fit.excess_one (n : ℤ) : excess ρ κ 1 n ≤ 2 ^ 130 := by
  unfold excess; split_ifs with c
  · positivity
  · refine le_trans (sub_le_sub_right (rpow_le_rpow (zero_le_one.trans ((w ρ 1).2.2 n).2.2.2.1) ((w ρ 1).1 ?_) ?_) _) F.weights.1.le
    · exact not_lt.1 fun l => c ⟨rfl, l⟩
    · linarith [F.sizes.2.2.2]
theorem Fit.excess_mean : mean (ρ.normalCount 2) (fun n => .ofReal (excess ρ κ 1 n)) ≤ .ofReal (ρ.omega κ.α κ.cut) := by
  rw [mean_ofReal _ fun n => ⟨F.excess_nonneg w 1 n, F.excess_one w n⟩]
  refine ENNReal.ofReal_le_ofReal (le_max_of_le_left (le_of_eq (tsum_congr fun n => ?_)))
  by_cases c : κ.cut ≤ n <;> simp [excess, c]
omit w in
theorem Fit.excess_three : excess ρ κ 3 0 ≤ ρ.omega κ.α κ.cut := by
  rw [excess, if_neg (by norm_num)]; exact le_max_right _ _
omit F w

theorem stakes_of (fr : Core.Frames) (sh : Shapes) (ce : Cells) (lo : Locals) (st : Streams) (w : Weights) (sm : Sums) : Stakes := by
  intro Γ κ δ F N A g r s k hA ck
  obtain ⟨flat, loc⟩ := lo Γ κ δ F N A r s k hA ck
  have e1 := one_le_ec
  have e2 : ec ≤ 1.01 := Rime.Constants.ec_le
  have k0 : 0 ≤ δ.kit := N.2.1.kit.1
  have α2 := F.sizes.2.2.2
  have Ω1 := F.weights.2.le
  set Ω := Γ.ρ.omega κ.α κ.cut
  have Ω0 : 0 ≤ Ω := le_trans (by positivity) Ω1
  set K := ((1 + δ.kit) * ec ^ 6) ^ κ.α
  have K3 : (ec ^ 3) ^ κ.α ≤ K := rpow_le_rpow (by positivity)
    ((pow_le_pow_right₀ e1 (by norm_num)).trans (le_mul_of_one_le_left (by positivity) (by linarith))) (by linarith)
  have K1 : 1 ≤ K := (one_le_rpow (one_le_pow₀ e1) (by linarith)).trans K3
  let t := Core.vector (M := model Γ) A s r
  let P : PMF (Known Γ) := (model Γ).known
  let π₀ : PMF (Option Pick) := (unif Γ.ρ.Wrap).bind fun W => pickFrom (ρ := Γ.ρ) A g t Γ.D.shift .three (Γ.ρ.opened W)
  have ratio (x off) : RatioLe (.ofReal 1.207) (pickLaw (M := model Γ) A g t k x off) π₀ := by
    have := (ce Γ A k x off).bind_left fun W => pickFrom (ρ := Γ.ρ) A g t Γ.D.shift .three (Γ.ρ.opened W)
    rwa [PMF.monad_map_eq_map, PMF.bind_map] at this
  have picked {p} (h : some p ∈ π₀.support) : Picked Γ.ρ .three p.c :=
    let ⟨_, _, h⟩ := (PMF.mem_support_bind_iff ..).1 h; picked_of h
  let C (x : Known Γ) (c) : ℝ≥0∞ := if Sound A k.1 x then cutAt Γ.ρ κ #(hiddenSet k.1) (knownCount A r k.1 x c) else 0
  let E (x : Known Γ) (c) : ℝ := if Sound A k.1 x then excess Γ.ρ κ #(hiddenSet k.1) (knownCount A r k.1 x c) else 0
  have top : (2 : ℝ) ^ 130 ≤ 2 ^ 200 * Ω := le_trans (by norm_num) (mul_le_mul_of_nonneg_left Ω1 (by positivity))
  have cases : (∀ x c, E x c ≤ 2 ^ 200 * Ω) ∧ ∀ c, Picked Γ.ρ .three c → mean P (C · c) ≤ .ofReal (1.01 * (3 / 2 ^ 200)) ∧
      mean P (fun x => .ofReal (E x c)) ≤ .ofReal (1.01 * Ω) := by
    rcases (sh Γ k).2.1 with e | e
    · have h1 : #(hiddenSet k.1) = 1 := by rw [e, card_singleton]
      simp only [C, E, h1]
      refine ⟨fun x c => ?_, fun c hc => ?_⟩
      · split_ifs; exacts [(F.excess_one w _).trans top, by positivity]
      obtain ⟨o, rfl, hf⟩ := filter_of_picked hc
      refine ⟨st Γ κ δ F N A r s k o _ _ hA ck h1 hf (fun n => (cutAt_le_one ..).trans (ENNReal.one_le_ofReal.2 (by norm_num))) (F.cut_one sm), ?_⟩
      refine le_of_eq_of_le (mean_congr _ fun x _ => ?_) (st Γ κ δ F N A r s k o (fun n => .ofReal (excess Γ.ρ κ 1 n)) Ω hA ck h1 hf
        (fun n => ENNReal.ofReal_le_ofReal ((F.excess_one w n).trans top)) (F.excess_mean w))
      split_ifs; exacts [rfl, ENNReal.ofReal_zero]
    · have h3 : #(hiddenSet k.1) = 3 := by rw [e, card_univ, Fintype.card_fin]
      have z (x c) : knownCount A r k.1 x c = 0 := sum_eq_zero fun g hg =>
        absurd (mem_filter.1 (e.ge (mem_univ g))).2 (mem_filter.1 hg).2
      have b (x c) : E x c ≤ Ω := by simp only [E, h3, z]; split_ifs; exacts [F.excess_three, Ω0]
      refine ⟨fun x c => (b x c).trans (le_mul_of_one_le_left Ω0 (by norm_num)), fun c _ => ⟨mean_le _ fun x _ => ?_,
        mean_le _ fun x _ => ENNReal.ofReal_le_ofReal ((b x c).trans (by linarith))⟩⟩
      simp only [C, h3, z]; split_ifs
      exacts [F.cut_three.trans (ENNReal.ofReal_le_ofReal (by norm_num)), zero_le]
  let m (x : Known Γ) : ℝ≥0∞ := mean π₀ (·.elim 0 fun p => .ofReal (E x p.c))
  have fin (x) : m x ≠ ⊤ := by
    refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := 2 ^ 200 * Ω)) (mean_le _ fun p _ => ?_)
    cases p; exacts [zero_le, ENNReal.ofReal_le_ofReal (cases.1 x _)]
  have eg (x) : ENNReal.ofReal (K * (1 + 1.207 * (m x).toReal)) = .ofReal K * (1 + .ofReal 1.207 * m x) := by
    rw [ENNReal.ofReal_mul (by linarith), ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one,
      ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_toReal (fin x)]
  refine ⟨fun x => .ofReal 1.207 * mean π₀ (·.elim 0 fun p => .ofReal (ec ^ 3) * C x p.c), fun x => K * (1 + 1.207 * (m x).toReal),
    fun x => one_le_mul_of_one_le_of_one_le K1 (le_add_of_nonneg_right (by positivity)), ?_, ?_, fun x off => ?_⟩
  · show mean P (fun x => _ * mean π₀ _) ≤ _
    rw [mean_mul, mean_comm]
    refine (mul_le_mul_right (mean_le (c := .ofReal (ec ^ 3) * .ofReal (1.01 * (3 / 2 ^ 200))) _ fun p hp => ?_) _).trans ?_
    · cases p
      exacts [(mean_const ..).trans_le zero_le, (mean_mul ..).trans_le (mul_le_mul_right (cases.2 _ (picked hp)).1 _)]
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    have : ec ^ 3 ≤ 1.01 ^ 3 := pow_le_pow_left₀ (by linarith) e2 3
    have T0 : (0 : ℝ) < (2 ^ 200)⁻¹ := by positivity
    rw [div_eq_mul_inv, div_eq_mul_inv]
    generalize ((2 : ℝ) ^ 200)⁻¹ = T, ec ^ 3 = u at *
    nlinarith
  · refine (mean_congr P fun x _ => eg x).trans_le ?_
    rw [mean_mul, mean_add, mean_const, mean_mul, mean_comm, ENNReal.ofReal_mul (by linarith),
      ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one, ENNReal.ofReal_mul (by norm_num)]
    refine mul_le_mul_right (add_le_add_right (mul_le_mul' (ENNReal.ofReal_le_ofReal (by norm_num)) (mean_le _ fun p hp => ?_)) _) _
    cases p
    exacts [(mean_const ..).trans_le zero_le, (cases.2 _ (picked hp)).2]
  · refine (fr Γ.ρ (model Γ) (exact Γ) A g r s k x off κ.α _ (fun c => ENNReal.ofReal (ec ^ 3) * C x c) (fun c => .ofReal (K * (1 + E x c)))
      (by linarith) flat (loc x)).mono ((ratio x off).mean_le _) (le_of_le_of_eq ?_ (eg x).symm)
    refine (mean_mono _ (g' := fun p => .ofReal K * (1 + p.elim 0 fun p => .ofReal (E x p.c))) fun p _ => ?_).trans ?_
    · cases p
      · rw [Option.elim, Option.elim, add_zero, mul_one, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by linarith)]
        exact ENNReal.ofReal_le_ofReal K3
      · rw [Option.elim, Option.elim, ENNReal.ofReal_mul (by linarith)]
        exact mul_le_mul_right (ENNReal.ofReal_add_le.trans_eq (by rw [ENNReal.ofReal_one])) _
    · rw [mean_mul, mean_add, mean_const]
      exact mul_le_mul_right (add_le_add_right ((ratio x off).mean_le _) _) _
end Ogive.Three
