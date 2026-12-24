import Ml87.Glaze.Game.Proof.Signing.Plan
import Ml87.Glaze.Game.Proof.Signing.ReleasesMass
import Ml87.Glaze.Game.Proof.Figures.All
-- A copy of `Glaze.Game.Proof.Signing.Releases` at the constants of ML-DSA-87.
/-! # A pass releases nonces on cosets -/
noncomputable section
namespace Glaze.Game.Signing
open Common hiding Vec
open Common.Threshold Common.KeyOnly Common.Subgaussian MeasureTheory Classical JointTest Prem Run Run.Passing Real
open Finset hiding image pi
open scoped ENNReal
namespace Releasing

theorem split_cases {ι Z W C : Type} [Fintype ι] (q : ι → PMF Z) (im : Z → W) (pick : (ι → W) → Option C) (Φ : C → (ι → Z) → ℝ≥0∞) :
    mean (pi q) (fun z => (pick fun i => im (z i)).elim 0 (Φ · z)) =
      ∑' w, (pick w).elim 0 fun c => mean (pi q) fun z => (∏ i, ind (im (z i) = w i)) * Φ c z := by
  rw [funext fun z : ι → Z => tsum_cases (fun i => im (z i)) fun w => (pick w).elim 0 (Φ · z), mean_tsum]
  refine tsum_congr fun w => ?_
  cases pick w with
  | none => simp
  | some c => simp only [Option.elim_some, ind, Fintype.prod_ite_zero, prod_const_one, funext_iff]

section Draws
variable {ι : Type} [Fintype ι] {ρ : Row} {R : Rotation} {A : Mat} {c : Chal}
theorem drawn_eq (x κ) (w : Twist R) : Prem.drawn ρ A x κ w c = (Passing.front ρ A x κ w).bind fun z =>
    (scored ρ x z.1.1.κ z.2.1.2 c).map fun n => (z.1.1, z.2.1.1, z.2.2, n) := ext_mean fun φ => by
  simp only [Passing.front, Prem.drawn, mean_map, mean_bind, mean_bind', mean_pure']
theorem drawn_image {x κ} (h : Honest (images A) (2⁻¹ ^ 110) (partyAt ρ x κ c)) (w : Twist R) (t : Common.Vec 8 Fq) :
    mean (Prem.drawn ρ A x κ w c) (fun d => ind (image A d.2.2.1 = t)) ≤ .ofReal Numbers.es * inside t := by
  rw [mean_drawn h]
  refine mean_le _ fun j _ => ?_
  haveI := within_prob (shell_lt (j.1 + w.shift) (j.2 + w.shift'))
  simp only [mean_const]
  refine (lintegral_mono fun z => (image_within h _ t).1).trans_eq ?_
  rw [lintegral_const, source, measure_univ, mul_one]
variable {x : ι → Pair} {κ : ι → Fin 128 → ℤ} (s : ∀ i, Signer A ρ.B ρ.dev (partyAt ρ (x i) (κ i) c)) (ω : ι → Twist R) (w : ι → Common.Vec 8 Fq)
include s
/-- Nonces and the sum of the scores, on the cosets of `w`. -/
theorem draws_mass (G : ℤ → ℝ≥0∞) (T : (ι → Pair) → ℝ≥0∞) : mean (pi fun i => Prem.drawn ρ A (x i) (κ i) (ω i) c)
    (fun D => (∏ i, ind (image A (D i).2.2.1 = w i)) * (G (∑ i, (D i).2.2.2) * T fun i => (D i).2.2.1)) =
    ∑' y, (∑' n, mass A (fun i => partyAt ρ (x i) (κ i) c) w shells y n * G n) * T fun i => parts (y i) := by
  rw [← mean_map _ (fun (D : ι → Entry × ℤ × Pair × ℤ) i => (D i).2.2) fun D =>
    (∏ i, ind (image A (D i).1 = w i)) * (G (∑ i, (D i).2) * T fun i => (D i).1), ← pi_map _ fun _ (D : Entry × ℤ × Pair × ℤ) => D.2.2,
    mean, tsum_pi_prod, tsum_pairs]
  refine tsum_congr fun y => ?_
  simp only [pi_apply, drawn_pair (s _).honest, mass, tsum_sumMass_mul, prod_mul_distrib, ← ENNReal.tsum_mul_right]
  exact tsum_congr fun n => by ring
/-- The proof of one member fails. -/
theorem draws_fail (h : Fintype.card ι ≤ 25) (j : ι) : mean (pi fun i => Prem.drawn ρ A (x i) (κ i) (ω i) c)
    (fun D => (∏ i, ind (image A (D i).2.2.1 = w i)) * ind ¬ (D j).1.Proves ρ (ω j) c (D j).2.1 (D j).2.2.2) ≤
    .ofReal 1.00001 * (∏ i, inside (w i)) * failGiven ρ (κ j) (ω j) c := by
  have e (D : ι → Entry × ℤ × Pair × ℤ) : (∏ i, ind (image A (D i).2.2.1 = w i)) * ind (¬ (D j).1.Proves ρ (ω j) c (D j).2.1 (D j).2.2.2) =
      ∏ i, ind (image A (D i).2.2.1 = w i) * if i = j then ind ¬ (D i).1.Proves ρ (ω i) c (D i).2.1 (D i).2.2.2 else 1 := by
    rw [prod_mul_distrib, prod_ite_eq', if_pos (mem_univ j)]
  rw [funext e, mean_pi_prod _ fun i (d : Entry × ℤ × Pair × ℤ) => ind (image A d.2.2.1 = w i) *
    if i = j then ind ¬ d.1.Proves ρ (ω i) c d.2.1 d.2.2.2 else 1]
  refine (prod_le_prod' (g := fun i => .ofReal Numbers.es * inside (w i) * if i = j then failGiven ρ (κ i) (ω i) c else 1)
    fun i _ => ?_).trans ?_
  · split_ifs
    · simpa only [ind_and] using drawn_fail (s i).honest (ω i) (w i)
    · simpa only [mul_one] using drawn_image (s i).honest (ω i) (w i)
  · rw [prod_mul_distrib, prod_mul_distrib, prod_ite_eq', if_pos (mem_univ j), prod_const, card_univ]
    exact mul_le_mul_left (mul_le_mul_left (es_pow h) _) _
end Draws

variable {Γ : Setting} {S : Finset (Party Γ.ρ)} {k : Public} {d : Deal Γ.ρ} {pick : Pad 11 → Option Pick}
/-- The discrete values of all members at the challenge `c`. -/
def draws (S : Finset (Party Γ.ρ)) (k : Public) (d : Deal Γ.ρ) (ω : Party Γ.ρ → Twist Γ.R) (c : Chal) : PMF (S → Entry × ℤ × Pair × ℤ) :=
  pi fun i : S => Prem.drawn (Γ.row #S) k.1.2 (Γ.Δ.rest d S i) (Γ.Δ.shape #S (Γ.Δ.rest d S i)) (ω i) c
/-- The result of an attempt, from these values and the coin. -/
def result (k : Public) (d : Deal Γ.ρ) (ω : Party Γ.ρ → Twist Γ.R) (p : Pick) (E : ℤ) (D : S → Entry × ℤ × Pair × ℤ) : Option (Option Sig) :=
  if (Γ.row #S).InWindow (E + ∑ i, (D i).2.2.2 : ℤ) then some (if ∀ i, (D i).1.Proves (Γ.row #S) (ω i) p.c (D i).2.1 (D i).2.2.2 then
    combine k 0 p (modq (∑ i, (D i).2.2.1.1) + scale p.c (modq d.secret.1)) else none) else none
theorem mean_trial (F : Option (Option Sig) → ℝ≥0∞) (F0 : F none = 0) : mean (trial pick S k d) (fun t => F t.2) =
    ∑' w : S → Common.Vec 8 Fq, (pick (∑ i, cells (w i))).elim 0 fun p => mean (tossed Γ.ρ Γ.R) fun ω => mean (draws S k d ω p.c) fun D =>
      (∏ i, ind (image k.1.2 (D i).2.2.1 = w i)) * mean (Γ.row #S).coin fun E => F (result k d ω p E.1 D) := by
  have one (ω : Party Γ.ρ → Twist Γ.R) := split_cases
    (fun i : S => Passing.front (Γ.row #S) k.1.2 (Γ.Δ.rest d S i) (Γ.Δ.shape #S (Γ.Δ.rest d S i)) (ω i)) (fun z => image k.1.2 z.2.2)
    (fun w => pick (∑ i, cells (w i))) fun p z => mean (pi fun i : S => scored (Γ.row #S) (Γ.Δ.rest d S i) (z i).1.1.κ (z i).2.1.2 p.c) fun θ =>
      mean (Γ.row #S).coin fun E => F (result k d ω p E.1 fun i => ((z i).1.1, (z i).2.1.1, (z i).2.2, θ i))
  refine .trans ?_ ((congrArg (mean (tossed Γ.ρ Γ.R)) (funext one)).trans ((mean_tsum ..).trans (tsum_congr fun w => ?_)))
  · simp only [trial, mean_bind, mean_map, Passing.front, pi_bind, pi_map]
    rw [mean_comm]
    refine congrArg _ (funext fun ω => congrArg _ (funext fun e => (mean_comm ..).trans (congrArg _ (funext fun y => ?_))))
    cases pick (∑ i, cells (image k.1.2 (y i).2)) with
    | none => simp [F0]
    | some p => simp only [Option.elim_some, mean_map]; exact mean_comm ..
  · cases pick (∑ i, cells (w i)) with
    | none => simp
    | some p => simp only [Option.elim_some, draws, drawn_eq, pi_bind, pi_map, mean_bind, mean_map, mean_mul]
theorem Good.signer (g : Good S k d) {c : Chal} (f : Fit c) (i : S) :
    Signer k.1.2 (Γ.row #S).B (Γ.row #S).dev (partyAt (Γ.row #S) (Γ.Δ.rest d S i) (Γ.Δ.shape #S (Γ.Δ.rest d S i)) c) := Prem.signer g.row g.even (g.check i i.2).2 f
theorem Good.card (g : Good S k d) : Fintype.card S = (Γ.row #S).T' := (Fintype.card_coe S).trans g.size
theorem small {x : ℝ} (h : x ≤ 5.52) : 25 * (1.00001 * 2⁻¹ ^ 169) ≤ 0.00005 * exp (-x) := by
  have a : 1 ≤ exp (-x) * exp (6 : ℕ) := by rw [← exp_add]; exact one_le_exp (by push_cast; linarith)
  have b := a.trans (mul_le_mul_of_nonneg_left ((exp_nat_le 6).trans (show _ ≤ (406 : ℝ) by norm_num)) (exp_pos (-x)).le)
  exact (show _ ≤ (1 / 10 ^ 8 : ℝ) by norm_num).trans (by linarith)
/-- The bound at one pick. -/
theorem at_pick (g : Good S k d) (w : S → Common.Vec 8 Fq) (p : Pick) (f : Fit p.c) :
    .ofReal (0.9693 * exp (-((Γ.row #S).level / 1000))) * ((∏ i, inside (w i)) *
      mean (released S k d w p.c) fun y => ind (Takes k d p (∑ i, (parts (y i)).1))) ≤
    mean (tossed Γ.ρ Γ.R) (fun ω => mean (draws S k d ω p.c) fun D =>
      (∏ i, ind (image k.1.2 (D i).2.2.1 = w i)) * mean (Γ.row #S).coin fun E => ind ((result k d ω p E.1 D).join ≠ none)) +
      (∏ i, inside (w i)) * .ofReal (0.0069 * exp (-((Γ.row #S).level / 1000))) := by
  have t : Fintype.card S ≤ 25 := (Good.card g).trans_le (rows_rate _ g.row).1.2
  have fail (j : S) : mean (tossed Γ.ρ Γ.R) (fun ω => mean (draws S k d ω p.c) fun D => (∏ i, ind (image k.1.2 (D i).2.2.1 = w i)) *
      ind ¬ (D j).1.Proves (Γ.row #S) (ω j) p.c (D j).2.1 (D j).2.2.2) ≤ (∏ i, inside (w i)) * .ofReal (1.00001 * 2⁻¹ ^ 169) := by
    refine (mean_mono _ fun ω _ => draws_fail (Good.signer g f) (fun i : S => ω i) w t j).trans ?_
    rw [mean_mul, tossed, mean_indep_at _ (j : Party Γ.ρ) fun w => failGiven (Γ.row #S) _ w p.c, ← failure_eq, mul_comm (ENNReal.ofReal _), mul_assoc,
      ENNReal.ofReal_mul (by norm_num)]
    exact mul_le_mul_right (mul_le_mul_right ((Qty.figured _ g.haar _ g.row).fail _ _ (g.check j j.2).1 f (room g.row (g.check j j.2).2 f)) _) _
  have e := exp_pos (-((Γ.row #S).level / 1000 : ℝ))
  calc _ ≤ mean (tossed Γ.ρ Γ.R) fun ω => mean (draws S k d ω p.c) (fun D => (∏ i, ind (image k.1.2 (D i).2.2.1 = w i)) *
          (mean (Γ.row #S).coin (fun E => ind ((Γ.row #S).InWindow (E.1 + ∑ i, (D i).2.2.2 : ℤ))) * ind (Takes k d p (∑ i, (D i).2.2.1.1)))) +
          (∏ i, inside (w i)) * .ofReal (0.00685 * exp (-((Γ.row #S).level / 1000))) := le_mean _ fun ω _ =>
        (pass_mass g.row (Good.card g) (Good.signer g f) fun _ => ind_le_one _).trans_eq (congrArg (· + _) (draws_mass (Good.signer g f) (fun i : S => ω i) w
          (fun n => mean (Γ.row #S).coin fun E => ind ((Γ.row #S).InWindow (E.1 + n : ℤ))) fun y => ind (Takes k d p (∑ i, (y i).1))).symm)
    _ ≤ mean (tossed Γ.ρ Γ.R) fun ω => mean (draws S k d ω p.c) (fun D => (∏ i, ind (image k.1.2 (D i).2.2.1 = w i)) *
          (mean (Γ.row #S).coin (fun E => ind ((result k d ω p E.1 D).join ≠ none)) + ∑ j, ind ¬ (D j).1.Proves (Γ.row #S) (ω j) p.c (D j).2.1 (D j).2.2.2)) +
          (∏ i, inside (w i)) * .ofReal (0.00685 * exp (-((Γ.row #S).level / 1000))) := by
        refine mean_mono _ fun ω _ => add_le_add (mean_mono _ fun D _ => mul_le_mul_right ?_ _) le_rfl
        rw [← mean_mul_const, ← mean_add_const]
        refine mean_mono _ fun E _ => ?_
        rw [← ind_and]
        refine (ind_mono fun ⟨a, b⟩ => ?_).trans ((ind_or_le ..).trans (add_le_add le_rfl (ind_exists_mem_le univ _)))
        refine (Classical.em _).imp (fun c => ?_) fun c => let ⟨j, h⟩ := not_forall.1 c; ⟨j, mem_univ j, h⟩
        rwa [result, if_pos a, if_pos c, Option.join_some]
    _ ≤ _ := by
        simp only [mul_add, mul_sum, mean_add, mean_sum, mean_const, add_assoc]
        refine add_le_add le_rfl ((add_le_add (sum_le_card_nsmul _ _ _ fun j _ => fail j) le_rfl).trans ?_)
        rw [card_univ, nsmul_eq_mul, mul_left_comm, ← mul_add, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        refine mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _
        have := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 t) (show (0 : ℝ) ≤ 1.00001 * 2⁻¹ ^ 169 by positivity)
        have := small ((level_mem g.row).2.trans (by norm_num))
        push_cast at *
        linarith
theorem passes_le (g : Good S k d) (w : S → Common.Vec 8 Fq) (p : Pick) (f : Fit p.c) (ω : Party Γ.ρ → Twist Γ.R) :
    mean (draws S k d ω p.c) (fun D => (∏ i, ind (image k.1.2 (D i).2.2.1 = w i)) * mean (Γ.row #S).coin fun E => ind (result k d ω p E.1 D ≠ none)) ≤
      (∏ i, inside (w i)) * .ofReal (0.98 * exp (-((Γ.row #S).level / 1000))) := by
  have := shells_prob
  have t : Fintype.card S ≤ 25 := (Good.card g).trans_le (rows_rate _ g.row).1.2
  have a := draws_mass (Good.signer g f) (fun i : S => ω i) w (fun n => mean (Γ.row #S).coin fun E => ind ((Γ.row #S).InWindow (E.1 + n : ℤ))) fun _ => 1
  have b := passMass_le g.row
  rw [passMass_eq g.size, mean_tsum] at b
  simp only [mul_one, mean_mul, add_zero, ← Int.cast_add] at a b
  refine le_trans (mean_mono _ fun D _ => mul_le_mul_right (mean_mono _ fun E _ => ind_mono fun c => ?_) _) (a.trans_le ?_)
  · by_contra h
    exact c (if_neg h)
  rw [ENNReal.tsum_comm]
  simp only [ENNReal.tsum_mul_right]
  refine (ENNReal.tsum_le_tsum fun n => mul_le_mul_left (tsum_mass (Good.signer g f) t shells n).1 _).trans ?_
  simp only [mul_assoc, ENNReal.tsum_mul_left]
  rw [mul_left_comm]
  refine mul_le_mul_right ((mul_le_mul_right b _).trans ?_) _
  rw [← ENNReal.ofReal_mul (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (by linarith [exp_pos (-((Γ.row #S).level / 1000 : ℝ))])
theorem unfit (g : Good S k d) : mean (trial pick S k d) (fun t => ind ¬ t.1) ≤ 2⁻¹ ^ 180 := by
  have t : (Fintype.card S : ℝ) ≤ 25 := by exact_mod_cast (Good.card g).trans_le (rows_rate _ g.row).1.2
  simp only [trial, mean_bind, mean_map, mean_const]
  refine le_trans (mean_ind_mono _ fun e _ h => let ⟨i, hi⟩ := not_forall.1 h; ⟨i, mem_univ i, hi⟩)
    ((mean_ind_exists_le univ _ fun i (e : S → Run.Listed) => ¬ (e i).1.Fits).trans
      ((sum_le_card_nsmul _ _ (.ofReal (2⁻¹ ^ 185)) fun i _ => ?_).trans ?_))
  · have := mean_pi_apart (fun i : S => listed (Γ.Δ.shape #S (Γ.Δ.rest d S i))) i (fun e => ind ¬ e.1.Fits) (fun _ => 1) fun _ _ => rfl
    simp only [mul_one, mean_const] at this
    rw [this, ← mean_map _ (fun e : Run.Listed => ¬ e.1.Fits) ind, mean_ind_true]
    exact (Qty.figured _ g.haar _ g.row).long _
  · rw [card_univ, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_ofNat 2,
      ← ENNReal.ofReal_inv_of_pos two_pos, ← ENNReal.ofReal_pow (by norm_num)]
    exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right t (by positivity)).trans (by norm_num))
end Releasing
open Releasing

theorem releases : Releases := by
  intro Γ S k d pick g fit e
  have whole (a : ℝ≥0∞) : ∑' w : S → Common.Vec 8 Fq, (∏ i, inside (w i)) * a = a := by
    rw [ENNReal.tsum_mul_right, show ∑' w : S → Common.Vec 8 Fq, ∏ i, inside (w i) = 1 from (pi fun _ : S => inside).tsum_coe, one_mul]
  refine ⟨?_, ?_, unfit g⟩
  · rw [mean_trial (fun o => ind (o.join ≠ none)) (by simp [ind]), ← whole (.ofReal (0.0069 * e)), ← ENNReal.tsum_add, mean, ← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun w => ?_
    cases h : pick (∑ i, cells (w i)) with
    | none => simp
    | some p => exact at_pick g w p (fit _ p h)
  · rw [mean_trial (fun o => ind (o ≠ none)) (by simp [ind]), ← whole (.ofReal (0.98 * e))]
    refine ENNReal.tsum_le_tsum fun w => ?_
    cases h : pick (∑ i, cells (w i)) with
    | none => exact zero_le
    | some p => exact mean_le _ fun ω _ => passes_le g w p (fit _ p h) ω

end Glaze.Game.Signing
