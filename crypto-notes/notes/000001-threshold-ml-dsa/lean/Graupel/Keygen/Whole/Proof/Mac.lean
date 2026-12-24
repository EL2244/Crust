import Graupel.Keygen.Whole.Proof.Unread
import Moulin.Proof.CoverAlgebra
/-! # Key generation: the MAC check passes on a false row with chance one in the size of the field -/
noncomputable section
namespace Graupel.Keygen.Whole
open Classical Finset Function Common Common.Threshold
open Moulin (Fp RowShare coords)
open Checks (P')
open Late Unread
open scoped ENNReal
namespace Mac

/-! ## The check value -/
section
variable {κ ι : Type} [Fintype κ] [Fintype ι]
theorem claim_add (c : Moulin.Claim κ) (S S' : RowShare κ) : c.check (S + S') = c.check S + c.check S' := by
  simp only [Moulin.Claim.check, Prod.snd_add, Prod.fst_add, Pi.add_apply, mul_add, sum_add_distrib]; ring
theorem claim_whole (c : Moulin.Claim κ) (m : κ → Fp) (Δ : Moulin.F) : c.check (Δ, fun k => m k • Δ) = c.error m * Δ := by
  simp only [Moulin.Claim.check, Moulin.Claim.error, sub_mul, sum_mul, mul_smul_comm, smul_mul_assoc]
theorem error_forms (a : ι → κ → Fp) (φ : ι → Moulin.F) (y b : ι → Fp) (z : κ → Fp) :
    Moulin.Claim.error ⟨fun c => ∑ f, a f c • φ f, ∑ f, (y f - b f) • φ f⟩ z = ∑ f, (∑ c, a f c * z c + b f - y f) • φ f := by
  simp only [Moulin.Claim.error, smul_sum, smul_smul, add_sub_assoc, add_smul, sum_smul, sum_add_distrib]
  rw [sum_comm, sub_eq_add_neg, ← sum_neg_distrib]
  simp only [mul_comm (z _), ← neg_smul, neg_sub]
theorem sum_split (a z z' : κ → Fp) (m : Fp) : ∑ c, a c * (z + z') c - m = ∑ c, a c * z c + (∑ c, a c * z' c - m) := by
  simp only [Pi.add_apply, mul_add, sum_add_distrib, add_sub_assoc]
end
theorem check_add (v : View) (h h' : Held) : v.check (h + h') = v.check h + v.check h' := by
  simp only [View.check, Prod.snd_add, Prod.fst_add, Pi.add_apply, claim_add, sum_add_distrib]; ring
theorem check_zero (v : View) : v.check 0 = 0 := left_eq_add.1 ((congrArg v.check (add_zero 0)).symm.trans (check_add v 0 0))
theorem form_add (v : View) (f : Form) (z z' : Cell → Fp) (one : Fp) :
    v.form f (z + z') one = ∑ c, (f.factor v.table v.bits v.weights c : Fp) * z c + v.form f z' one := by
  unfold View.form Form.on
  exact sum_split ..
/-- The keys of the long row and of the small rows. -/
abbrev RowKeys := Moulin.F × (Fin 4 → Fin 4 → Moulin.F)
def keyed (R : Others) (c : RowKeys) : Others := { R with key := c.1, small := c.2 }
variable (L : Lead) (ω : Fin 4 → Coin) (R : Others)
theorem check_whole (c : RowKeys) (v : View) : v.check (L.whole ω (keyed R c)) =
    rowGap L ω R v * c.1 + ∑ k, ∑ r, (coords.symm (ω k r) - coords.symm (v.coin k r)) * c.2 k r := by
  refine congrArg₂ (· + ·) ((claim_whole _ (L.whole ω R).1 c.1).trans ?_)
    (sum_congr rfl fun k _ => sum_congr rfl fun r _ => (claim_whole _ (ω k r) (c.2 k r)).trans ?_)
  · rw [error_forms]
    simp only [rowGap, gap, values, form_add]
  · rw [Moulin.Claim.error, Moulin.coords, Module.Basis.equivFun_symm_apply, Module.Basis.equivFun_symm_apply]
variable {T N : ℕ} {C : Finset Party} {loads : Table → Prop}
theorem check_handed (fit : Fit T N C) (σ : Names) (w : Held) (v : View) :
    ∑ j ∈ honest N C, v.check (handed N C σ w j) = v.check w + ∑ j ∈ honest N C, v.check (handed N C σ 0 j) := by
  simp only [handed_eq σ w, check_add, sum_add_distrib, apply_ite v.check, check_zero]
  rw [sum_ite_eq', if_pos (lead_mem fit)]
/-- A linear form with a factor other than 0 takes a given value on uniform keys with chance one in the size of the field. -/
theorem rare {a : Moulin.F} {b : Fin 4 → Fin 4 → Moulin.F} (h : a ≠ 0 ∨ ∃ k r, b k r ≠ 0) (y : Moulin.F) :
    mean (unif RowKeys) (fun c => ind (a * c.1 + ∑ k, ∑ r, b k r * c.2 k r = y)) = (Fintype.card Moulin.F : ℝ≥0∞)⁻¹ := by
  refine mean_shift _ (fun d => ?_) y
  rcases h with h | ⟨k, r, h⟩
  · refine ⟨(a⁻¹ * d, 0), fun x => ?_⟩
    simp only [Prod.fst_add, Prod.snd_add, zero_add, mul_add, mul_inv_cancel_left₀ h, add_assoc]
  · refine ⟨(0, Pi.single k (Pi.single r ((b k r)⁻¹ * d))), fun x => ?_⟩
    have e : ∑ k', ∑ r', b k' r' * (Pi.single k (Pi.single r ((b k r)⁻¹ * d)) : Fin 4 → Fin 4 → Moulin.F) k' r' = d := by
      rw [sum_eq_single k (fun k' _ ne => by simp [Pi.single_eq_of_ne ne]) (by simp),
        sum_eq_single r (fun r' _ ne => by simp [Pi.single_eq_of_ne ne]) (by simp)]
      simp [mul_inv_cancel_left₀ h]
    simp only [Prod.fst_add, Prod.snd_add, zero_add, Pi.add_apply, mul_add, sum_add_distrib, e]
    ring

/-! ## The run -/
variable (N C) in
/-- The view v has a false row, and its check passes for the keys c and the named shares n. -/
def Passed (c : RowKeys) (n : Option Names) (v : View) : Prop := (rowGap L ω R v ≠ 0 ∨ v.coin ≠ ω) ∧
  v.check (L.whole ω (keyed R c)) =
    -(∑ j ∈ honest N C, v.check (handed N C (n.getD 0) 0 j) + ∑ c ∈ C with c.val < N, v.commits c)
theorem passed_rare (n : Option Names) (v : View) :
    mean (unif RowKeys) (fun c => ind (Passed L ω R N C c n v)) ≤ (Fintype.card Moulin.F : ℝ≥0∞)⁻¹ := by
  by_cases h : rowGap L ω R v ≠ 0 ∨ v.coin ≠ ω
  · refine (mean_ind_mono _ fun c _ e => (check_whole L ω R c v).symm.trans e.2).trans (rare (h.imp_right fun ne => ?_) _).le
    by_contra all
    refine ne (funext fun k => funext fun r => ?_)
    by_contra e
    exact all ⟨k, r, fun z => e (coords.symm.injective (sub_eq_zero.1 z)).symm⟩
  · simp only [Passed, h, false_and, ind_false, mean_const, zero_le]
variable {E : Evaluator} {F : Primitives E}
theorem run_le (H : Orders) (fit : Fit T N C) (A : Adversary T N C loads F) (t : Answers) (lift : Party → RQ) :
    (mean (unif RowKeys) fun c => mean (outcome T N C loads F A t L ω (keyed R c) lift)
      fun r => ind (FalseRow N C L ω (keyed R c) r.2)) ≤ (Fintype.card Moulin.F : ℝ≥0∞)⁻¹ := by
  simp only [fun c => mean_outcome (lift := lift) A t L ω (keyed R c) fun s => ind (FalseRow N C L ω (keyed R c) s),
    show ∀ c, L.start N C (keyed R c) = L.start N C R from fun _ => rfl]
  refine late_seen (h := fun c => served T N C loads F (L.whole ω (keyed R c)) lift) (o := fun _ => false)
    (Inv := fun c => Good T N C loads (L.whole ω (keyed R c))) (Op := fun u => Sent N C 31 u.1.2.1)
    (π := fun u => (known u.1, u.2)) (Φ := fun _ _ => (Fintype.card Moulin.F : ℝ≥0∞)⁻¹)
    (Ψ := fun c _ y => ind (Passed L ω R N C c y.1.1 (y.1.2.at N C 31))) (fun c => good_step H fit) ?_ ?_ ?_ ?_ ?_
    (Prog.Calls.none (A ()) 0).law (fun c => good_start H fit L R t) (not_sent_start fit L R 31)
  · exact fun x u _ _ c c' => served_seen x u fun i _ ne _ j v => holding_share _ _ j v ne rfl fun _ _ => rfl
  · exact fun _ _ _ _ _ _ => (mean_const ..).le
  · exact fun _ u _ => passed_rare L ω R _ _
  · intro c p _ u _ hu op
    refine mean_le _ fun r hr => ind_mono fun e => ?_
    obtain ⟨good, later⟩ := later_run H fit p hu r hr
    obtain ⟨names, view⟩ := later.fixed fit hu op
    have check := (settled H fit good e.1).check
    refine (names ▸ view ▸ ⟨e.2, ?_⟩ : Passed L ω R N C c u.1.1 (u.1.2.1.at N C 31))
    rw [eq_neg_iff_add_eq_zero, ← add_assoc, ← check_handed fit]
    exact check
  · intro a _ u hu op
    refine mean_le _ fun c _ => (ind_neg fun e => op ?_).le.trans zero_le
    exact sent_of_settled (settled H fit (hu c) e.1) (by omega) le_rfl
theorem mean_keyed (φ : Others → ℝ≥0∞) : mean Others.law φ = mean Others.law fun R => mean (unif RowKeys) fun c => φ (keyed R c) := by
  simp only [Others.law, mean_bind', mean_pure', keyed, mean_const, mean_unif_prod]
theorem inv_card : (Fintype.card Moulin.F : ℝ≥0∞)⁻¹ = .ofReal (1 / P' ^ 3) := by
  rw [show Fintype.card Moulin.F = P' ^ 3 from Moulin.Cover.fieldSize, one_div, ENNReal.ofReal_inv_of_pos (by unfold P'; positivity),
    ← Nat.cast_pow, ENNReal.ofReal_natCast]
end Mac

theorem macCheck (H : Orders) : MacCheck := fun T N C loads E F A fit => by
  refine mean_le _ fun κ _ => mean_le _ fun f _ => mean_le _ fun ω _ => ?_
  rw [Mac.mean_keyed, ← Mac.inv_card]
  exact mean_le _ fun R _ => Mac.run_le _ ω R H fit A _ _
end Graupel.Keygen.Whole
