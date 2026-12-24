import Ml87.Glaze.Game.Proof.Untested.Plan
import Ml87.Glaze.Game.Proof.Honest.Block
import Ml87.Glaze.JointTest.Nonce.Main
import Ml87.Glaze.JointTest.Proof.Steering
-- A copy of `Glaze.Game.Proof.Untested.JoinTools` at the constants of ML-DSA-87.
/-! # The tests on scores are needed: lists of answers, keys and tables -/
noncomputable section
namespace Glaze.Game.Untested.Proof
open Common hiding Vec
open Common.Threshold Common.Threshold.Witness Common.KeyOnly MeasureTheory Function Classical JointTest Glaze.Game.Run Real
open Finset hiding image
open scoped ENNReal
namespace Join
variable {Γ : Setting} {α β : Type} (P : Probe Γ) (g : Table Γ)

/-! ## Tables -/
theorem law_eq (p : Prog (Bytes ⊕ Ora Γ) (Hashes Γ) Prop) : (world Γ).env.law p = lazy (fun z => match z with
    | .inl _ => Common.unif Out | .inr z => z.law) p fun _ => none := by
  refine (Env.law_random _ p).trans (congrArg (lazy · p _) ?_)
  funext z; cases z <;> rfl
/-- A linear bound at each table holds under random oracles. -/
theorem tables_le (p q : Prog (Bytes ⊕ Ora Γ) (Hashes Γ) Prop) {a b c : ℝ≥0∞}
    (h : ∀ g, a * fixed g p True ≤ b * fixed g q True + c) : AllTables fun E => a * E.law p True ≤ b * E.law q True + c := by
  refine ⟨?_, fun g => by simpa only [Common.Env.law_fixed] using h g⟩
  let : ∀ z, MeasurableSpace (Hashes Γ z) := fun _ => ⊤
  have : ∀ z, DiscreteMeasurableSpace (Hashes Γ z) := fun _ => ⟨fun _ => trivial⟩
  have meas (q : Prog (Bytes ⊕ Ora Γ) (Hashes Γ) Prop) : Measurable fun g => fixed (Witness.fill (fun _ => none) g) q True :=
    (Witness.measurable_fixed q True).comp (measurable_fill _ _ fun z _ => measurable_pi_apply z)
  refine (congrArg (fun l : PMF Prop => a * l True) (law_eq p)).trans_le (le_of_le_of_eq ?_ (congrArg (fun l : PMF Prop => b * l True + c) (law_eq q)).symm)
  rw [lazy_eq_lintegral, lazy_eq_lintegral, ← lintegral_const_mul _ (meas p), ← lintegral_const_mul _ (meas q)]
  refine (lintegral_mono fun g => h _).trans ?_
  rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]

/-! ## Lists -/
/-- The values among `n` independent draws. -/
def listLaw (q : PMF (Option α)) (n : ℕ) : PMF (List α) := (each n fun _ => q).map fun o => (List.ofFn o).filterMap id
theorem listLaw_succ (q : PMF (Option α)) (n : ℕ) : listLaw q (n + 1) = q.bind fun o => (listLaw q n).map (o.toList ++ ·) := by
  rw [listLaw, each_succ_pmf, PMF.map_bind]
  refine congrArg _ (funext fun o => ?_)
  rw [listLaw, PMF.map_comp, PMF.map_comp]
  exact congrArg (PMF.map · _) (funext fun t => by cases o <;> simp [List.ofFn_succ])
theorem fixed_list (p : Prog (Bytes ⊕ Ora Γ) (Hashes Γ) (Option α)) (l : List β) :
    fixed g (l.filterMapM fun _ => p) = listLaw (fixed g p) l.length := by
  induction l with
  | nil => exact (PMF.pure_map (fun o : Fin 0 → Option α => (List.ofFn o).filterMap id) Fin.elim0).symm
  | cons a l ih =>
    rw [List.filterMapM_cons, List.length_cons, listLaw_succ, Witness.fixed_bind]
    refine congrArg _ (funext fun o => ?_)
    cases o with
    | none => exact ih.trans (PMF.map_id _).symm
    | some b => exact (Witness.fixed_bind ..).trans (by rw [ih]; rfl)
theorem listLaw_cpl {p q : PMF (Option α)} {k ε : ℝ≥0∞} (c : Coupled Eq k ε p q) (n : ℕ) :
    Coupled Eq (k ^ n) (n * ε) (listLaw p n) (listLaw q n) := by
  induction n with
  | zero => simpa using Coupled.of_eq (p := listLaw p 0) (p' := listLaw q 0) rfl
  | succ n ih =>
    rw [listLaw_succ, listLaw_succ, pow_succ', Nat.cast_succ, add_mul, one_mul, add_comm]
    exact c.bind fun a b e => e ▸ Coupled.map (ih.mono (fun _ _ e => congrArg _ e) le_rfl le_rfl)
theorem listLaw_map (p : PMF β) (f : β → Option α) (n : ℕ) :
    listLaw (p.map f) n = (each n fun _ => p).map fun y => (List.ofFn y).filterMap f := by
  simp only [listLaw, ← Subgaussian.pi_eq_each, Subgaussian.pi_map, PMF.map_comp]
  exact congrArg (PMF.map · _) (funext fun y => by simp [List.ofFn_eq_map, List.filterMap_map, Function.comp_def])
theorem factor_le {n : ℕ} (h : n ≤ 2 ^ 64) : (1 + 2⁻¹ ^ 66 : ℝ≥0∞) ^ n ≤ 2 := by
  have e : (1 + 2⁻¹ ^ 66 : ℝ≥0∞) = .ofReal (1 + 2⁻¹ ^ 66) := by
    rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one, ENNReal.ofReal_pow (by norm_num),
      ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
  rw [e, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_ofNat 2]
  refine ENNReal.ofReal_le_ofReal ((pow_le_pow_left₀ (by positivity) ((add_comm ..).trans_le (add_one_le_exp _)) n).trans ?_)
  have l : (n : ℝ) ≤ 2 ^ 64 := by exact_mod_cast h
  rw [← exp_nat_mul, ← le_log_iff_exp_le two_pos]
  nlinarith [log_two_gt_d9]
theorem error_le {n : ℕ} (h : n ≤ 2 ^ 64) : (n * 2⁻¹ ^ 164 : ℝ≥0∞) ≤ 2⁻¹ ^ 100 := by
  have l : (n : ℝ≥0∞) ≤ 2 ^ 64 := by exact_mod_cast h
  refine (mul_le_mul_left l _).trans_eq ?_
  rw [show 164 = 64 + 100 from rfl, pow_add, ← mul_assoc, ← mul_pow, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_pow, one_mul]

/-! ## Keys -/
/-- The mean over matrix and deal. -/
def overKeys (F : Public → Deal Γ.ρ → ℝ≥0∞) : ℝ≥0∞ :=
  mean (Common.unif (Rho × Mat)) fun a => mean (given (deal Γ.ρ) Γ.Δ.pass) fun d => F (a, image a.2 d.secret) d
theorem mean_plainWith (f : PoolDraw Γ) (φ : Public × (Party Γ.ρ → Deal Γ.ρ) × List Heard → ℝ≥0∞) :
    mean (fixed g (plainWith P f)) φ = overKeys fun k d =>
      mean (listLaw (fixed g (f k d (muAt g.H k.pk P.M))) P.ids.length) fun l => φ (k, d.heldBy, l) := by
  refine (mean_bind ..).trans (congrArg _ (funext fun a => (mean_bind ..).trans (congrArg _ (funext fun d => ?_))))
  refine (congrArg (mean · φ) (Witness.fixed_bind g (digest ..) _)).trans ?_
  erw [(reads_fixed g).digest (H := g.H) (fun _ => rfl), PMF.pure_bind, Witness.fixed_bind, fixed_list, mean_bind]
  exact congrArg _ (funext fun l => mean_pure ..)
/-- A bound under each good key holds on average, but for bad matrices and long keys. -/
theorem overKeys_le (small : KeySmall) {r : ℝ} (row : Γ.ρ ∈ rows) (haar : Γ.R.NearHaar) (sound : Γ.Δ.Sound r) {Qa Qs} (fits : P.Fits Qa Qs)
    {F G : Public → Deal Γ.ρ → ℝ≥0∞} (one : ∀ k d, F k d ≤ 1) (h : ∀ k d, Sane P r k d → size d.secret.1 ≤ 2 ^ 14 → F k d ≤ G k d) :
    overKeys F ≤ overKeys G + (2⁻¹ ^ 290 + .ofReal (r / 2 ^ 700)) := by
  have some : (deal Γ.ρ).toOuterMeasure {d | Γ.Δ.pass d} ≠ 0 := fun z => by simpa [z] using sound.rate
  have bad : mean (Common.unif (Rho × Mat)) (fun a => ind ¬ Smooth a.2) ≤ 2⁻¹ ^ 290 := by
    have : mean (Common.unif Mat) (fun A => ind ¬ Smoothing.Even (1 / 2 ^ 110) (√32 * 941) 941 A) ≤ 1 / 2 ^ 290 := goodMatrices
    rw [mean_unif_prod]
    refine mean_le _ fun _ _ => ?_
    rw [show (1 / 2 ^ 110 : ℝ) = 2⁻¹ ^ 110 by norm_num, one_div, ENNReal.inv_pow] at this
    exact this
  calc overKeys F ≤ mean (Common.unif (Rho × Mat)) fun a => mean (given (deal Γ.ρ) Γ.Δ.pass) fun d =>
        G (a, image a.2 d.secret) d + (ind (¬ Smooth a.2) + ind (2 ^ 14 < size d.secret.1)) := by
        refine mean_mono _ fun a _ => mean_mono _ fun d hd => ?_
        by_cases e : Smooth a.2
        · by_cases s : size d.secret.1 ≤ 2 ^ 14
          · exact (h (a, image a.2 d.secret) d ⟨row, haar, sound, fits.1, fits.2.2.2.2.2.2.2.2, fits.2.1, fits.2.2.1, e, given_passes some hd⟩ s).trans le_self_add
          · rw [ind_pos (show 2 ^ 14 < size d.secret.1 from not_le.1 s)]; exact (one ..).trans (le_add_left le_add_self)
        · rw [ind_pos e]; exact (one ..).trans (le_add_left le_self_add)
    _ ≤ _ := by
        simp only [mean_add, mean_const]
        exact add_le_add le_rfl (add_le_add bad (small _ row _ _ sound))
theorem overKeys_add (F G : Public → Deal Γ.ρ → ℝ≥0∞) : overKeys (fun k d => F k d + G k d) = overKeys F + overKeys G := by
  simp only [overKeys, mean_add]
theorem overKeys_mul (c : ℝ≥0∞) (F : Public → Deal Γ.ρ → ℝ≥0∞) : overKeys (fun k d => c * F k d) = c * overKeys F := by
  simp only [overKeys, mean_mul]
theorem overKeys_const (c : ℝ≥0∞) : overKeys (Γ := Γ) (fun _ _ => c) = c := by simp only [overKeys, mean_const]
end Join

end Glaze.Game.Untested.Proof
