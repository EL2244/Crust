import ExactSeeds.Filter.Proof.Draw
import ExactSeeds.Filter.Proof.Refusals
import ExactSeeds.Filter.Proof.Room
/-! # One message -/
noncomputable section
namespace ExactSeeds.Filter.Proof
open Classical Finset ExactSeeds.Proof
open Common hiding law
open Common.Regularity (fine)
open Online (Setting)
open ExactSeeds.Proof.One (Draw lowPart shiftW shiftY)
open LowerBounds.Exact (law Plain fixedHash cAt law_bind law_pure law_map)
open scoped BigOperators ENNReal
attribute [local irreducible] Banded doubt tops sampleInBall scale leakW leakY
variable {S : Setting} {ρ : Row} {t : Vec 6 Fq} {c : Tops → Chal} {named : Named S.f} {eW : Tops → Vec 6 ℤ} {eY : Tops → Vec 5 ℤ} {sig : Draw → Sig}

theorem view_refW {z : Draw × Gate} {a : Tops} : viewOn S t c named eW eY sig z = (a, .refusedW) ↔ tops z.1.2 = a ∧ ¬ AllPass (leakW z.1.2 (eW a)) := by
  by_cases e : tops z.1.2 = a
  · subst e
    unfold viewOn; dsimp only; split_ifs <;> simp [openAt, *]
  · refine iff_of_false (fun h => e ?_) fun h => e h.1
    rw [← show _ = a from congrArg Prod.fst h]
    unfold viewOn; dsimp only; split_ifs <;> rfl
theorem view_refY {z : Draw × Gate} {a : Tops} : viewOn S t c named eW eY sig z = (a, .refusedY) ↔
    (tops z.1.2 = a ∧ AllPass (leakW z.1.2 (eW a))) ∧ ¬ S.σ.ClearY (leakY z.1.1 (eY a)) := by
  by_cases e : tops z.1.2 = a
  · subst e
    unfold viewOn; dsimp only; split_ifs <;> simp [openAt, *]
  · refine iff_of_false (fun h => e ?_) fun h => e h.1.1
    rw [← show _ = a from congrArg Prod.fst h]
    unfold viewOn; dsimp only; split_ifs <;> rfl
theorem middle_support {z : Draw} (hz : z ∈ middleDraw.support) : z.1 ∈ (nonce 5).support := by
  obtain ⟨y, hy, hz⟩ := (PMF.mem_support_bind_iff _ _ _).1 hz
  obtain ⟨w, -, hz⟩ := (PMF.mem_support_bind_iff _ _ _).1 hz
  obtain rfl := (PMF.mem_support_pure_iff _ _).1 hz
  exact hy
theorem mass_odds {V : Type} (E : Draw × Gate → Prop) (f : Draw × Gate → V) (v : V) {P : Draw → Prop} (h : ∀ z, E z ∧ f z = v ↔ P z.1) :
    mass (gated middleDraw) E f v = .ofReal (odds P) := by
  rw [mass, show odds P = pr middleDraw P from rfl, ofReal_pr, mean_gated]
  simp only [← ind_and, h, mean_const]

variable (S ρ named) (H : Bytes → Out) (A : Mat) (s : Pair) (mu : Bytes) (t)
/-- Twice the masses of one round of step 2. -/
def nought (v : View) : ℝ≥0∞ :=
  mass (gated middleDraw) (fun z => Stays S.σ ρ z.1 ∧ ¬ Acc (zeroView S t named H mu z)) (zeroView S t named H mu) v +
    mass (gated middleDraw) (fun z => Spills S t H mu z.1) (freeView S t named H mu) v
theorem tsum_nought (φ : View → ℝ≥0∞) : ∑' v, φ v * nought S ρ t named H mu v =
    2 * mean (law (refusing (fixedHash H) S ρ t mu named)) fun o => o.elim 0 φ := by
  simp only [nought, mul_add, ENNReal.tsum_add, tsum_mass, mean_refusing]
theorem nought_eq (v : View) : nought S ρ t named H mu v = 2 * law (refusing (fixedHash H) S ρ t mu named) (some v) := by
  have := tsum_nought S ρ t named H mu fun u => ind (u = v)
  rw [tsum_eq_single v fun u n => by rw [ind_neg n, zero_mul], ind_pos rfl, one_mul] at this
  rw [this, ← mean_ind_eq]
  exact congrArg _ (congrArg _ (funext fun o => by cases o <;> simp))
theorem nought_acc {v : View} (h : Acc v) : nought S ρ t named H mu v = 0 := by
  simp only [nought, mass, ← ind_and, add_eq_zero, mean_ind_eq_zero]
  exact ⟨fun z _ k => k.1.2 (k.2 ▸ h), fun z _ k => (k.2 ▸ h : Acc _) rfl⟩
theorem nought_refW (a : Tops) : nought S ρ t named H mu (a, .refusedW) = .ofReal (refW S ρ a 0) := by
  rw [nought, refW, mass_odds _ _ _ fun z => ?_, show mass _ _ (freeView S t named H mu) _ = 0 from
    (mean_congr _ fun z _ => by simp [freeView, openAt]).trans (mean_const _ 0), add_zero]
  refine ⟨fun h => ⟨h.1.1, view_refW.1 h.2, trivial⟩, fun h => ?_⟩
  have e : zeroView S t named H mu z = (a, .refusedW) := view_refW.2 h.2.1
  exact ⟨⟨h.1, fun k => (e ▸ k : Acc _) rfl⟩, e⟩
theorem nought_refY (a : Tops) : nought S ρ t named H mu (a, .refusedY) = .ofReal (refY S ρ a 0 0) := by
  rw [nought, refY, mass_odds _ _ _ fun z => ?_, show mass _ _ (freeView S t named H mu) _ = 0 from
    (mean_congr _ fun z _ => by simp [freeView, openAt]).trans (mean_const _ 0), add_zero]
  refine ⟨fun h => ⟨h.1.1, view_refY.1 h.2⟩, fun h => ?_⟩
  have e : zeroView S t named H mu z = (a, .refusedY) := view_refY.2 h.2
  exact ⟨⟨h.1, fun k => (e ▸ k : Acc _) rfl⟩, e⟩
/-- The factor `Υ`. -/
def factor : View → ℝ
  | (a, .refusedW) => 1 + aW S.σ ρ * XW S.σ ρ s (cAt H mu a) / (1 - aW S.σ ρ)
  | (a, .refusedY) => 1 + aY S.σ ρ * XY S.σ ρ s (cAt H mu a) / (1 - aY S.σ ρ)
  | _ => 1
variable {S ρ s} (F : Fit S ρ) (k1 : size s.1 ≤ 4) (k2 : size s.2 ≤ 4)
include F
theorem one_le_factor (v : View) : 1 ≤ factor S ρ H s mu v := by
  obtain ⟨a0, a1, b0, b1⟩ := rates_lt F.base
  rcases v with ⟨a, _ | _ | _⟩
  · exact le_add_of_nonneg_right (div_nonneg (mul_nonneg a0 (XW_nonneg F.delta _ _ _)) (sub_pos.2 a1).le)
  · exact le_add_of_nonneg_right (div_nonneg (mul_nonneg b0 (XY_nonneg F.delta _ _ _)) (sub_pos.2 b1).le)
  · exact le_rfl
include k1 k2 in
/-- In the middle run a view that is not accepted has at most `Υ` times its mass in step 2. -/
theorem middle_le {v : View} (hv : ¬ Acc v) : mass (gated middleDraw) (fun z => Stays S.σ ρ z.1) (keyView S named H A s mu) v ≤
    .ofReal (factor S ρ H s mu v) * nought S ρ (image A s) named H mu v := by
  have hW (a k) : |shiftW H s mu a k| ≤ 196 := abs_shift _ k2 k
  have hY (a k) : |shiftY H s mu a k| ≤ 196 := abs_shift _ k1 k
  have f0 := (zero_le_one.trans (one_le_factor H mu F (s := s) v))
  rcases v with ⟨a, _ | _ | ⟨V, band, _ | σ⟩⟩
  · rw [nought_refW, ← ENNReal.ofReal_mul f0, mass_odds (P := fun z => Stays S.σ ρ z ∧ (tops z.2 = a ∧ ¬ AllPass (leakW z.2 (shiftW H s mu a))) ∧ True)
      _ _ _ fun z => by rw [view_refW, and_true]]
    refine ENNReal.ofReal_le_ofReal ((refW_le F a (hW a)).trans_eq ?_)
    rw [factor, XW, if_pos F.both]; rfl
  · rw [nought_refY, ← ENNReal.ofReal_mul f0, mass_odds (P := fun z => Stays S.σ ρ z ∧
      (tops z.2 = a ∧ AllPass (leakW z.2 (shiftW H s mu a))) ∧ ¬ S.σ.ClearY (leakY z.1 (shiftY H s mu a))) _ _ _ fun z => by rw [view_refY]]
    exact ENNReal.ofReal_le_ofReal (refY_le F a (hW a) (hY a))
  · let G (b : Tops) (u : Vec 6 ℤ) : ℝ≥0∞ := ind (¬ Few (image A s) b (cAt H mu b) u) *
      mean (unif Gate) fun m => ind (openAt S (image A s) named b (cAt H mu b) u none m = (a, .opened V band none))
    have box := One.lowBox_of lowTest middleLow
    have leak := One.nonceLeak_of middleLeaks
    rw [show factor S ρ H s mu (a, .opened V band none) = 1 from rfl, ENNReal.ofReal_one, one_mul, nought, mass, mass, mass, mean_gated, mean_gated, mean_gated, ← mean_add]
    refine le_trans (mean_mono _ fun z _ => ?_) (((One.mean_pass box leak G _ (shiftY H s mu) hW).trans
      (One.mean_pass box leak G 0 0 fun _ => zero_short 6).symm).trans_le (mean_mono _ fun z hz => ?_))
    · simp only [G, ← mean_mul, ← ind_and]
      refine mean_mono _ fun m _ => ind_mono fun ⟨_, e⟩ => ?_
      have n : ¬ Acc _ := e ▸ hv
      rw [acc_viewOn] at n
      simp only [keyView, viewOn] at e
      split_ifs at e with p q f
      · exact absurd ⟨p, q, f⟩ n
      · exact ⟨⟨p, clearY_pass q⟩, f, e⟩
      · cases e
      · cases e
    · simp only [G, ← mean_mul, ← ind_and, ← mean_add, Pi.zero_apply]
      refine mean_mono _ fun m _ => ?_
      by_cases h : (One.AllPass (leakW z.2 0) ∧ One.AllPass (leakY z.1 0)) ∧ ¬ Few (image A s) (tops z.2) (cAt H mu (tops z.2)) (lowPart z.2 0) ∧
        openAt S (image A s) named (tops z.2) (cAt H mu (tops z.2)) (lowPart z.2 0) none m = (a, .opened V band none)
      · rw [ind_pos h]
        obtain ⟨⟨p, q⟩, f, e⟩ := h
        by_cases o : S.σ.Over (leakW z.2 0) (leakY z.1 0)
        · exact le_add_left (ind_pos ⟨⟨⟨p, q, o⟩, f⟩, e⟩).ge
        have cl := (One.clear_iff S.σ _ _).2 ⟨⟨p, q⟩, o⟩
        have y := middle_support hz
        refine le_add_right (ind_pos ⟨⟨⟨pass_outY F.radius y q, fun _ => ((kept_pass F.radius _ _).2 ⟨p, cl.1.1⟩).1⟩,
          fun k => f (acc_viewOn.1 k).2.2⟩, ?_⟩).ge
        simp only [zeroView, viewOn, Pi.zero_apply]
        rw [if_neg (not_not.2 (show AllPass _ from p)), if_neg (not_not.2 cl.2), if_neg f, e]
      · rw [ind_neg h]; exact zero_le
  · exact absurd (Option.some_ne_none σ) hv
omit F in
theorem tsum_views (g : View → ℝ≥0∞) (h : ∀ a V b σ, g (a, .opened V b σ) = 0) : ∑' v, g v = ∑ a, (g (a, .refusedW) + g (a, .refusedY)) := by
  rw [ENNReal.tsum_prod', tsum_fintype]
  refine sum_congr rfl fun a _ => ?_
  rw [tsum_eq_sum (s := {.refusedW, .refusedY}) fun o n => ?_, sum_pair (by simp)]
  cases o
  · simp at n
  · simp at n
  · exact h ..
omit F in
theorem pow_sub_le {z : ℝ} (h : 0 ≤ z) : ENNReal.ofReal (1 + z) ^ 256 - 1 ≤ .ofReal (Real.exp (256 * z) - 1) := by
  rw [ENNReal.ofReal_sub _ zero_le_one, ENNReal.ofReal_one, ← ENNReal.ofReal_pow (by linarith)]
  refine tsub_le_tsub_right (ENNReal.ofReal_le_ofReal ?_) _
  rw [show (256 : ℝ) = (256 : ℕ) by norm_num, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp z]) _
theorem moment_le : ∑' v, ind (¬ Acc v) * ((ENNReal.ofReal (factor S ρ H s mu v) ^ 256 - 1) * nought S ρ t named H mu v) ≤
    .ofReal (stays S.σ ρ) * .ofReal (𝔼 a, Phi S.σ ρ s (cAt H mu a)) := by
  obtain ⟨a0, a1, b0, b1⟩ := rates_lt F.base
  have k0 : 0 ≤ stays S.σ ρ / 16 ^ 1536 := div_nonneg (stays_pos F.base).le (pow_nonneg (by norm_num) _)
  rw [tsum_views _ fun _ _ _ _ => by simp [factor], ← ENNReal.ofReal_mul (stays_pos F.base).le, expect_eq_sum_div_card, card_univ, card_tops,
    mul_div_assoc', mul_comm (stays _ _), mul_div_assoc, sum_mul, ENNReal.ofReal_sum_of_nonneg fun a _ =>
      mul_nonneg (phi_nonneg F.delta a0 a1 b0 b1 _ _) k0]
  refine sum_le_sum fun a _ => ?_
  have x0 := div_nonneg (mul_nonneg a0 (XW_nonneg F.delta ρ s (cAt H mu a))) (sub_pos.2 a1).le
  have y0 := div_nonneg (mul_nonneg b0 (XY_nonneg F.delta ρ s (cAt H mu a))) (sub_pos.2 b1).le
  have e0 {z : ℝ} (h : 0 ≤ z) : 0 ≤ Real.exp (256 * z) - 1 := sub_nonneg.2 (Real.one_le_exp (by linarith))
  rw [nought_refW, nought_refY, refW_zero F, refY_zero F]
  refine (add_le_add ((mul_le_of_le_one_left' (ind_le_one _)).trans (mul_le_mul_left (pow_sub_le x0) _))
    ((mul_le_of_le_one_left' (ind_le_one _)).trans (mul_le_mul_left (pow_sub_le y0) _))).trans_eq ?_
  rw [← ENNReal.ofReal_mul (e0 x0), ← ENNReal.ofReal_mul (e0 y0), ← ENNReal.ofReal_add (mul_nonneg (e0 x0) (mul_nonneg k0 (sub_pos.2 a1).le))
    (mul_nonneg (e0 y0) (mul_nonneg k0 (mul_nonneg a0 (sub_pos.2 b1).le))), Phi, mul_assoc 256, mul_assoc 256, mul_div_assoc 256, mul_div_assoc 256]
  generalize stays S.σ ρ / 16 ^ 1536 = k
  refine congrArg _ ?_
  ring

/-- The total mass of step 2 lies between `ϰ - a₀` and `θ (ϰ - a)`. -/
theorem total_between : let N := 2 * (1 - LowerBounds.Exact.pr (refusing (fixedHash H) S ρ t mu named) none)
    stays S.σ ρ - a0 ≤ N ∧ N ≤ theta S * (stays S.σ ρ - One.passRate H t mu) := by
  let good (z : Draw) := AllPass (leakW z.2 0) ∧ S.σ.ClearY (leakY z.1 0) ∧ Few t (tops z.2) (cAt H mu (tops z.2)) (lowPart z.2 0)
  have e := mean_refusing S t named H mu ρ fun _ => 1
  simp only [mul_one, acc_viewOn, mean_gated, mean_const, Pi.zero_apply] at e
  rw [← ofReal_pr, ← ofReal_pr] at e
  have e' := congrArg ENNReal.toReal e
  rw [ENNReal.toReal_mul, One.toReal_some, ← ENNReal.ofReal_add (pr_nonneg _ _) (pr_nonneg _ _),
    ENNReal.toReal_ofReal (add_nonneg (pr_nonneg _ _) (pr_nonneg _ _)), ENNReal.toReal_ofNat] at e'
  have s := pr_split middleDraw (Stays S.σ ρ) good
  have up : pr middleDraw (fun z => Stays S.σ ρ z ∧ good z) ≤ a0 :=
    (pr_mono _ fun _ _ h => ⟨h.2.1, clearY_pass h.2.2.1⟩).trans_eq (odds_pass (zero_short 6) (zero_short 5))
  have lo : One.passRate H t mu ≤ pr middleDraw fun z =>
      AllPass (leakW z.2 0) ∧ AllPass (leakY z.1 0) ∧ Few t (tops z.2) (cAt H mu (tops z.2)) (lowPart z.2 0) :=
    (ENNReal.ofReal_le_ofReal_iff (pr_nonneg _ _)).1 ((One.passRate_le lowTest nonceTest hintRule H t mu).trans_eq (ofReal_pr _ _).symm)
  have ov : pr middleDraw (fun z => AllPass (leakW z.2 0) ∧ AllPass (leakY z.1 0) ∧ S.σ.Over (leakW z.2 0) (leakY z.1 0)) ≤ 0.1954 * S.σ.delta :=
    (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by norm_num) (delta_nonneg _))).1
      ((ofReal_pr _ _).trans_le (One.all_pass_over_le (One.lowOver_of middleLow) middleNonce S.σ))
  rw [pr_split _ _ fun z => S.σ.Over (leakW z.2 0) (leakY z.1 0)] at lo
  rw [pr_split _ _ fun z => Few t (tops z.2) (cAt H mu (tops z.2)) (lowPart z.2 0)] at ov
  have l1 := pr_mono middleDraw (E := fun z => (AllPass (leakW z.2 0) ∧ AllPass (leakY z.1 0) ∧
      Few t (tops z.2) (cAt H mu (tops z.2)) (lowPart z.2 0)) ∧ ¬ S.σ.Over (leakW z.2 0) (leakY z.1 0)) (E' := fun z => Stays S.σ ρ z ∧ good z)
    fun z hz ⟨⟨p, q, f⟩, o⟩ => by
      have cl := (One.clear_iff S.σ _ _).2 ⟨⟨p, q⟩, o⟩
      have y := middle_support hz
      exact ⟨⟨pass_outY F.radius y q, fun _ => ((kept_pass F.radius _ _).2 ⟨p, cl.1.1⟩).1⟩, p, cl.2, f⟩
  have l2 := pr_mono middleDraw (E := fun z => (AllPass (leakW z.2 0) ∧ AllPass (leakY z.1 0) ∧
      Few t (tops z.2) (cAt H mu (tops z.2)) (lowPart z.2 0)) ∧ S.σ.Over (leakW z.2 0) (leakY z.1 0))
    (E' := fun z => (AllPass (leakW z.2 0) ∧ AllPass (leakY z.1 0) ∧ S.σ.Over (leakW z.2 0) (leakY z.1 0)) ∧
      Few t (tops z.2) (cAt H mu (tops z.2)) (lowPart z.2 0)) fun z _ ⟨⟨p, q, f⟩, o⟩ => ⟨⟨p, q, o⟩, f⟩
  have p0 := pr_nonneg middleDraw (Spills S t H mu)
  have a1 := (rate_le H t mu).trans a0_lt.le
  have d0 := delta_nonneg S.σ
  have k := F.stays
  change stays S.σ ρ = _ at s
  change _ + pr middleDraw (Spills S t H mu) ≤ _ at ov
  change _ = pr middleDraw (fun z => Stays S.σ ρ z ∧ ¬ good z) + _ at e'
  intro N
  rw [show N = _ from e', theta]
  exact ⟨by linarith, by nlinarith [mul_le_mul_of_nonneg_left (show 0.3908 ≤ stays S.σ ρ - One.passRate H t mu by linarith) d0]⟩
end ExactSeeds.Filter.Proof
