import ExactSeeds.Filter.Proof.OneTop
/-! # One message, with the hole in the nonce alone -/
noncomputable section
namespace ExactSeeds.Filter.Alone.Proof
open Classical Finset ExactSeeds.Proof Filter.Proof
open Common hiding law
open Common.Regularity (fine)
open Online (Setting Log Band)
open ExactSeeds.Proof.One (Draw lowPart cuts shiftW shiftY sigOn KeyGood)
open LowerBounds.Exact (law Plain fixedHash cAt muOf law_bind law_pure law_map law_sample law_sample_bind)
open scoped BigOperators ENNReal
attribute [local irreducible] Banded doubt tops sampleInBall scale leakW leakY

/-- The view is accepted. -/
def Acc (v : Sight) : Prop := v.1.sig ≠ none
section Views
variable (S : Setting) (t : Vec 6 Fq) (c : Tops → Chal) (named : Named S.f) (eW : Tops → Vec 6 ℤ) (eY : Tops → Vec 5 ℤ) (sig : Draw → Sig)
/-- The plain view of a draw and a mask. -/
def viewOn (z : Draw × Gate) : Sight := if S.σ.low.Clear (leakW z.1.2 (eW (tops z.1.2))) then (Filter.Proof.viewOn S t c named eW eY sig z, none)
  else ((tops z.1.2, .refusedW), some (leakW z.1.2 (eW (tops z.1.2))))
variable {S t c named eW eY sig}
theorem acc_viewOn {z : Draw × Gate} : Acc (viewOn S t c named eW eY sig z) ↔ S.σ.low.Clear (leakW z.1.2 (eW (tops z.1.2))) ∧
    S.σ.ClearY (leakY z.1.1 (eY (tops z.1.2))) ∧ Few t (tops z.1.2) (c (tops z.1.2)) (lowPart z.1.2 (eW (tops z.1.2))) := by
  unfold viewOn
  split_ifs with h
  · exact Filter.Proof.acc_viewOn.trans ⟨fun k => ⟨h, k.2⟩, fun k => ⟨h.2, k.2⟩⟩
  · exact iff_of_false (fun k => k rfl) fun k => h k.1
theorem top_viewOn (z : Draw × Gate) : (viewOn S t c named eW eY sig z).1.1 = tops z.1.2 := by
  unfold viewOn Filter.Proof.viewOn; dsimp only; split_ifs <;> rfl
theorem view_of_finer {x x' : Draw} {m m' : Gate} (he : ∀ a k, |eW a k| ≤ 196)
    (h : finer (cuts S.B t c eW (sums named)) x m = finer (cuts S.B t c eW (sums named)) x' m') (n : ¬ Acc (viewOn S t c named eW eY sig (x, m))) :
    viewOn S t c named eW eY sig (x, m) = viewOn S t c named eW eY sig (x', m') := by
  simp only [viewOn, ← One.tops_of_finer h, ← One.leakW_of_finer h] at n ⊢
  split_ifs with p
  · rw [if_pos p] at n; rw [Filter.Proof.view_of_finer he h n]
  · rfl
theorem wide_views {ρ : Row} (hr : ρ.r ≤ 196) (A : Mat) (he : ∀ a k, |eW a k| ≤ 196) (φ : Sight → ℝ≥0∞) (h1 : ∀ v, φ v ≤ 1) (h0 : ∀ v, Acc v → φ v = 0) :
    mean (gated (realDraw A)) (fun z => ind (Stays S.σ ρ z.1) * φ (viewOn S t c named eW eY sig z)) ≤
      mean (gated middleDraw) (fun z => ind (Stays S.σ ρ z.1) * φ (viewOn S t c named eW eY sig z)) + .ofReal (wide S.B A) := by
  rw [mean_gated, mean_gated]
  refine (One.mean_wide A (One.card_cuts S.B t c eW (sums named)) (fun x m => ind (Stays S.σ ρ x) * φ (viewOn S t c named eW eY sig (x, m)))
    (fun _ _ => mul_le_one' (ind_le_one _) (h1 _)) fun x m x' m' h => ?_).1
  rw [ind_congr ⟨stays_of_finer hr h, stays_of_finer hr h.symm⟩]
  by_cases n : Acc (viewOn S t c named eW eY sig (x, m))
  · by_cases n' : Acc (viewOn S t c named eW eY sig (x', m'))
    · rw [h0 _ n, h0 _ n']
    · rw [view_of_finer he h.symm n']
  · rw [view_of_finer he h n]
theorem view_marks {z : Draw × Gate} {v : View} {l : Leak 6} : viewOn S t c named eW eY sig z = (v, some l) ↔
    v = (tops z.1.2, .refusedW) ∧ leakW z.1.2 (eW (tops z.1.2)) = l ∧ ¬ S.σ.low.Clear l := by
  unfold viewOn
  split_ifs with h
  · exact iff_of_false (by simp) fun k => k.2.2 (k.2.1 ▸ h)
  · exact ⟨fun e => by cases e; exact ⟨rfl, rfl, h⟩, fun ⟨a, b, _⟩ => by rw [a, b]⟩
theorem view_none {z : Draw × Gate} {v : View} : viewOn S t c named eW eY sig z = (v, none) ↔
    S.σ.low.Clear (leakW z.1.2 (eW (tops z.1.2))) ∧ Filter.Proof.viewOn S t c named eW eY sig z = v := by
  unfold viewOn
  split_ifs with h <;> simp [h]
end Views

variable (H : Bytes → Out) (S : Setting) (ρ : Row) (t : Vec 6 Fq) (named : Named S.f) (A : Mat) (s : Pair) (mu : Bytes)
abbrev keyView := viewOn S (image A s) (cAt H mu) named (shiftW H s mu) (shiftY H s mu) (sigOn H A s mu)
abbrev zeroView := viewOn S t (cAt H mu) named 0 0 fun _ => ⟨[], 0, fun _ => false⟩
def freeView (z : Draw × Gate) : Sight := (Filter.Proof.freeView S t named H mu z, none)
theorem law_plain (y : Vec 5 ℤ) : law (plain (fixedHash H) S A s mu named y) = (unif Gate).map fun m => keyView H S named A s mu ((y, A.app (modq y)), m) := by
  simp only [plain, challengeOf_fixed, LowerBounds.Exact.prog_pure_bind, keyView, viewOn]
  change law (if S.σ.low.Clear (leakW _ (shiftW H s mu _)) then _ else _) = _
  split_ifs
  · rw [law_map, Filter.Proof.law_plain, PMF.map_comp]; rfl
  · exact (law_pure _).trans (PMF.map_const _ _).symm
theorem mean_refusing (φ : Sight → ℝ≥0∞) : 2 * mean (law (refusing (fixedHash H) S ρ t mu named)) (fun o => o.elim 0 φ) =
    mean (gated middleDraw) (fun z => ind (Stays S.σ ρ z.1 ∧ ¬ Acc (zeroView H S t named mu z)) * φ (zeroView H S t named mu z)) +
      mean (gated middleDraw) fun z => ind (Spills S t H mu z.1) * φ (freeView H S t named mu z) := by
  rw [mean_gated, mean_gated, ← mean_add, refusing, law_sample_bind, mean_bind, ← mean_mul]
  refine congrArg _ (funext fun ⟨y, w⟩ => ?_)
  simp only [challengeOf_fixed, LowerBounds.Exact.prog_pure_bind, law_sample_bind, mean_bind, One.mean_bool, Bool.false_eq_true, if_false, if_true,
    acc_viewOn, Spills, freeView, Filter.Proof.freeView, zeroView, viewOn, Filter.Proof.viewOn, Pi.zero_apply, ← One.lowPart_zero]
  rw [show sampleInBall (H (take 48 (H (mu ++ w1Encode (tops w))))) = cAt H mu (tops w) from rfl]
  have cp : S.σ.low.Clear (leakW w 0) → AllPass (leakW w 0) := And.right
  generalize cAt H mu (tops w) = k
  generalize Stays S.σ ρ (y, w) = p₁
  generalize S.σ.low.Clear (leakW w 0) = p₀ at cp ⊢
  generalize AllPass (leakW w 0) = p₂ at cp ⊢
  generalize S.σ.ClearY (leakY y 0) = p₃
  generalize AllPass (leakY y 0) = p₄
  generalize S.σ.Over (leakW w 0) (leakY y 0) = p₅
  generalize Few t (tops w) k (lowPart w 0) = p₆
  congr 1
  · by_cases p₁ <;> by_cases p₀ <;> by_cases p₃ <;> by_cases p₆ <;> simp_all [law_map, law_opens, Acc, View.sig, openAt]
  · by_cases p₂ <;> by_cases p₄ <;> by_cases p₅ <;> by_cases p₆ <;> simp [law_map, law_opens, *]
/-- Twice the masses of one round of step 2. -/
def nought (v : Sight) : ℝ≥0∞ :=
  mass (gated middleDraw) (fun z => Stays S.σ ρ z.1 ∧ ¬ Acc (zeroView H S t named mu z)) (zeroView H S t named mu) v +
    mass (gated middleDraw) (fun z => Spills S t H mu z.1) (freeView H S t named mu) v
theorem nought_eq (v : Sight) : nought H S ρ t named mu v = 2 * law (refusing (fixedHash H) S ρ t mu named) (some v) := by
  have : ∑' u, ind (u = v) * nought H S ρ t named mu u = 2 * mean (law (refusing (fixedHash H) S ρ t mu named)) fun o => o.elim 0 fun u => ind (u = v) := by
    simp only [nought, mul_add, ENNReal.tsum_add, tsum_mass, mean_refusing]
  rw [tsum_eq_single v fun u n => by rw [ind_neg n, zero_mul], ind_pos rfl, one_mul] at this
  rw [this, ← mean_ind_eq]
  exact congrArg _ (congrArg _ (funext fun o => by cases o <;> simp))
theorem nought_acc {v : Sight} (h : Acc v) : nought H S ρ t named mu v = 0 := by
  simp only [nought, mass, ← ind_and, add_eq_zero, mean_ind_eq_zero]
  exact ⟨fun z _ k => k.1.2 (k.2 ▸ h), fun z _ k => (k.2 ▸ h : Acc _) rfl⟩
/-- The chance of a draw with no place in the hole, in the cell `a`, with no mark on the low part and a refusal on the nonce. -/
def refY (a : Tops) (e : Vec 6 ℤ) (d : Vec 5 ℤ) : ℝ := odds fun z => Stays S.σ ρ z ∧ (tops z.2 = a ∧ S.σ.low.Clear (leakW z.2 e)) ∧ ¬ S.σ.ClearY (leakY z.1 d)
theorem view_refY {S : Setting} {t c} {named : Named S.f} {eW eY sig} {z : Draw × Gate} {a : Tops} : viewOn S t c named eW eY sig z = ((a, .refusedY), none) ↔
    (tops z.1.2 = a ∧ S.σ.low.Clear (leakW z.1.2 (eW a))) ∧ ¬ S.σ.ClearY (leakY z.1.1 (eY a)) := by
  rw [view_none, Filter.Proof.view_refY]
  by_cases e : tops z.1.2 = a
  · subst e
    have cp : S.σ.low.Clear (leakW z.1.2 (eW (tops z.1.2))) → AllPass (leakW z.1.2 (eW (tops z.1.2))) := And.right
    exact ⟨fun h => ⟨⟨rfl, h.1⟩, h.2.2⟩, fun h => ⟨h.1.2, ⟨rfl, cp h.1.2⟩, h.2⟩⟩
  · simp only [e, false_and, and_false]
theorem nought_refY (a : Tops) : nought H S ρ t named mu ((a, .refusedY), none) = .ofReal (refY S ρ a 0 0) := by
  rw [nought, refY, mass_odds _ _ _ fun z => ?_, show mass _ _ (freeView H S t named mu) _ = 0 from
    (mean_congr _ fun z _ => by simp [freeView, Filter.Proof.freeView, openAt]).trans (mean_const _ 0), add_zero]
  have k := view_refY (S := S) (t := t) (c := cAt H mu) (named := named) (eW := 0) (eY := 0) (sig := fun _ => ⟨[], 0, fun _ => false⟩) (z := z) (a := a)
  simp only [Pi.zero_apply] at k
  refine ⟨fun h => ⟨h.1.1, k.1 h.2⟩, fun h => ?_⟩
  have e : zeroView H S t named mu z = ((a, .refusedY), none) := k.2 h.2
  exact ⟨⟨h.1, fun k => (e ▸ k : Acc _) rfl⟩, e⟩
/-- The factor `Υ`. -/
def factor : Sight → ℝ
  | ((a, .refusedY), none) => 1 + aY S.σ ρ * XY S.σ ρ s (cAt H mu a) / (1 - aY S.σ ρ)
  | _ => 1
variable {S ρ s} (F : Fit S ρ)
include F
theorem stays_iff {z : Draw} : Stays S.σ ρ z ↔ ∀ i, ¬ HoleY ρ.r (z.1 i) := and_iff_left fun b => by rw [F.alone] at b; cases b
theorem refY_eq (a : Tops) {e : Vec 6 ℤ} (he : ∀ k, |e k| ≤ 196) (d : Vec 5 ℤ) : refY S ρ a e d = (523383 / q) ^ 1536 * (1 - S.σ.low.rate (631 / 523383)) *
    (kY ρ - pr (nonce 5) fun y => (∀ i, ¬ HoleY ρ.r (y i)) ∧ S.σ.ClearY (leakY y d)) := by
  rw [refY, odds_stays S.σ (fun w => tops w = a ∧ S.σ.low.Clear (leakW w e)) fun y => ¬ S.σ.ClearY (leakY y d), kY, ← pow_five, ← part_out F.radius,
    pr_split _ (fun y : Vec 5 ℤ => ∀ i, ¬ HoleY ρ.r (y i)) fun y => S.σ.ClearY (leakY y d), add_sub_cancel_left, ← cell_clear S.σ.low a he]
  refine congrArg (· * _) (pr_congr _ fun w _ => ?_)
  rw [Sorting.Clear, near_leakW w e 0, F.alone]
  exact ⟨fun ⟨_, a, b, c⟩ => ⟨a, c, b⟩, fun ⟨a, c, b⟩ => ⟨nofun, a, b, c⟩⟩
theorem clear_zero : (pr (nonce 5) fun y => (∀ i, ¬ HoleY ρ.r (y i)) ∧ S.σ.ClearY (leakY y 0)) = kY ρ * aY S.σ ρ := by
  rw [aY, odds_nonce _ F.radius, stays_eq _ F.radius, mul_div_mul_left _ _ (kW_pos F.base).ne', mul_div_cancel₀ _ (kY_pos F.base).ne', out_clear _ F.radius,
    pr_clearY _ (zero_short 5)]
theorem low_nonneg : 0 ≤ (523383 / q : ℝ) ^ 1536 * (1 - S.σ.low.rate (631 / 523383)) :=
  cell_clear S.σ.low 0 (zero_short 6) ▸ pr_nonneg _ _
theorem one_le_factor (v : Sight) : 1 ≤ factor H S ρ s mu v := by
  obtain ⟨-, -, b0, b1⟩ := rates_lt F.base
  rcases v with ⟨⟨a, _ | _ | _⟩, _ | _⟩ <;> try exact le_rfl
  exact le_add_of_nonneg_right (div_nonneg (mul_nonneg b0 (XY_nonneg F.delta _ _ _)) (sub_pos.2 b1).le)
theorem middle_le (k1 : size s.1 ≤ 4) (k2 : size s.2 ≤ 4) {v : Sight} (hv : ¬ Acc v) :
    mass (gated middleDraw) (fun z => Stays S.σ ρ z.1) (keyView H S named A s mu) v ≤ .ofReal (factor H S ρ s mu v) * nought H S ρ (image A s) named mu v := by
  have hW (a k) : |shiftW H s mu a k| ≤ 196 := abs_shift _ k2 k
  have hY (a k) : |shiftY H s mu a k| ≤ 196 := abs_shift _ k1 k
  have f0 := (zero_le_one.trans (one_le_factor H mu F (s := s) v))
  rcases v with ⟨v, _ | l⟩
  swap
  · have side (eW eY sig) : mass (gated middleDraw) (fun z => Stays S.σ ρ z.1) (viewOn S (image A s) (cAt H mu) named eW eY sig) (v, some l) =
        mean (nonce 5) fun y => ind (∀ i, ¬ HoleY ρ.r (y i)) * mean (unif _) fun w => ind (v = (tops w, .refusedW) ∧ leakW w 0 = l ∧ ¬ S.σ.low.Clear l) := by
      simp only [mass, mean_gated, view_marks, mean_const, One.mean_middle_draw, stays_iff F, mean_mul,
        ← One.mean_lowLeak middleLeaks eW fun a u => ind (v = (a, .refusedW) ∧ u = l ∧ ¬ S.σ.low.Clear l)]
    refine ((side ..).trans (side 0 0 fun _ => ⟨[], 0, fun _ => false⟩).symm).trans_le (le_trans (le_add_right (mean_mono _ fun z _ => ?_))
      (le_mul_of_one_le_left' (ENNReal.one_le_ofReal.2 (one_le_factor H mu F _))))
    rw [← ind_and, ← ind_and]
    exact ind_mono fun ⟨k, e⟩ => ⟨⟨k, fun c => hv ((show zeroView H S (image A s) named mu z = _ from e) ▸ c)⟩, e⟩
  rcases v with ⟨a, _ | _ | ⟨V, band, _ | σ⟩⟩
  · refine le_trans (le_of_eq ((mean_congr _ fun z _ => ?_).trans (mean_const _ 0))) zero_le
    rw [ind_neg (p := _ = _) fun e => ?_, mul_zero]
    obtain ⟨p, e⟩ := view_none.1 e
    obtain ⟨rfl, n⟩ := view_refW.1 e
    exact n p.2
  · have n := (sub_pos.2 (rates_lt F.base).2.2.2).ne'
    rw [nought_refY, ← ENNReal.ofReal_mul f0, mass_odds (P := fun z => Stays S.σ ρ z ∧ (tops z.2 = a ∧ S.σ.low.Clear (leakW z.2 (shiftW H s mu a))) ∧
      ¬ S.σ.ClearY (leakY z.1 (shiftY H s mu a))) _ _ _ fun z => by rw [view_refY]]
    refine ENNReal.ofReal_le_ofReal ((refY_eq F a (hW a) _).trans_le ?_)
    rw [refY_eq F a (zero_short 6), clear_zero F]
    refine (mul_le_mul_of_nonneg_left (sub_le_sub_left (nonce_passes F.base (hY a)) _) (low_nonneg F)).trans_eq ?_
    change _ = (1 + aY S.σ ρ * ((∑ i, x ρ.r (-shiftY H s mu a i) : ℤ) / (1048183 * (1 - S.σ.delta))) / (1 - aY S.σ ρ)) * _
    generalize (523383 / q : ℝ) ^ 1536 * (1 - S.σ.low.rate (631 / 523383)) = C
    generalize ((∑ i, x ρ.r (-shiftY H s mu a i) : ℤ) / (1048183 * (1 - S.σ.delta)) : ℝ) = X
    field_simp
    ring
  · let G (b : Tops) (u : Vec 6 ℤ) : ℝ≥0∞ := ind (¬ Few (image A s) b (cAt H mu b) u) *
      mean (unif Gate) fun m => ind (openAt S (image A s) named b (cAt H mu b) u none m = (a, .opened V band none))
    have box := One.lowBox_of lowTest middleLow
    have leak := One.nonceLeak_of middleLeaks
    rw [show factor H S ρ s mu ((a, .opened V band none), none) = 1 from rfl, ENNReal.ofReal_one, one_mul, nought, mass, mass, mass, mean_gated, mean_gated,
      mean_gated, ← mean_add]
    refine le_trans (mean_mono _ fun z _ => ?_) (((One.mean_pass box leak G _ (shiftY H s mu) hW).trans
      (One.mean_pass box leak G 0 0 fun _ => zero_short 6).symm).trans_le (mean_mono _ fun z hz => ?_))
    · simp only [G, ← mean_mul, ← ind_and]
      refine mean_mono _ fun m _ => ind_mono fun ⟨_, e⟩ => ?_
      have n : ¬ Acc _ := e ▸ hv
      rw [acc_viewOn] at n
      obtain ⟨cl, e⟩ := view_none.1 e
      simp only [Filter.Proof.viewOn] at e
      split_ifs at e with p q f
      · exact absurd ⟨cl, q, f⟩ n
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
        · exact le_add_left (ind_pos ⟨⟨⟨p, q, o⟩, f⟩, congrArg (·, none) e⟩).ge
        have cl := (One.clear_iff S.σ _ _).2 ⟨⟨p, q⟩, o⟩
        refine le_add_right (ind_pos ⟨⟨(stays_iff F).2 (pass_outY F.radius (middle_support hz) q), fun k => f (acc_viewOn.1 k).2.2⟩, view_none.2 ⟨cl.1, ?_⟩⟩).ge
        simp only [Filter.Proof.viewOn, Pi.zero_apply]
        rw [if_neg (not_not.2 (show AllPass _ from p)), if_neg (not_not.2 cl.2), if_neg f, e]
      · rw [ind_neg h]; exact zero_le
  · exact absurd (Option.some_ne_none σ) hv
theorem moment_le : ∑' v, ind (¬ Acc v) * ((ENNReal.ofReal (factor H S ρ s mu v) ^ 256 - 1) * nought H S ρ t named mu v) ≤
    .ofReal (stays S.σ ρ) * .ofReal (𝔼 a, Phi S.σ ρ s (cAt H mu a)) := by
  obtain ⟨a0, a1, b0, b1⟩ := rates_lt F.base
  have k0 : 0 ≤ stays S.σ ρ / 16 ^ 1536 := div_nonneg (stays_pos F.base).le (pow_nonneg (by norm_num) _)
  rw [ENNReal.tsum_prod', tsum_congr fun v => tsum_eq_single none fun l n => by
      obtain ⟨l, rfl⟩ := Option.ne_none_iff_exists'.1 n
      rcases v with ⟨_, _ | _ | _⟩ <;> simp [factor],
    tsum_views _ fun _ _ _ _ => by simp [factor], ← ENNReal.ofReal_mul (stays_pos F.base).le, expect_eq_sum_div_card, card_univ, card_tops,
    mul_div_assoc', mul_comm (stays _ _), mul_div_assoc, sum_mul, ENNReal.ofReal_sum_of_nonneg fun a _ =>
      mul_nonneg (phi_nonneg F.delta a0 a1 b0 b1 _ _) k0]
  refine sum_le_sum fun a _ => ?_
  have y0 := div_nonneg (mul_nonneg b0 (XY_nonneg F.delta ρ s (cAt H mu a))) (sub_pos.2 b1).le
  have e0 {z : ℝ} (h : 0 ≤ z) : 0 ≤ Real.exp (256 * z) - 1 := sub_nonneg.2 (Real.one_le_exp (by linarith))
  have up : refY S ρ a 0 0 ≤ stays S.σ ρ / 16 ^ 1536 * (aW S.σ ρ * (1 - aY S.σ ρ)) := by
    rw [refY_eq F a (zero_short 6), clear_zero F, stays_eq _ F.radius, kW_alone _ (by simp [F.alone]), one_mul, aW, if_neg (by simp [F.alone]), ← sixteen,
      ← mul_assoc, div_mul_eq_mul_div, mul_left_comm, mul_div_cancel_left₀ _ (pow_pos (by norm_num) _).ne', ← mul_one_sub, mul_comm (kY ρ) (_ ^ _), mul_assoc (_ ^ _) (kY ρ)]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (pow_nonneg (by norm_num [q]) _) (sub_le_self _ (rate_nonneg _ (by norm_num) (by norm_num))))
      (mul_nonneg (kY_pos F.base).le (sub_pos.2 b1).le)
  rw [nought_refY, show factor H S ρ s mu ((a, .refusedW), none) = 1 from rfl, ENNReal.ofReal_one, one_pow, tsub_self, zero_mul, mul_zero, zero_add]
  refine ((mul_le_of_le_one_left' (ind_le_one _)).trans (mul_le_mul' (pow_sub_le y0) (ENNReal.ofReal_le_ofReal up))).trans_eq ?_
  rw [← ENNReal.ofReal_mul (e0 y0), Phi, XW, if_neg (by simp [F.alone]), mul_zero, zero_div, Real.exp_zero, sub_self, mul_zero, zero_add, mul_assoc 256,
    mul_div_assoc 256]
  generalize stays S.σ ρ / 16 ^ 1536 = k
  refine congrArg _ ?_
  ring
/-- The total mass of step 2 lies between `ϰ - a₀` and `θ (ϰ - a)`. -/
theorem total_between : let N := 2 * (1 - LowerBounds.Exact.pr (refusing (fixedHash H) S ρ t mu named) none)
    stays S.σ ρ - a0 ≤ N ∧ N ≤ theta S * (stays S.σ ρ - One.passRate H t mu) := by
  let good (z : Draw) := S.σ.low.Clear (leakW z.2 0) ∧ S.σ.ClearY (leakY z.1 0) ∧ Few t (tops z.2) (cAt H mu (tops z.2)) (lowPart z.2 0)
  have e := mean_refusing H S ρ t named mu fun _ => 1
  simp only [mul_one, acc_viewOn, mean_gated, mean_const, Pi.zero_apply] at e
  rw [← ofReal_pr, ← ofReal_pr] at e
  have e' := congrArg ENNReal.toReal e
  rw [ENNReal.toReal_mul, One.toReal_some, ← ENNReal.ofReal_add (pr_nonneg _ _) (pr_nonneg _ _),
    ENNReal.toReal_ofReal (add_nonneg (pr_nonneg _ _) (pr_nonneg _ _)), ENNReal.toReal_ofNat] at e'
  have s := pr_split middleDraw (Stays S.σ ρ) good
  have up : pr middleDraw (fun z => Stays S.σ ρ z ∧ good z) ≤ a0 :=
    (pr_mono _ fun _ _ h => ⟨h.2.1.2, clearY_pass h.2.2.1⟩).trans_eq (odds_pass (zero_short 6) (zero_short 5))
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
      exact ⟨(stays_iff F).2 (pass_outY F.radius y q), cl.1, cl.2, f⟩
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
end ExactSeeds.Filter.Alone.Proof
