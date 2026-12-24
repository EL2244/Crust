import Ml87.Glaze.Common.Tools.GaussConv
import Ml87.Glaze.Groups.Proof.Key.Sums
/-! # One coefficient: the hidden value given offsets and residues, and the values of the reduction -/
noncomputable section
namespace Glaze.Game.Joined.Groups
open Common hiding Vec
open Common.Gauss Common.Subgaussian JointTest JointTest.Proof MeasureTheory ProbabilityTheory Real Classical Function
open Finset hiding image pi
open scoped ENNReal
variable {ι κ Y β : Type} [Fintype ι] [Fintype κ]

theorem pair_apply (p : PMF Y) (f : Y → PMF β) (y : Y) (s : β) : (p.bind fun y => (f y).map (y, ·)) (y, s) = p y * f y s := by
  rw [PMF.bind_apply, tsum_eq_single y fun y' ne => by simp [PMF.map_apply, ne.symm], PMF.map_apply, tsum_eq_single s fun s' ne => by simp [ne.symm], if_pos rfl]
/-- A joint distribution whose masses are those of `G` up to a band, times a factor that reads the first value alone. -/
theorem condition {J : PMF (Y × β)} {G : Y → PMF β} {g : Y → ℝ≥0∞} {t : Y → β → ℝ} {lo hi : ℝ} (l0 : 0 < lo) (ht : ∀ y s, lo ≤ t y s ∧ t y s ≤ hi)
    (h : ∀ y s, J (y, s) = g y * (.ofReal (t y s) * G y s)) : ∃ p : Y → PMF β, J = ((J.map Prod.fst).bind fun y => (p y).map (y, ·)) ∧
      ∀ y, RatioLe (.ofReal (hi / lo)) (p y) (G y) ∧ RatioLe (.ofReal (hi / lo)) (G y) (p y) := by
  have up (y) : ∑' s, .ofReal (t y s) * G y s ≠ ⊤ := ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := hi)) <|
    (ENNReal.tsum_le_tsum fun s => mul_le_mul_left (ENNReal.ofReal_le_ofReal (ht y s).2) _).trans_eq (by rw [ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one])
  have dn (y) : ∑' s, .ofReal (t y s) * G y s ≠ 0 := ne_of_gt <| (ENNReal.ofReal_pos.2 l0).trans_le <|
    le_trans (by rw [ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one]) (ENNReal.tsum_le_tsum fun s => mul_le_mul_left (ENNReal.ofReal_le_ofReal (ht y s).1) _)
  refine ⟨fun y => .normalize _ (dn y) (up y), PMF.ext fun ⟨y, s⟩ => ?_, fun y => ?_⟩
  · have first : J.map Prod.fst y = g y * ∑' s, .ofReal (t y s) * G y s := by
      rw [PMF.map_apply, ENNReal.tsum_prod', tsum_eq_single y fun y' ne => by simp [ne.symm], ← ENNReal.tsum_mul_left]
      exact tsum_congr fun s => (if_pos rfl).trans (h y s)
    rw [pair_apply, first, PMF.normalize_apply, h, mul_assoc, mul_left_comm (∑' _, _), ENNReal.mul_inv_cancel (dn y) (up y), mul_one]
  · refine ratioLe_of_band (K := (∑' s, .ofReal (t y s) * G y s).toReal⁻¹) (inv_pos.2 (ENNReal.toReal_pos (dn y) (up y))) l0 (ht y) fun s => ?_
    rw [PMF.normalize_apply, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos (dn y) (up y)), ENNReal.ofReal_toReal (up y)]
    ring

variable (m : ℕ) (e : κ → ι) (V : ι → ℝ)
/-- Offsets and residues, beside the hidden value. -/
def closing (n : ι → ℤ) (x : (κ → ℤ) × ℤ) : ((ι → ℤ) × (κ → ℤ)) × ℤ := ((fun k => n k - 32 * x.2, x.1), x.2)
/-- One coefficient of a true deal, and of the reduction with the copies `p`. -/
def oneTrue : PMF (((ι → ℤ) × (κ → ℤ)) × ℤ) := (pi fun x => gauss √(V x)).bind fun n => (residues m fun i => n (e i)).map (closing n)
def oneMade (p : PMF (ι → ℤ)) : PMF (((ι → ℤ) × (κ → ℤ)) × ℤ) := p.bind fun n => (drawn m fun i => n (e i)).map (closing n)
variable {m e V}
theorem oneTrue_apply (o : ι → ℤ) (r : κ → ℤ) (s : ℤ) : oneTrue m e V ((o, r), s) =
    (∏ x, gauss √(V x) 0 (o x + 32 * s)) * residues m (fun i => o (e i) + 32 * s) (r, s) := by
  have key (n : ι → ℤ) (x : (κ → ℤ) × ℤ) : ((o, r), s) = closing n x ↔ n = (fun k => o k + 32 * s) ∧ x = (r, s) :=
    ⟨fun c => by cases c; exact ⟨funext fun k => by ring, rfl⟩, fun ⟨a, b⟩ => by subst a b; simp [closing]⟩
  rw [oneTrue, PMF.bind_apply, tsum_eq_single (fun k => o k + 32 * s) fun n ne => by simp [PMF.map_apply, key, ne], PMF.map_apply,
    tsum_eq_single (r, s) fun x ne => by simp [key, ne], if_pos ((key ..).2 ⟨rfl, rfl⟩), pi_apply]
theorem square {v : ℝ} (hV : ∀ x, 0 < V x) (v0 : 0 < v) (inv : ∑ x, 1024 / V x = v⁻¹) (o : ι → ℤ) (s : ℤ) {c : ℝ} (hc : c = -v * ∑ x, 32 * o x / V x) :
    ∏ x, rho √(V x) ((o x + 32 * s : ℤ) - 0) = exp (c ^ 2 / (2 * v) - ∑ x, o x ^ 2 / (2 * V x)) * rho √v (s - c) := by
  simp only [rho, ← exp_sum, ← exp_add, sq_sqrt (hV _).le, sq_sqrt v0.le]
  congr 1
  have one (x) : -((o x + 32 * s : ℤ) - 0 : ℝ) ^ 2 / (2 * V x) = -(o x ^ 2 / (2 * V x)) - s * (32 * o x / V x) - s ^ 2 / 2 * (1024 / V x) := by
    have := (hV x).ne'; push_cast; field_simp; ring
  simp only [one, sum_sub_distrib, sum_neg_distrib, ← mul_sum, inv, hc]
  generalize ∑ x, 32 * (o x : ℝ) / V x = A
  generalize ∑ x, (o x : ℝ) ^ 2 / (2 * V x) = B
  field_simp; ring
theorem regroup {R T k t f E θ r : ℝ} (I : ℝ≥0∞) (T0 : 0 < T) (θ0 : 0 < θ) (k0 : 0 ≤ k) (t0 : 0 ≤ t) (f0 : 0 ≤ f) (E0 : 0 ≤ E) (r0 : 0 ≤ r) (h : R = E * r) :
    .ofReal (R / T) * (I * .ofReal (k * t * f)) = I * .ofReal (k * f * (E * θ / T)) * (.ofReal t * .ofReal (r / θ)) := by
  rw [mul_left_comm, mul_assoc I, h, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul t0, ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  field_simp
/-- **The hidden value given the known ones.** -/
theorem one_hides [Nonempty ι] (hm : 0 < m) (card : Fintype.card κ = m) (hV : ∀ x, 0 < V x) {v : ℝ} (hv : v = (∑ x, 1024 / V x)⁻¹) :
    ∃ p : (ι → ℤ) × (κ → ℤ) → PMF ℤ, oneTrue m e V = (((oneTrue m e V).map Prod.fst).bind fun y => (p y).map (y, ·)) ∧ ∀ y,
      RatioLe (.ofReal (band ^ (m - 1))) (p y) (gauss √v (-v * ∑ x, 32 * y.1 x / V x)) ∧ RatioLe (.ofReal (band ^ (m - 1))) (gauss √v (-v * ∑ x, 32 * y.1 x / V x)) (p y) := by
  choose t ht e' using fun (y : (ι → ℤ) × (κ → ℤ)) (s : ℤ) => residues_apply hm card (fun i => y.1 (e i) + 32 * s) y.2 s
  have p0 : 0 < ∑ x, 1024 / V x := sum_pos (fun x _ => div_pos (by norm_num) (hV x)) univ_nonempty
  have v0 : 0 < v := hv ▸ inv_pos.2 p0
  have k0 : 0 ≤ scaleOf m := le_trans (by have := one_add_delta_pos 2; positivity) (scaleOf_mem hm).1
  obtain ⟨c, hc⟩ : ∃ c : (ι → ℤ) → ℝ, ∀ o, c o = -v * ∑ x, 32 * o x / V x := ⟨_, fun _ => rfl⟩
  simp only [← hc, band, div_pow]
  have l0 : 0 < (1 - delta 2) ^ (m - 1) := pow_pos (one_sub_delta_pos one_le_two) _
  refine condition (J := oneTrue m e V) (G := fun y => gauss √v (c y.1)) (t := t) (g := fun y : (ι → ℤ) × (κ → ℤ) => ind (Boxed m y.2) * .ofReal (scaleOf m ^ m *
    phi1 √(8 * m) (-((32 * m : ℝ)⁻¹ * (∑ i, (y.1 (e i) - y.2 i) : ℤ))) * (exp (c y.1 ^ 2 / (2 * v) - ∑ x, y.1 x ^ 2 / (2 * V x)) * theta √v (c y.1) / ∏ x, theta √(V x) 0)))
    l0 ht fun y s => ?_
  have shift : (s : ℝ) - (32 * m : ℝ)⁻¹ * (∑ i, (y.1 (e i) + 32 * s - y.2 i) : ℤ) = -((32 * m : ℝ)⁻¹ * (∑ i, (y.1 (e i) - y.2 i) : ℤ)) := by
    have : (m : ℝ) ≠ 0 := by positivity
    simp only [add_sub_right_comm, sum_add_distrib, sum_const, card_univ, card, nsmul_eq_mul]; push_cast; field_simp; ring
  have all : ∏ x, gauss √(V x) 0 (y.1 x + 32 * s) = .ofReal ((∏ x, rho √(V x) ((y.1 x + 32 * s : ℤ) - 0)) / ∏ x, theta √(V x) 0) := by
    rw [← prod_div_distrib, ENNReal.ofReal_prod_of_nonneg fun x _ => div_nonneg (rho_pos ..).le (theta_nonneg ..)]
    exact prod_congr rfl fun x _ => gauss_apply (sqrt_pos.2 (hV x)).ne' ..
  refine (oneTrue_apply y.1 y.2 s).trans ?_
  rw [e' y s, shift, all, gauss_apply (sqrt_pos.2 v0).ne' (c y.1)]
  exact regroup _ (prod_pos fun x _ => theta_pos (sqrt_pos.2 (hV x)) 0) (theta_pos (sqrt_pos.2 v0) _) (pow_nonneg k0 _)
    (l0.trans_le (ht y s).1).le (phi1_pos (by positivity) _).le (exp_pos _).le (rho_pos ..).le
    (square hV v0 (by rw [hv, inv_inv]) y.1 s (hc _))

/-! ## The reduction -/
variable (V) (s b : ℝ)
/-- The rounded copies around the sample `y`. -/
def rounds (y : ℝ) : PMF (ι → ℤ) :=
  mix ((gaussianReal 0 b.toNNReal).prod (Measure.pi fun x => gaussianReal 0 ((V x - 4) / 1024).toNNReal)) fun z =>
    indep fun x => gauss 2 (32 * (y + z.1 + z.2 x - s * ∑ l, z.2 l / ((V l - 4) / 1024)))
theorem measurable_all (n : ι → ℤ) : Measurable fun z : ι → ℝ => ∏ x, gauss 2 (32 * z x) (n x) :=
  Finset.measurable_prod _ fun x _ => (measurable_round _).comp (measurable_pi_apply x)
theorem measurable_out (n : ι → ℤ) : Measurable fun z : ℝ × ℝ × (ι → ℝ) => ∏ x, gauss 2 (32 * spreadOut (fun l => (V l - 4) / 1024) s z x) (n x) :=
  (measurable_all n).comp (spreadOut ..).continuous.measurable
theorem rounds_apply (y : ℝ) (n : ι → ℤ) : rounds V s b y n = ∫⁻ z, ∏ x, gauss 2 (32 * spreadOut (fun l => (V l - 4) / 1024) s (y, z) x) (n x)
    ∂(gaussianReal 0 b.toNNReal).prod (Measure.pi fun x => gaussianReal 0 ((V x - 4) / 1024).toNNReal) := by
  have e (n : ι → ℤ) : (fun z : ℝ × (ι → ℝ) => (indep fun x => gauss 2 (32 * (y + z.1 + z.2 x - s * ∑ l, z.2 l / ((V l - 4) / 1024)))) n) =
      (fun z => ∏ x, gauss 2 (32 * spreadOut (fun l => (V l - 4) / 1024) s z x) (n x)) ∘ Prod.mk y := funext fun z => indep_apply ..
  rw [rounds, mix_apply _ fun n => e n ▸ (measurable_out V s n).comp measurable_prodMk_left, e]; rfl
theorem measurable_rounds (n : ι → ℤ) : Measurable (rounds V s b · n) := by
  simp only [rounds_apply]; exact (measurable_out V s n).lintegral_prod_right'
theorem rounds_add (y : ℝ) (t : ℤ) (n : ι → ℤ) : rounds V s b (y + t) n = rounds V s b y fun x => n x - 32 * t := by
  simp only [rounds_apply]
  refine lintegral_congr fun z => prod_congr rfl fun x _ => Eq.trans (congrArg (gauss 2 · _) ?_) (gauss_add_int two_ne_zero _ (32 * t) _)
  simp only [spreadOut_apply]; push_cast; ring
variable {V s b}
/-- **The rounded copies lie near true ones.** -/
theorem rounds_near {a : ℝ} (hV : ∀ x, 4 < V x) (ha : 0 ≤ a) (hb : 0 ≤ b) (sum : a + b = s) (one : s * ∑ x, 1024 / (V x - 4) = 1) :
    let p := mix (gaussianReal 0 a.toNNReal) (rounds V s b)
    RatioLe (.ofReal (band ^ Fintype.card ι)) (pi fun x => gauss √(V x)) p ∧ RatioLe (.ofReal (band ^ Fintype.card ι)) p (pi fun x => gauss √(V x)) := by
  intro p
  have mass (n : ι → ℤ) : p n = ∏ x, ∫⁻ y, gauss 2 (32 * y) (n x) ∂gaussianReal 0 ((V x - 4) / 1024).toNNReal := by
    rw [← lintegral_all _ fun x => measurable_round (n x), ← map_spreadOut (fun x => by linarith [hV x]) ha hb sum (by simpa only [one_div_div] using one),
      lintegral_map (measurable_all n) (spreadOut ..).continuous.measurable, lintegral_prod _ (measurable_out V s n).aemeasurable, mix_apply _ (measurable_rounds V s b)]
    simp only [rounds_apply]
  rw [ENNReal.ofReal_pow (zero_le_one.trans one_le_band), ← card_univ, ← prod_const]
  refine ⟨fun n => ?_, fun n => ?_⟩ <;> rw [mass, pi_apply, ← prod_mul_distrib] <;> refine prod_le_prod' fun x _ => ?_
  exacts [(rounded_near (hV x) _).1, (rounded_near (hV x) _).2]
theorem one_near (hm : 0 < m) (card : Fintype.card κ = m) {p : PMF (ι → ℤ)} {k : ℝ≥0∞} (h : RatioLe k (pi fun x => gauss √(V x)) p ∧ RatioLe k p (pi fun x => gauss √(V x))) :
    RatioLe (k * .ofReal (band ^ m)) (oneTrue m e V) (oneMade m e p) ∧ RatioLe (k * .ofReal (band ^ m)) (oneMade m e p) (oneTrue m e V) :=
  ⟨h.1.bind fun _ _ => (residues_near hm card _).1.map _, h.2.bind fun _ _ => (residues_near hm card _).2.map _⟩

end Glaze.Game.Joined.Groups
