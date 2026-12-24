import Quantum.Lift.Statement.Degree
import Quantum.Lift.Proof.Weights
import Quantum.Lift.Proof.Mixture
import Quantum.Proof.IndependentClosed
import Quantum.Proof.RangeTop
import Quantum.Lift.Proof.Growth
/-! # The three rules by degree -/
noncomputable section
namespace Quantum.Weights
open Classical Common Range Finset Polynomial MeasureTheory
open scoped ENNReal
variable {Z α : Type} {V : Z → Type} [∀ z, Fintype (V z)]

/-- The masses as real weights on a finite set of points. -/
abbrev weights (F : Finset Z) (ν : (z : Z) → PMF (V z)) (z : F) (v : V z) : ℝ := (ν z v).toReal
theorem sum_mass {β : Type} [Fintype β] (p : PMF β) : ∑ v, (p v).toReal = 1 := by
  rw [← ENNReal.toReal_sum fun v _ => p.apply_ne_top v, ← tsum_fintype (L := .unconditional _), p.tsum_coe]; rfl
theorem lazy_weights (ν : (z : Z) → PMF (V z)) (F : Finset Z) (p : Prog Z V α) (φ : α → ℝ≥0∞)
    (G : ((z : F) → V z) → ℝ≥0∞) (fin : ∀ u, G u ≠ ⊤) (h : ∀ g, ∑' a, fixed g p a * φ a = G fun z => g z) :
    (∑' a, lazy ν p (fun _ => none) a * φ a).toReal = ex (weights F ν) fun u => (G u).toReal := by
  let : ∀ z, MeasurableSpace (V z) := fun _ => ⊤
  have : ∀ z, DiscreteMeasurableSpace (V z) := fun _ => ⟨fun _ => trivial⟩
  have e := lazy_eq_integral ν p φ fun _ => none
  have m : Measurable G := .of_discrete
  simp only [Common.avg, show ∀ g : (z : Z) → V z, cover (fun _ => none) g = g from fun _ => rfl, h] at e
  rw [e, show (fun g : (z : Z) → V z => G fun z => g z) = fun g => G (F.restrict g) from rfl,
    ← lintegral_map m (measurable_restrict F), whole, Measure.infinitePi_map_restrict, lintegral_fintype,
    ENNReal.toReal_sum fun u _ => ENNReal.mul_ne_top (fin u) (measure_ne_top _ _)]
  refine sum_congr (by congr!) fun u _ => ?_
  rw [ENNReal.toReal_mul, mul_comm, ← Set.univ_pi_singleton, Measure.pi_pi, ENNReal.toReal_prod]
  simp only [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
/-- Up to η, the chance under any distributions is the mean of one function of low degree. -/
theorem summary [∀ z, Nonempty (V z)] (A : Attacker Unit Z V Prop) {j q d h : ℕ} (c : A.Caps (fun _ => true) j q d h) (η : ℝ)
    (hη : 0 < η) : ∃ (F : Finset Z) (P : ((z : F) → V z) → ℝ), (∀ u, P u ∈ Set.Icc (0 : ℝ) 1) ∧ Deg (2 * j * q + h) P ∧
      ∀ ν, ex (weights F ν) P ≤ (Env.random ν).Pr (A.shadow ()) ∧ (Env.random ν).Pr (A.shadow ()) ≤ ex (weights F ν) P + η := by
  obtain ⟨t', F, hW, hcaps, -, hm⟩ := finitePart Z Prop V A.S (A.tree ()) (fun _ => Set.univ) (.ofReal η) A.start
    (fun _ => Set.toFinite _) (ENNReal.ofReal_pos.2 hη) ⟨_, _, q, d, h, c.2 (), fun f hf => plain_noDraw hf⟩
  let g (u : (z : F) → V z) (z : Z) : V z := if h : z ∈ F then u ⟨z, h⟩ else Classical.arbitrary _
  let G (u : (z : F) → V z) : ℝ≥0∞ := mean (table (g u)) (t'.shadow A.start) () fun y => Wise.pt (some True) y.1
  have le (u) : G u ≤ 1 := mean_le_one _ _ _ _ fun y => Wise.pt_le _ _
  have hw' := within_shadow hW A.start
  refine ⟨F, fun u => (G u).toReal, fun u => ⟨ENNReal.toReal_nonneg, ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using le u)⟩,
    Range.degree formed Z F (Option Prop) V (fun z => V z) A.S t' F _ j q d h g A.start (· = some True)
      (fun z hz => ⟨⟨z, hz⟩, fun u u' e => by simp only [g, dif_pos hz, e]⟩) hW (hcaps _ _ _ _ _ (c.2 ())) c.1, fun ν => ?_⟩
  have l := hm _ (Range.lazyHost ν fun z => (call z : Prog Z V (V z))) (fun _ => none) (fun y => Wise.pt True y.1) fun _ _ _ _ => trivial
  have cut {σ : Type} : (fun y : Option Prop × σ => y.1.elim 0 fun x => Wise.pt True (x, y.2).1) = fun y => Wise.pt (some True) y.1 := by
    funext y; rcases y with ⟨_ | x, _⟩ <;> simp [Wise.pt]
  simp only [cut, Wise.mean_lazy] at l
  rw [← lazy_weights ν F (t'.shadow A.start) (Wise.pt (some True)) G (fun u => ne_top_of_le_ne_top ENNReal.one_ne_top (le u))
    fun v => by
      rw [← Wise.mean_table v _ (Wise.pt (some True)), mean,
        table_congr (g' := g fun c => v c) (fun z hz => (dif_pos hz : g (fun c => v c) z = _).symm) hw']
      rfl, Env.Pr, Lifting.law_random, ← Wise.tsum_point _ True]
  exact toReal_near hη.le (by rw [Wise.tsum_point]; exact PMF.coe_le_one _ _) ⟨l.1, l.2 fun y => Wise.pt_le _ _⟩
theorem close {a b a' b' e η : ℝ} (h : a' ≤ a ∧ a ≤ a' + η) (h' : b' ≤ b ∧ b ≤ b' + η) (u : |a' - b'| ≤ e) : |a - b| ≤ e + η :=
  abs_le.2 ⟨by linarith [(abs_le.1 u).1, h.1, h'.2], by linarith [(abs_le.1 u).2, h.2, h'.1]⟩
/-- The line from ν through ν', where the step s reaches ν'. -/
theorem line (F : Finset Z) (ν ν' : (z : Z) → PMF (V z)) {D : ℕ} {P : ((z : F) → V z) → ℝ} (hP : Deg D P)
    (h1 : ∀ u, P u ∈ Set.Icc (0 : ℝ) 1) {s : ℝ} (hs : s ≠ 0) :
    ∃ p : ℝ[X], p.natDegree ≤ D ∧ p.eval 0 = ex (weights F ν) P ∧ p.eval s = ex (weights F ν') P ∧
      ∀ t, (∀ z v, 0 ≤ (ν z v).toReal + t * (((ν' z v).toReal - (ν z v).toReal) / s)) → p.eval t ∈ Set.Icc (0 : ℝ) 1 := by
  have : ∀ z : F, Nonempty (V z) := fun z => ⟨(ν z).support_nonempty.some⟩
  have zero (z : F) : ∑ v, ((ν' z v).toReal - (ν z v).toReal) / s = 0 := by
    rw [← sum_div, sum_sub_distrib, sum_mass, sum_mass]; simp
  obtain ⟨p, deg, e⟩ := ex_poly hP (weights F ν) _ (fun z => sum_mass _) zero
  refine ⟨p, deg, by simp [e], ?_, fun t ht => ?_⟩
  · rw [e]; congr; funext z v; field_simp; simp
  · rw [e]; exact ex_mem (fun z : F => by rw [sum_add_distrib, ← mul_sum, sum_mass, zero]; simp) (fun (z : F) v => ht z v) h1
theorem tilted : Tilted := by
  intro Z V _ A j q d h c ν ν' δ hδ near
  have : ∀ z, Nonempty (V z) := fun z => ⟨(ν z).support_nonempty.some⟩
  refine le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨F, P, h1, deg, law⟩ := summary A c η hη
  refine close (law ν') (law ν) ?_
  have unit := ex_mem (fun z => sum_mass _) (fun _ _ => ENNReal.toReal_nonneg) h1 (w := weights F ν)
  rcases hδ.eq_or_lt with rfl | pos
  · have : weights F ν' = weights F ν := funext₂ fun z v => by simpa [sub_eq_zero] using near z v
    simp [this]
  obtain ⟨p, dp, e0, e1, mem⟩ := line F ν ν' deg h1 pos.ne'
  have all (t : ℝ) (ht : |t| ≤ 1) : p.eval t ∈ Set.Icc (0 : ℝ) 1 := mem t fun z v => by
    have : |t * (((ν' z v).toReal - (ν z v).toReal) / δ)| ≤ (ν z v).toReal := by
      rw [abs_mul, abs_div, abs_of_pos pos]
      exact (mul_le_of_le_one_left (by positivity) ht).trans ((div_le_iff₀' pos).2 (near z v))
    linarith [(abs_le.1 this).1]
  rw [← e0, ← e1]
  by_cases big : δ ≤ 1
  · simpa [abs_of_pos pos] using Growth.middle p _ dp all δ (by rwa [abs_of_pos pos])
  · rcases Nat.eq_zero_or_pos (2 * j * q + h) with z | z
    · rw [z] at dp; rw [eq_C_of_natDegree_le_zero dp]; simp; positivity
    · have u' := ex_mem (fun z => sum_mass _) (fun _ _ => ENNReal.toReal_nonneg) h1 (w := weights F ν')
      have : (1 : ℝ) ≤ 2 * j * q + h := by exact_mod_cast z
      rw [e0, e1]
      exact abs_le.2 ⟨by nlinarith [u'.1, unit.2], by nlinarith [u'.2, unit.1]⟩
theorem mixed : Mixed := by
  intro Z V _ A j q d h c ν ν' ε hε near
  have : ∀ z, Nonempty (V z) := fun z => ⟨(ν z).support_nonempty.some⟩
  refine le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨F, P, h1, deg, law⟩ := summary A c η hη
  refine close (law ν') (law ν) ?_
  have unit := ex_mem (fun z => sum_mass _) (fun _ _ => ENNReal.toReal_nonneg) h1 (w := weights F ν)
  rcases hε.eq_or_lt with rfl | pos
  · have : weights F ν' = weights F ν := funext₂ fun z v =>
      ((sum_eq_sum_iff_of_le fun v _ => by simpa using near z v).1 ((sum_mass (ν z)).trans (sum_mass (ν' z)).symm) v (mem_univ v)).symm
    simp [this]
  obtain ⟨p, dp, e0, e1, mem⟩ := line F ν ν' deg h1 pos.ne'
  let p' := p.comp (C (1 / 2) - C (1 / 2) * Polynomial.X)
  have at' (t : ℝ) : p'.eval t = p.eval ((1 - t) / 2) := by simp [p', eval_comp]; ring_nf
  have dp' : p'.natDegree ≤ 2 * j * q + h := natDegree_comp_le.trans
    ((Nat.mul_le_mul dp (by compute_degree : (C (1 / 2 : ℝ) - C (1 / 2) * Polynomial.X).natDegree ≤ 1)).trans (mul_one _).le)
  have all (t : ℝ) (ht : |t| ≤ 1) : p'.eval t ∈ Set.Icc (0 : ℝ) 1 := at' t ▸ mem _ fun z v => by
    have a : -(ν z v).toReal ≤ ((ν' z v).toReal - (ν z v).toReal) / ε := by rw [le_div_iff₀ pos]; linarith [near z v]
    have b := ENNReal.toReal_nonneg (a := ν z v)
    nlinarith [(abs_le.1 ht).1, (abs_le.1 ht).2]
  by_cases big : ε ≤ 1
  · have := Growth.edge p' _ dp' all (1 - 2 * ε) (abs_le.2 ⟨by linarith, by linarith⟩)
    rw [at', at', show (1 - (1 - 2 * ε)) / 2 = ε by ring, sub_self, zero_div, e0, e1, show 1 - 2 * ε - 1 = -(2 * ε) by ring,
      abs_neg, abs_of_pos (by positivity : 0 < 2 * ε)] at this
    refine this.trans_eq ?_
    push_cast; ring
  · rcases Nat.eq_zero_or_pos (2 * j * q + h) with z | z
    · rw [z] at dp; rw [← e0, ← e1, eq_C_of_natDegree_le_zero dp]; simp; positivity
    · have u' := ex_mem (fun z => sum_mass _) (fun _ _ => ENNReal.toReal_nonneg) h1 (w := weights F ν')
      have : (1 : ℝ) ≤ 2 * j * q + h := by exact_mod_cast z
      have : (1 : ℝ) ≤ (2 * j * q + h) ^ 2 := one_le_pow₀ this
      exact abs_le.2 ⟨by nlinarith [u'.1, unit.2], by nlinarith [u'.2, unit.1]⟩
theorem permuted : Permuted := by
  intro Z V _ A j q d h c Y _ _ e ν const
  have : ∀ z, Nonempty (V z) := fun z => ⟨(ν z (Classical.arbitrary Y)).support_nonempty.some⟩
  refine le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨F, P, h1, deg, law⟩ := summary A c η hη
  let m (z : F) : Y := Function.invFun e z
  let w (z : F) (y : Y) (v : V z) : ℝ := (ν z y v).toReal
  have fp := fun_perm polyBound kernelPoly (P := fun L => ex (fun z => w z (L (m z))) P)
    (fun L => ex_mem (fun z => sum_mass _) (fun _ _ => ENNReal.toReal_nonneg) h1) (ex_deg deg m w fun z y => sum_mass _)
  rw [avg_labels m w fun y => ⟨if hy : e y ∈ F then some ⟨e y, hy⟩ else none, fun z hz ne y₁ y₂ => ?_⟩] at fp
  · have mixedw : (fun (z : F) v => Range.avg fun y => w z y v) = weights F fun z => (unif Y).bind (ν z) := by
      funext z v
      rw [← Wise.sum_unif, weights, PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum fun y _ =>
        ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
      simp only [ENNReal.toReal_mul, w]
    rw [mixedw] at fp
    push_cast at fp
    refine close (law _) ⟨avg_mono fun π => (law fun z => ν z (π (Function.invFun e z))).1, ?_⟩ fp
    rw [← avg_const (A := Equiv.Perm Y) η, ← avg_add]
    exact avg_mono fun π => (law fun z => ν z (π (Function.invFun e z))).2
  · have : (z : Z) ∉ Set.range e := by
      rintro ⟨y', hy'⟩
      have : y' = y := by rw [← hz]; simp only [m, ← hy', Function.leftInverse_invFun e.injective y']
      subst this
      exact ne (by rw [dif_pos (hy' ▸ z.2)]; exact congrArg some (Subtype.ext hy'.symm))
    simp only [w, const z this y₁ y₂]
end Quantum.Weights
