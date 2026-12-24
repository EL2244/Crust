import Sylvanite.Spec.Lemmas.Math.Privacy.Close
import Sylvanite.Spec.Lemmas.Math.Sampler.BasicMore
import Sylvanite.Spec.Math.Nizk.Defs
import Sylvanite.Spec.Lemmas.Eqns.Math.Nizk.Defs
/-!
Probability bounds for PMFs: union and Markov bounds, uniform counting, coordinates of uniform functions, and bounds
for nonzero linear forms and polynomial roots.
-/
open ENNReal
namespace Sylvanite.Nizk
open Privacy

variable {α β : Type}

theorem Pr_mono' (p : PMF α) {E F : α → Prop} (h : ∀ a, E a → F a) : Pr p E ≤ Pr p F :=
  Pr_mono p fun a _ => h a

theorem Pr_congr (p : PMF α) {E F : α → Prop} (h : ∀ a, E a ↔ F a) : Pr p E = Pr p F :=
  congrArg _ (funext fun a => propext (h a))

theorem Pr_eq_zero (p : PMF α) {E : α → Prop} (h : ∀ a, ¬ E a) : Pr p E = 0 := by
  rw [Pr_congr p (F := fun _ => False) (by simpa using h), Pr_false]

/-- Union bound over a finite set. -/
theorem Pr_exists_mem_le {ι : Type*} (p : PMF α) (s : Finset ι) (E : ι → α → Prop) :
    Pr p (fun a => ∃ i ∈ s, E i a) ≤ ∑ i ∈ s, Pr p (E i) := by
  have h : {a | ∃ i ∈ s, E i a} = ⋃ i ∈ s, {a | E i a} := by ext; simp
  rw [Pr, h]
  exact MeasureTheory.measure_biUnion_finset_le s _

theorem Pr_exists_mem_le_card {ι : Type*} (p : PMF α) (s : Finset ι) (E : ι → α → Prop)
    {ε : ℝ≥0∞} (h : ∀ i ∈ s, Pr p (E i) ≤ ε) : Pr p (fun a => ∃ i ∈ s, E i a) ≤ s.card * ε :=
  (Pr_exists_mem_le p s E).trans (by simpa using Finset.sum_le_card_nsmul s _ ε h)

open Classical in
/-- Markov's inequality for the number of events that occur. -/
theorem Pr_markov {ι : Type*} (p : PMF α) (s : Finset ι) (E : ι → α → Prop) (B : α → Prop) (c : ℕ)
    (h : ∀ a, B a → c ≤ (s.filter fun i => E i a).card) :
    c * Pr p B ≤ ∑ i ∈ s, Pr p (E i) := by
  simp only [Pr_eq_tsum]
  rw [← ENNReal.tsum_mul_left, ← Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
  refine ENNReal.tsum_le_tsum fun a => ?_
  split_ifs with hB
  · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    gcongr
    exact_mod_cast h a hB
  · simp

variable [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]

open Classical in
/-- Counting form. -/
theorem Pr_U (E : α → Prop) :
    Pr (U α) E = ((Finset.univ.filter E).card : ℝ≥0∞) / Fintype.card α := by
  rw [Pr, PMF.toOuterMeasure_uniformOfFintype_apply, Fintype.card_subtype]
  congr!

theorem Pr_U_le_of_card (E : α → Prop) (s : Finset α) (h : ∀ a, E a → a ∈ s) :
    Pr (U α) E ≤ (s.card : ℝ≥0∞) / Fintype.card α := by
  classical
  rw [Pr_U]
  gcongr
  intro a ha
  exact h a (by simpa using ha)

theorem Pr_U_eq (a : α) : Pr (U α) (· = a) = (Fintype.card α : ℝ≥0∞)⁻¹ := by
  classical
  rw [Pr_eq_tsum, tsum_eq_single a (by intro b hb; simp [hb])]
  simp

/-- An event with at most one outcome. -/
theorem Pr_U_le_inv (E : α → Prop) (h : ∀ a b, E a → E b → a = b) :
    Pr (U α) E ≤ (Fintype.card α : ℝ≥0∞)⁻¹ := by
  by_cases he : ∃ a, E a
  · obtain ⟨a, ha⟩ := he
    exact (Pr_mono' _ fun b hb => h b a hb ha).trans (Pr_U_eq a).le
  · rw [Pr_eq_zero _ (by simpa using he)]; exact zero_le

section Pi
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Resampling one coordinate of a uniform function leaves it uniform. -/
theorem U_update (i : ι) :
    (U (ι → α)).bind (fun g => (U α).map (Function.update g i)) = U (ι → α) := by
  classical
  let e : (ι → α) × α ≃ (ι → α) × α :=
    { toFun := fun x => (Function.update x.1 i x.2, x.1 i)
      invFun := fun x => (Function.update x.1 i x.2, x.1 i)
      left_inv := fun x => by simp
      right_inv := fun x => by simp }
  have h1 : (U ((ι → α) × α)).map Prod.fst = U (ι → α) := by
    unfold U
    rw [← uniform_map_snd (α := α) (β := ι → α), ← uniform_map_equiv (Equiv.prodComm (ι → α) α), PMF.map_comp]
    rfl
  conv_rhs => rw [← h1, U, ← uniform_map_equiv e, PMF.map_comp, uniform_prod, PMF.map_bind]
  simp only [PMF.map_comp]
  rfl

theorem Pr_U_update (i : ι) (E : (ι → α) → Prop) :
    Pr (U (ι → α)) E = ∑' g, U (ι → α) g * Pr (U α) fun a => E (Function.update g i a) := by
  conv_lhs => rw [← U_update i, Pr_bind]
  simp only [Pr_map]

/-- A bound that holds over coordinate `i` whatever the others are. -/
theorem Pr_U_pi_le (i : ι) {E : (ι → α) → Prop} {ε : ℝ≥0∞}
    (h : ∀ g, Pr (U α) (fun a => E (Function.update g i a)) ≤ ε) : Pr (U (ι → α)) E ≤ ε := by
  rw [← U_update i]
  exact Pr_bind_le _ _ _ fun g _ => by rw [Pr_map]; exact h g

theorem Pr_U_coord (i : ι) (E : α → Prop) : Pr (U (ι → α)) (fun g => E (g i)) = Pr (U α) E := by
  rw [Pr_U_update i]
  simp only [Function.update_self]
  rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-- Independent coordinates. -/
theorem Pr_U_forall (E : ι → α → Prop) :
    Pr (U (ι → α)) (fun g => ∀ i, E i (g i)) = ∏ i, Pr (U α) (E i) := by
  classical
  simp only [Pr_U]
  have : (Finset.univ.filter fun g : ι → α => ∀ i, E i (g i)) =
      Fintype.piFinset fun i => Finset.univ.filter (E i) := by ext; simp
  have h0 : (Fintype.card α : ℝ≥0∞) ≠ 0 := by simp
  simp only [div_eq_mul_inv, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  rw [Fintype.card_fun, Nat.cast_pow, ENNReal.inv_pow]
  congr 1
  rw [← Nat.cast_prod, ← Fintype.card_piFinset, ← this]
  congr!

theorem Pr_U_forall_le {E : ι → α → Prop} {ε : ℝ≥0∞} (h : ∀ i, Pr (U α) (E i) ≤ ε) :
    Pr (U (ι → α)) (fun g => ∀ i, E i (g i)) ≤ ε ^ Fintype.card ι := by
  rw [Pr_U_forall]
  exact Finset.prod_le_pow_card _ _ _ fun i _ => h i

/-- A nonzero linear form takes a given value with probability at most `1 / |K|`. -/
theorem Pr_U_linear {K : Type} [Field K] [Fintype K] {v : ι → K} (hv : v ≠ 0) (t : K) :
    Pr (U (ι → K)) (fun γ => ∑ i, γ i * v i = t) ≤ (Fintype.card K : ℝ≥0∞)⁻¹ := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hv
  refine Pr_U_pi_le i fun g => Pr_U_le_inv _ fun a b ha hb => ?_
  have key : ∀ a, ∑ j, Function.update g i a j * v j = a * v i + ∑ j ∈ Finset.univ.erase i, g j * v j := by
    intro a
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self]
    congr 1
    exact Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [key] at ha hb
  exact mul_right_cancel₀ hi (add_right_cancel (ha.trans hb.symm))
end Pi

/-- A nonzero polynomial of degree at most `n` vanishes with probability at most `n / |K|`. -/
theorem Pr_U_root {K : Type} [Field K] [Fintype K] {p : Polynomial K} (hp : p ≠ 0) {n : ℕ}
    (hn : p.natDegree ≤ n) : Pr (U K) (fun r => p.eval r = 0) ≤ (n : ℝ≥0∞) / Fintype.card K := by
  classical
  refine (Pr_U_le_of_card _ p.roots.toFinset fun a ha => by simp [hp, ha]).trans ?_
  gcongr
  exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' p).trans hn)

omit [Nonempty β] in
theorem SubUnif.pr_le [Nonempty β] {f : α → Option β} (h : SubUnif f) (p : β → Prop) :
    Pr (U α) (fun x => ∃ c, f x = some c ∧ p c) ≤ Pr (U β) p := by
  classical
  refine (Pr_mono' _ (F := fun x => ∃ c ∈ Finset.univ.filter p, f x = some c) ?_).trans
    ((Pr_exists_mem_le_card _ _ _ fun c _ => h c).trans ?_)
  · rintro x ⟨c, h1, h2⟩; exact ⟨c, by simpa using h2, h1⟩
  · rw [Pr_U, div_eq_mul_inv]

end Sylvanite.Nizk
