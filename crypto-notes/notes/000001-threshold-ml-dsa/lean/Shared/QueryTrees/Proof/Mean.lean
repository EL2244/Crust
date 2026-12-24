import Shared.QueryTrees.Proof.Alg
/-! # Lemmas on means, uniform draws and independent draws -/
open scoped ENNReal BigOperators Classical
namespace Shared.QueryTrees

section basic
variable {α β γ : Type}
theorem Ex_def (μ : PMF α) (f : α → ℝ≥0∞) : Ex μ f = ∑' x, μ x * f x := rfl
@[simp] theorem Ex_pure (a : α) (f : α → ℝ≥0∞) : Ex (PMF.pure a) f = f a := by
  rw [Ex]; simp only [PMF.pure_apply]
  rw [tsum_eq_single a (fun b hb => by simp [hb])]; simp
theorem Ex_bind (μ : PMF α) (k : α → PMF β) (f : β → ℝ≥0∞) : Ex (μ.bind k) f = Ex μ fun a => Ex (k a) f := by
  simp only [Ex, PMF.bind_apply]
  simp_rw [← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left, mul_assoc]
  exact ENNReal.tsum_comm
theorem Ex_map (μ : PMF α) (g : α → β) (f : β → ℝ≥0∞) : Ex (μ.map g) f = Ex μ fun a => f (g a) := by
  rw [← PMF.bind_pure_comp, Ex_bind]; simp
theorem Ex_mono (μ : PMF α) {f g : α → ℝ≥0∞} (h : ∀ x, f x ≤ g x) : Ex μ f ≤ Ex μ g :=
  ENNReal.tsum_le_tsum fun x => by gcongr; exact h x
theorem Ex_mono_supp (μ : PMF α) {f g : α → ℝ≥0∞} (h : ∀ x ∈ μ.support, f x ≤ g x) : Ex μ f ≤ Ex μ g := by
  refine ENNReal.tsum_le_tsum fun x => ?_
  by_cases hx : x ∈ μ.support
  · gcongr; exact h x hx
  · rw [PMF.mem_support_iff, not_not] at hx; simp [hx]
theorem Ex_congr_supp (μ : PMF α) {f g : α → ℝ≥0∞} (h : ∀ x ∈ μ.support, f x = g x) : Ex μ f = Ex μ g :=
  le_antisymm (Ex_mono_supp μ fun x hx => (h x hx).le) (Ex_mono_supp μ fun x hx => (h x hx).ge)
theorem Ex_add (μ : PMF α) (f g : α → ℝ≥0∞) : Ex μ (fun x => f x + g x) = Ex μ f + Ex μ g := by
  simp only [Ex, mul_add]; exact ENNReal.tsum_add
@[simp] theorem Ex_const (μ : PMF α) (c : ℝ≥0∞) : Ex μ (fun _ => c) = c := by
  simp only [Ex]; rw [ENNReal.tsum_mul_right, μ.tsum_coe, one_mul]
theorem Ex_const_mul (μ : PMF α) (c : ℝ≥0∞) (f : α → ℝ≥0∞) : Ex μ (fun x => c * f x) = c * Ex μ f := by
  simp only [Ex]; rw [← ENNReal.tsum_mul_left]; congr 1; funext x; ring
theorem Ex_mul_const (μ : PMF α) (c : ℝ≥0∞) (f : α → ℝ≥0∞) : Ex μ (fun x => f x * c) = Ex μ f * c := by
  simp only [Ex]; rw [← ENNReal.tsum_mul_right]; congr 1; funext x; ring
theorem Ex_finset_sum {ι : Type} (s : Finset ι) (μ : PMF α) (f : ι → α → ℝ≥0∞) :
    Ex μ (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, Ex μ (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp only [Finset.sum_insert ha]; rw [Ex_add, ih]
theorem Ex_comm (μ : PMF α) (ν : PMF β) (f : α → β → ℝ≥0∞) :
    Ex μ (fun a => Ex ν fun b => f a b) = Ex ν (fun b => Ex μ fun a => f a b) := by
  simp only [Ex]; simp_rw [← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]; congr 1; funext b; congr 1; funext a; ring
theorem Ex_le_const (μ : PMF α) {f : α → ℝ≥0∞} {c : ℝ≥0∞} (h : ∀ x, f x ≤ c) : Ex μ f ≤ c :=
  (Ex_mono μ h).trans (Ex_const μ c).le
theorem Ex_le_one (μ : PMF α) {f : α → ℝ≥0∞} (h : ∀ x, f x ≤ 1) : Ex μ f ≤ 1 := Ex_le_const μ h
theorem Ex_ne_top (μ : PMF α) {f : α → ℝ≥0∞} {c : ℝ≥0∞} (h : ∀ x, f x ≤ c) (hc : c ≠ ⊤) : Ex μ f ≠ ⊤ :=
  ne_top_of_le_ne_top hc (Ex_le_const μ h)
end basic

section ind
theorem ind_le_one (p : Prop) : ind p ≤ 1 := by unfold ind; split_ifs <;> simp
theorem ind_mono {p q : Prop} (h : p → q) : ind p ≤ ind q := by unfold ind; split_ifs <;> simp_all
theorem ind_or (p q : Prop) : ind (p ∨ q) ≤ ind p + ind q := by unfold ind; split_ifs <;> simp_all
theorem ind_and (p q : Prop) : ind (p ∧ q) = ind p * ind q := by unfold ind; split_ifs <;> simp_all
@[simp] theorem ind_true : ind True = 1 := by simp [ind]
@[simp] theorem ind_false : ind False = 0 := by simp [ind]
theorem ind_of {p : Prop} (h : p) : ind p = 1 := by simp [ind, h]
theorem ind_of_not {p : Prop} (h : ¬ p) : ind p = 0 := by simp [ind, h]
theorem ind_not (p : Prop) : ind (¬ p) = 1 - ind p := by unfold ind; split_ifs <;> simp_all
theorem absDiff_left (a b : ℝ≥0∞) : a ≤ b + absDiff a b := by
  unfold absDiff; exact le_add_tsub.trans (add_le_add le_rfl le_sup_left)
theorem absDiff_right (a b : ℝ≥0∞) : b ≤ a + absDiff a b := by
  unfold absDiff; exact le_add_tsub.trans (add_le_add le_rfl le_sup_right)
theorem absDiff_comm (a b : ℝ≥0∞) : absDiff a b = absDiff b a := by unfold absDiff; exact sup_comm _ _
end ind

section unif
variable {X Y : Type} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
theorem unif_apply (x : X) : unif X x = (Fintype.card X : ℝ≥0∞)⁻¹ := PMF.uniformOfFintype_apply x
theorem Ex_unif (f : X → ℝ≥0∞) : Ex (unif X) f = (∑ x, f x) / Fintype.card X := by
  rw [Ex, tsum_fintype]; simp only [unif_apply]; rw [← Finset.mul_sum, ENNReal.div_eq_inv_mul]
theorem Ex_unif_equiv (e : X ≃ Y) (f : Y → ℝ≥0∞) : Ex (unif X) (fun x => f (e x)) = Ex (unif Y) f := by
  rw [Ex_unif, Ex_unif, Fintype.card_congr e]; congr 1; exact e.sum_comp f
theorem Ex_unif_perm (e : X → X) (he : Function.Injective e) (f : X → ℝ≥0∞) :
    Ex (unif X) (fun x => f (e x)) = Ex (unif X) f :=
  Ex_unif_equiv (Equiv.ofBijective e (Finite.injective_iff_bijective.mp he)) f
theorem Ex_unif_prod (f : X × Y → ℝ≥0∞) :
    Ex (unif (X × Y)) f = Ex (unif X) fun x => Ex (unif Y) fun y => f (x, y) := by
  simp only [Ex_unif, Fintype.card_prod, Fintype.sum_prod_type, ENNReal.div_eq_inv_mul]
  rw [Nat.cast_mul, ENNReal.mul_inv (by simp) (by simp), ← Finset.mul_sum, mul_assoc, Finset.mul_sum]
end unif

section pi
variable {ι α : Type} [Fintype ι]
theorem indep_apply (p : ι → PMF α) (x : ι → α) : indep p x = ∏ i, p i (x i) := rfl
theorem indep_unif (X : Type) [Fintype X] [Nonempty X] : indep (fun _ : ι => unif X) = unif (ι → X) := by
  ext x; rw [indep_apply, unif_apply]; simp only [unif_apply, Finset.prod_const, Finset.card_univ, Fintype.card_fun]
  rw [Nat.cast_pow, ENNReal.inv_pow]
theorem Ex_indep_split (p : ι → PMF α) (P : ι → Prop) (f : (ι → α) → ℝ≥0∞) :
    Ex (indep p) f = Ex (indep fun i : {i // P i} => p i) fun a => Ex (indep fun i : {i // ¬ P i} => p i) fun b =>
      f fun i => if h : P i then a ⟨i, h⟩ else b ⟨i, h⟩ := by
  let e := Equiv.piEquivPiSubtypeProd P fun _ : ι => α
  simp only [Ex]
  rw [← e.symm.tsum_eq, ENNReal.tsum_prod']
  refine tsum_congr fun a => ?_
  rw [← ENNReal.tsum_mul_left]; refine tsum_congr fun b => ?_
  simp only [indep_apply, e, Equiv.piEquivPiSubtypeProd_symm_apply]
  rw [← Fintype.prod_subtype_mul_prod_subtype P (fun i => p i (if h : P i then a ⟨i, h⟩ else b ⟨i, h⟩)), mul_assoc]
  refine congrArg₂ _ (Finset.prod_congr rfl fun i _ => ?_) (congrArg₂ _ (Finset.prod_congr rfl fun i _ => ?_) rfl)
  · rw [dif_pos i.2]
  · rw [dif_neg i.2]
theorem Ex_indep_update [d : DecidableEq ι] (p : ι → PMF α) (i : ι) (f : (ι → α) → ℝ≥0∞) :
    Ex (indep p) f = Ex (p i) fun a => Ex (indep p) fun x => f (Function.update x i a) := by
  rw [Ex_indep_split p (· ≠ i)]
  conv_rhs => arg 2; ext a; rw [Ex_indep_split p (· ≠ i)]
  rw [Ex_comm (p i)]
  refine congrArg _ (funext fun c => ?_)
  have hu : ∀ {_ : Fintype {j // ¬ j ≠ i}} (g : ({j // ¬ j ≠ i} → α) → ℝ≥0∞), Ex (indep fun j : {j // ¬ j ≠ i} => p j) g =
      Ex (p i) fun a => g fun _ => a := by
    intro _ g
    have h0 : ∀ j : {j // ¬ j ≠ i}, j = ⟨i, by simp⟩ := fun j => Subtype.ext (by simpa using j.2)
    let e : ({j // ¬ j ≠ i} → α) ≃ α := ⟨fun x => x ⟨i, by simp⟩, fun a _ => a, fun x => by funext j; rw [h0 j], fun _ => rfl⟩
    simp only [Ex]; rw [← e.symm.tsum_eq]
    refine tsum_congr fun a => ?_
    congr 1
    rw [indep_apply, Fintype.prod_eq_single ⟨i, by simp⟩ (fun j hj => absurd (h0 j) hj)]; rfl
  refine (hu _).trans ?_
  refine congrArg _ (funext fun a => ?_)
  refine (Ex_const _ _).symm.trans (congrArg _ (funext fun b => ?_))
  congr 1; funext j
  by_cases h : j = i
  · subst h; simp
  · simp [h]
theorem Ex_indep_coord (p : ι → PMF α) (i : ι) (g : α → ℝ≥0∞) : Ex (indep p) (fun x => g (x i)) = Ex (p i) g := by
  rw [Ex_indep_update p i]; simp
theorem Ex_indep_comp {κ : Type} [Fintype κ] (p : ι → PMF α) (e : κ → ι) (he : Function.Injective e)
    (g : (κ → α) → ℝ≥0∞) : Ex (indep p) (fun x => g fun k => x (e k)) = Ex (indep fun k => p (e k)) g := by
  rw [Ex_indep_split p (· ∈ Set.range e)]
  simp only [Set.mem_range_self, dif_pos, Ex_const]
  let E : κ ≃ {i // i ∈ Set.range e} := Equiv.ofInjective e he
  simp only [Ex]
  rw [← (Equiv.arrowCongr E (Equiv.refl α)).tsum_eq]
  refine tsum_congr fun x => ?_
  have h1 : ∀ k, (Equiv.arrowCongr E (Equiv.refl α)) x ⟨e k, Set.mem_range_self k⟩ = x k := fun k => by
    have : (⟨e k, Set.mem_range_self k⟩ : {i // i ∈ Set.range e}) = E k := rfl
    simp [this, Equiv.arrowCongr_apply]
  simp only [h1, indep_apply]
  congr 1
  symm
  exact Finset.prod_equiv E (by simp) fun k _ => congrArg (p (e k)) (h1 k).symm
theorem Ex_indep_merge (p : ι → PMF α) (P : ι → Prop) (f : (ι → α) → ℝ≥0∞) :
    Ex (indep p) f = Ex (indep p) fun a => Ex (indep p) fun b => f fun i => if P i then a i else b i := by
  rw [Ex_indep_split p P f, ← Ex_indep_comp p (Subtype.val : {i // P i} → ι) Subtype.val_injective]
  refine congrArg _ (funext fun a => ?_)
  rw [← Ex_indep_comp p (Subtype.val : {i // ¬ P i} → ι) Subtype.val_injective]
  refine congrArg _ (funext fun b => ?_)
  rfl
end pi

section ufun
variable {ι X : Type} [Fintype ι] [Fintype X] [Nonempty X]
theorem unif_fun_eq [i : Fintype (ι → X)] : @unif (ι → X) i _ = indep fun _ : ι => unif X := by
  rw [indep_unif]; congr; exact Subsingleton.elim _ _
theorem Ex_ufun_update [Fintype (ι → X)] [d : DecidableEq ι] (i : ι) (f : (ι → X) → ℝ≥0∞) :
    Ex (unif (ι → X)) f = Ex (unif X) fun a => Ex (unif (ι → X)) fun x => f (Function.update x i a) := by
  rw [unif_fun_eq, Ex_indep_update _ i]
theorem Ex_ufun_coord [Fintype (ι → X)] (i : ι) (g : X → ℝ≥0∞) :
    Ex (unif (ι → X)) (fun x => g (x i)) = Ex (unif X) g := by rw [unif_fun_eq, Ex_indep_coord]
theorem Ex_ufun_comp {κ : Type} [Fintype κ] [Fintype (ι → X)] [Fintype (κ → X)] (e : κ → ι) (he : Function.Injective e)
    (g : (κ → X) → ℝ≥0∞) : Ex (unif (ι → X)) (fun x => g fun k => x (e k)) = Ex (unif (κ → X)) g := by
  rw [unif_fun_eq, unif_fun_eq, Ex_indep_comp _ e he]
theorem Ex_ufun_merge [Fintype (ι → X)] (P : ι → Prop) (f : (ι → X) → ℝ≥0∞) : Ex (unif (ι → X)) f =
    Ex (unif (ι → X)) fun a => Ex (unif (ι → X)) fun b => f fun i => if P i then a i else b i := by
  rw [unif_fun_eq, Ex_indep_merge _ P]
theorem Ex_unif_hit (x : X) : Ex (unif X) (fun y => ind (y = x)) = (Fintype.card X : ℝ≥0∞)⁻¹ := by
  rw [Ex_unif, Finset.sum_eq_single x (fun y _ h => ind_of_not h) (by simp), ind_of rfl, one_div]
omit [Fintype X] in
theorem unif_inst (i j : Fintype X) : @unif X i _ = @unif X j _ := by congr; exact Subsingleton.elim _ _
end ufun

theorem ind_exists_le {ι : Type} (s : Finset ι) (p : ι → Prop) : ind (∃ i ∈ s, p i) ≤ ∑ i ∈ s, ind (p i) := by
  by_cases h : ∃ i ∈ s, p i
  · obtain ⟨i, hi, hp⟩ := h
    exact (ind_le_one _).trans ((ind_of hp).ge.trans (Finset.single_le_sum (f := fun i => ind (p i)) (fun _ _ => zero_le) hi))
  · rw [ind_of_not h]; exact zero_le
theorem ind_le_add {p q r : Prop} (h : p → q ∨ r) : ind p ≤ ind q + ind r := (ind_mono h).trans (ind_or q r)
theorem Ex_div_const {α : Type} (μ : PMF α) (c : ℝ≥0∞) (f : α → ℝ≥0∞) : Ex μ (fun x => f x / c) = Ex μ f / c :=
  Ex_mul_const μ c⁻¹ f
theorem Ex_congr {α : Type} (μ : PMF α) {f g : α → ℝ≥0∞} (h : ∀ x, f x = g x) : Ex μ f = Ex μ g := congrArg _ (funext h)
theorem Ex_ind_eq_Pr {α : Type} (μ : PMF α) (S : Set α) : Ex μ (fun x => ind (x ∈ S)) = Pr μ S := by
  rw [Pr, PMF.toOuterMeasure_apply, Ex]
  refine tsum_congr fun x => ?_
  by_cases h : x ∈ S <;> simp [ind, h]

theorem weighted_apply {X : Type} [Inhabited X] (wt : X → ℝ≥0∞) (h0 : (∑' x, wt x) ≠ 0) (h1 : (∑' x, wt x) ≠ ⊤) (x : X) :
    weighted wt x = wt x * (∑' y, wt y)⁻¹ := by
  rw [weighted, dif_pos ⟨h0, h1⟩, PMF.normalize_apply]

end Shared.QueryTrees
