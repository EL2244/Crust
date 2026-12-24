import Quantum.Proof.RangePlan
/-! # KernelPoly on a finite type

A relation E with k classes on t points is the kernel of r (r - 1) ... (r - k + 1) of the r^t maps to r values. That count
over r^t is x^(t - k) times the product over i < k of (1 - i x), at x = 1/r, a polynomial of degree at most t - 1. At
x = 0 it is 1 for the equality alone. -/
noncomputable section
namespace Quantum.Range
open Classical Polynomial Finset

/-- At x = 1/r, the chance that a uniform map of t points to r values has a given kernel with k classes. -/
def kpoly (t k : ℕ) : ℝ[X] := X ^ (t - k) * ∏ i ∈ range k, (1 - C (i : ℝ) * X)

theorem kpoly_natDegree {t k : ℕ} (hkt : k ≤ t) (hk : t = 0 ∨ 1 ≤ k) : (kpoly t k).natDegree ≤ t - 1 := by
  unfold kpoly
  refine (natDegree_mul_le).trans ?_
  have h1 : (X ^ (t - k) : ℝ[X]).natDegree ≤ t - k := natDegree_X_pow_le _
  have h2 : (∏ i ∈ range k, (1 - C (i : ℝ) * X)).natDegree ≤ k - 1 := by
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simp
    · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      rw [prod_range_succ']
      refine (natDegree_mul_le).trans ?_
      have hp : (∏ i ∈ range k', (1 - C (((i + 1 : ℕ)) : ℝ) * X)).natDegree ≤ k' := by
        refine (natDegree_prod_le _ _).trans ?_
        have one (a : ℝ) : (1 - C a * X : ℝ[X]).natDegree ≤ 1 := by compute_degree
        exact (sum_le_card_nsmul _ _ 1 fun i _ => one _).trans (by simp)
      have h0 : (1 - C ((0 : ℕ) : ℝ) * X : ℝ[X]).natDegree = 0 := by simp
      rw [h0]
      simpa using hp
  omega

theorem prod_one_sub (r k : ℕ) (hr : 0 < r) :
    ∏ i ∈ range k, (1 - (i : ℝ) * (1 / r)) = (r.descFactorial k : ℝ) / (r : ℝ) ^ k := by
  have hr' : (r : ℝ) ≠ 0 := by positivity
  induction k with
  | zero => simp
  | succ k ih =>
    rw [prod_range_succ, ih, Nat.descFactorial_succ, pow_succ]
    rcases le_or_gt k r with h | h
    · rw [Nat.cast_mul, Nat.cast_sub h]; field_simp
    · rw [(Nat.descFactorial_eq_zero_iff_lt).mpr h]; simp

theorem kpoly_eval {t k r : ℕ} (hkt : k ≤ t) (hr : 0 < r) :
    (kpoly t k).eval (1 / (r : ℝ)) = (r.descFactorial k : ℝ) / (r : ℝ) ^ t := by
  have hr' : (r : ℝ) ≠ 0 := by positivity
  simp only [kpoly, eval_mul, eval_pow, eval_X, eval_prod, eval_sub, eval_one, eval_C]
  rw [prod_one_sub r k hr]
  have e : (r : ℝ) ^ t = (r : ℝ) ^ (t - k) * (r : ℝ) ^ k := by rw [← pow_add, Nat.sub_add_cancel hkt]
  rw [e, one_div_pow]; field_simp

theorem kpoly_eval_zero {t k : ℕ} (hkt : k ≤ t) : (kpoly t k).eval 0 = if k = t then 1 else 0 := by
  simp only [kpoly, eval_mul, eval_pow, eval_X, eval_prod, eval_sub, eval_one, eval_C, mul_zero, sub_zero,
    prod_const_one, mul_one]
  split_ifs with h
  · subst h; simp
  · rw [zero_pow (by omega)]

variable {T : Type} [Fintype T]

/-- The maps with kernel s are the one-to-one maps on the classes of s. -/
def kerEquiv (r : ℕ) (s : Setoid T) : {b : T → Fin r // (fun x y => b x = b y) = s.r} ≃ (Quotient s ↪ Fin r) where
  toFun b := ⟨Quotient.lift b.1 fun x y h => (Iff.of_eq (congrFun (congrFun b.2 x) y)).mpr h,
    fun u v => Quotient.inductionOn₂ u v fun x y h => Quotient.sound ((Iff.of_eq (congrFun (congrFun b.2 x) y)).mp h)⟩
  invFun f := ⟨fun x => f ⟦x⟧, funext fun _ => funext fun _ => propext (f.injective.eq_iff.trans Quotient.eq)⟩
  left_inv _ := Subtype.ext (funext fun _ => rfl)
  right_inv _ := Function.Embedding.ext fun q => Quotient.inductionOn q fun _ => rfl

theorem card_ker_eq (r : ℕ) (s : Setoid T) :
    (univ.filter fun b : T → Fin r => (fun x y => b x = b y) = s.r).card = r.descFactorial (Fintype.card (Quotient s)) := by
  rw [← Fintype.card_subtype, Fintype.card_congr (kerEquiv r s), Fintype.card_embedding_eq, Fintype.card_fin]

omit [Fintype T] in
theorem kerRel_equiv {B : Type} (b : T → B) : Equivalence fun x y => b x = b y := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩

/-- The chance of the kernel E, as a polynomial. -/
def chanceOf (E : T → T → Prop) : ℝ[X] :=
  if h : Equivalence E then kpoly (Fintype.card T) (Fintype.card (Quotient (⟨E, h⟩ : Setoid T))) else 0

theorem card_classes_le (s : Setoid T) : Fintype.card (Quotient s) ≤ Fintype.card T :=
  Fintype.card_le_of_surjective _ Quotient.mk_surjective

theorem chanceOf_natDegree (E : T → T → Prop) : (chanceOf E).natDegree ≤ Fintype.card T - 1 := by
  unfold chanceOf
  split_ifs with h
  · refine kpoly_natDegree (card_classes_le _) ?_
    rcases isEmpty_or_nonempty T with hT | hT
    · exact .inl Fintype.card_eq_zero
    · exact .inr (Fintype.card_pos_iff.2 ⟨Quotient.mk _ hT.some⟩)
  · simp

theorem chanceOf_eval (E : T → T → Prop) {r : ℕ} (hr : 0 < r) : (chanceOf E).eval (1 / (r : ℝ)) =
    ((univ.filter fun b : T → Fin r => (fun x y => b x = b y) = E).card : ℝ) / (r : ℝ) ^ Fintype.card T := by
  unfold chanceOf
  split_ifs with h
  · rw [kpoly_eval (card_classes_le _) hr, ← card_ker_eq r ⟨E, h⟩]
    congr!
  · rw [filter_eq_empty_iff.2 fun b _ (e : (fun x y => b x = b y) = E) => h (e ▸ kerRel_equiv b)]; simp

theorem chanceOf_zero (E : T → T → Prop) : (chanceOf E).eval 0 = if E = Eq then 1 else 0 := by
  unfold chanceOf
  by_cases h : Equivalence E
  · rw [dif_pos h, kpoly_eval_zero (card_classes_le _)]
    refine if_congr ⟨fun e => ?_, fun e => ?_⟩ rfl rfl
    · have inj := ((Fintype.bijective_iff_surjective_and_card (Quotient.mk (⟨E, h⟩ : Setoid T))).2
        ⟨Quotient.mk_surjective, e.symm⟩).1
      exact funext fun x => funext fun y => propext ⟨fun hxy => inj (Quotient.sound hxy), fun hxy => hxy ▸ h.refl x⟩
    · subst e
      exact (Fintype.card_of_bijective (f := Quotient.mk (⟨Eq, h⟩ : Setoid T))
        ⟨fun x y hxy => Quotient.exact hxy, Quotient.mk_surjective⟩).symm
  · rw [dif_neg h, if_neg fun e : E = Eq => h (e.symm ▸ eq_equivalence)]; simp

/-- The claim for each function of the relation on a finite type. -/
theorem kernel_all (h : (T → T → Prop) → ℝ) : ∃ p : ℝ[X], p.natDegree ≤ Fintype.card T - 1 ∧ p.eval 0 = h Eq ∧
    ∀ r : ℕ, 0 < r → p.eval (1 / (r : ℝ)) = avg fun b : T → Fin r => h fun x y => b x = b y := by
  refine ⟨∑ E, C (h E) * chanceOf E, natDegree_sum_le_of_forall_le _ _ fun E _ =>
    (natDegree_C_mul_le _ _).trans (chanceOf_natDegree E), ?_, fun r hr => ?_⟩
  · simp [eval_finsetSum, chanceOf_zero]
  · simp only [eval_finsetSum, eval_mul, eval_C, chanceOf_eval _ hr, avg]
    rw [← sum_fiberwise univ (fun b : T → Fin r => fun x y => b x = b y), sum_div, Fintype.card_fun, Fintype.card_fin]
    refine sum_congr rfl fun E _ => ?_
    rw [sum_congr rfl fun b hb => congrArg h (mem_filter.1 hb).2, sum_const, nsmul_eq_mul]
    push_cast; ring

/-- A mean over maps on C of a function of their part on T. -/
theorem avg_restrict {C B : Type} [Fintype C] [Fintype B] [Nonempty B] (T : Finset C) (f : (T → B) → ℝ) :
    (avg fun b : C → B => f fun x => b x) = avg f := by
  let e := Equiv.piEquivPiSubtypeProd (· ∈ T) fun _ : C => B
  have pos : (0 : ℝ) < Fintype.card ({x // x ∉ T} → B) := by exact_mod_cast Fintype.card_pos
  unfold avg
  rw [Fintype.card_congr e, ← e.symm.sum_comp, Fintype.sum_prod_type, Fintype.card_prod]
  have : ∀ (u : T → B) (v : {x // x ∉ T} → B), (fun x : T => e.symm (u, v) x) = u := fun u v =>
    funext fun x => by simp [e, Equiv.piEquivPiSubtypeProd]
  simp only [this, sum_const, card_univ, nsmul_eq_mul, ← mul_sum]
  push_cast; field_simp

/-- A relation on T, with equality outside. -/
def extendRel {C : Type} (T : Finset C) (E : T → T → Prop) (x y : C) : Prop := x = y ∨ ∃ hx hy, E ⟨x, hx⟩ ⟨y, hy⟩

theorem extendRel_equiv {C : Type} {T : Finset C} {E : T → T → Prop} (h : Equivalence E) : Equivalence (extendRel T E) := by
  refine ⟨fun _ => .inl rfl, ?_, ?_⟩
  · rintro x y (rfl | ⟨hx, hy, e⟩)
    exacts [.inl rfl, .inr ⟨hy, hx, h.symm e⟩]
  · rintro x y z (rfl | ⟨hx, hy, e⟩) (rfl | ⟨hy', hz, e'⟩)
    exacts [.inl rfl, .inr ⟨hy', hz, e'⟩, .inr ⟨hx, hy, e⟩, .inr ⟨hx, hz, h.trans e e'⟩]

theorem kernelPoly : KernelPoly := by
  intro C _ D Q hQ
  induction hQ using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨T, hT, hg⟩ := hg
    obtain ⟨p, h1, h2, h3⟩ := kernel_all (T := T) fun E => g (extendRel T E)
    refine ⟨p, h1.trans (by simpa using Nat.sub_le_sub_right hT 1), h2.trans ?_, fun r hr => ?_⟩
    · refine hg _ _ (extendRel_equiv eq_equivalence) eq_equivalence fun x hx y hy => ⟨?_, .inl⟩
      rintro (e | ⟨_, _, e⟩)
      exacts [e, congrArg Subtype.val e]
    · have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
      have key := avg_restrict T fun b : T → Fin r => g (extendRel T fun x y => b x = b y)
      refine (h3 r hr).trans (Eq.trans (by convert key.symm) (congrArg avg (funext fun b => ?_) :
        (avg fun b : C → Fin r => g (extendRel T fun x y => b x = b y)) = _))
      refine hg _ _ (extendRel_equiv (kerRel_equiv _)) (kerRel_equiv b) fun x hx y hy => ⟨?_, fun e => .inr ⟨hx, hy, e⟩⟩
      rintro (e | ⟨_, _, e⟩)
      exacts [congrArg b e, e]
  | zero => exact ⟨0, by simp, by simp, fun r _ => by simp [avg]⟩
  | add g g' _ _ ih ih' =>
    obtain ⟨p, h1, h2, h3⟩ := ih
    obtain ⟨p', h1', h2', h3'⟩ := ih'
    refine ⟨p + p', (natDegree_add_le _ _).trans (max_le h1 h1'), by simp [h2, h2'], fun r hr => ?_⟩
    rw [eval_add, h3 r hr, h3' r hr]
    simp [avg, sum_add_distrib, add_div]
  | smul a g _ ih =>
    obtain ⟨p, h1, h2, h3⟩ := ih
    refine ⟨a • p, (natDegree_smul_le _ _).trans h1, by simp [h2], fun r hr => ?_⟩
    rw [eval_smul, h3 r hr]
    simp [avg, ← mul_sum, mul_div_assoc]
end Quantum.Range
