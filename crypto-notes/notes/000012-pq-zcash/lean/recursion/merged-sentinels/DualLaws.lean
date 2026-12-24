import Mathlib
/-! Dual laws (one U_j per dual), exact; rank failure. -/
open Finset Matrix
set_option linter.unusedSectionVars false
namespace Plant
open Classical
/-- uniform law on {a | p a} -/
noncomputable def unif {A : Type*} [Fintype A] (p : A → Prop) (a : A) : ℝ := if p a then 1 / #{x | p x} else 0

theorem fib {A B : Type*} [AddCommGroup A] [AddCommGroup B] [Fintype A] (φ : A →+ B) (h : Function.Surjective φ) (b : B) :
    #{x | φ x = b} = #{x | φ x = 0} := AddMonoidHom.card_fiber_eq_of_mem_range φ (h b) (h 0)
theorem pre {A B : Type*} [AddCommGroup A] [AddCommGroup B] [Fintype A] (φ : A →+ B) (h : Function.Surjective φ) (S : Finset B) :
    #{x | φ x ∈ S} = #S * #{x | φ x = 0} := by
  rw [card_eq_sum_card_fiberwise (f := φ) (t := S) (fun x hx => by simpa using hx), ← smul_eq_mul, ← sum_const]
  refine sum_congr rfl fun b hb => ?_
  rw [← fib φ h b]; congr 1; ext x; simp only [mem_filter, mem_univ, true_and]
  exact ⟨fun e => e.2, fun e => ⟨e ▸ hb, e⟩⟩
theorem mixf {A B K : Type*} [AddCommGroup A] [AddCommGroup B] [Fintype A] [Fintype K] (φ : A →+ B)
    (h : Function.Surjective φ) (ι : K → B) (inj : Function.Injective ι) (p : A → Prop) (hp : ∀ x, p x ↔ ∃ k, φ x = ι k) (a : A) :
    (∑ k, unif (fun x => φ x = ι k) a) / Fintype.card K = unif p a := by
  have c : #{x | p x} = Fintype.card K * #{x | φ x = 0} := by
    rw [← card_univ, ← card_image_of_injective univ inj, ← pre φ h]; congr 1; ext x; simp [hp, eq_comm]
  simp only [unif, fib φ h (ι _), c]
  split_ifs with e
  · obtain ⟨k, hk⟩ := (hp a).1 e
    simp only [hk, inj.eq_iff, sum_ite_eq, mem_univ, ite_true]; push_cast; rw [div_div, mul_comm]
  · rw [sum_eq_zero fun k _ => by rw [ite_eq_right_iff]; exact fun g => absurd ((hp a).2 ⟨k, g⟩) e, zero_div]

variable {F h k n r : Type} [Field F] [Fintype F] [Fintype h] [Fintype k] [Fintype n] [Fintype r]
theorem surj {m : Type} [Fintype m] (M : Matrix m h F) (li : LinearIndependent F M.row) : Function.Surjective M.mulVec := by
  have : LinearMap.range M.mulVecLin = ⊤ := Submodule.eq_top_of_finrank_eq (by
    rw [← Matrix.rank, li.rank_matrix]; simp)
  exact LinearMap.range_eq_top.1 this

/-- rows: other duals O, then U^T (some i) and w0 (none) -/
def rows (O : Matrix k h F) (Ut : Matrix n h F) (w0 : h → F) : Matrix (k ⊕ Option n) h F :=
  Matrix.of (Sum.elim O fun i => i.elim w0 Ut)
/-- the reduction's column from a sample (b,c) -/
def Smp (O : Matrix k h F) (o : k → F) (Ut : Matrix n h F) (w0 : h → F) (Ut' : Matrix n r F) (w0' p : r → F) (f : F)
    (b : n → F) (c : F) (a : h → F) : Prop := O *ᵥ a = o ∧ Ut *ᵥ a = Ut' *ᵥ p - b ∧ w0 ⬝ᵥ a = w0' ⬝ᵥ p + f + c

/-- **Planting, one column, exact.** w = w0 + U s, w' = w0' + U' s (w' may be w itself or of another height). -/
theorem planted_column (O : Matrix k h F) (o : k → F) (Ut : Matrix n h F) (w0 : h → F) (Ut' : Matrix n r F) (w0' p : r → F) (f : F)
    (li : LinearIndependent F (rows O Ut w0).row) (a : h → F) :
    (∑ bc : (n → F) × F, unif (Smp O o Ut w0 Ut' w0' p f bc.1 bc.2) a) / Fintype.card ((n → F) × F) = unif (fun x => O *ᵥ x = o) a ∧
    ∀ (s : n → F) (e : F), (∑ b : n → F, unif (Smp O o Ut w0 Ut' w0' p f b (s ⬝ᵥ b + e)) a) / Fintype.card (n → F) =
      unif (fun x => O *ᵥ x = o ∧ (w0 + s ᵥ* Ut) ⬝ᵥ x = (w0' + s ᵥ* Ut') ⬝ᵥ p + f + e) a := by
  let φ : (h → F) →+ (k → F) × (n → F) × F :=
    { toFun := fun x => (O *ᵥ x, Ut *ᵥ x, w0 ⬝ᵥ x), map_zero' := by simp, map_add' := by simp [mulVec_add] }
  have sj : Function.Surjective φ := fun t => by
    obtain ⟨x, hx⟩ := surj _ li (Sum.elim t.1 fun i => i.elim t.2.2 t.2.1)
    exact ⟨x, Prod.ext (funext fun i => congrFun hx (.inl i)) (Prod.ext (funext fun i => congrFun hx (.inr (some i))) (congrFun hx (.inr none)))⟩
  have e : ∀ b c, Smp O o Ut w0 Ut' w0' p f b c = fun x => φ x = (o, Ut' *ᵥ p - b, w0' ⬝ᵥ p + f + c) := by
    intro b c; ext x; simp [Smp, φ]
  simp only [e]
  refine ⟨mixf φ sj (fun bc : (n → F) × F => (o, Ut' *ᵥ p - bc.1, w0' ⬝ᵥ p + f + bc.2)) (fun x y g => ?_) _ (fun x => ?_) a,
    fun s e => mixf φ sj (fun b : n → F => (o, Ut' *ᵥ p - b, w0' ⬝ᵥ p + f + (s ⬝ᵥ b + e))) (fun x y g => ?_) _ (fun x => ?_) a⟩
  · simpa [Prod.ext_iff] using g
  · exact ⟨fun g => ⟨(Ut' *ᵥ p - Ut *ᵥ x, w0 ⬝ᵥ x - (w0' ⬝ᵥ p + f)), by simp [φ, g]⟩, fun ⟨_, g⟩ => congrArg Prod.fst g⟩
  · simp only [Prod.mk.injEq, sub_right_inj] at g; exact g.2.1
  · simp only [add_dotProduct, ← dotProduct_mulVec, φ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Prod.mk.injEq]
    constructor
    · rintro ⟨g1, g2⟩
      exact ⟨Ut' *ᵥ p - Ut *ᵥ x, g1, by simp, by rw [dotProduct_sub]; linear_combination g2⟩
    · rintro ⟨b, g1, g2, g3⟩
      exact ⟨g1, by rw [g2, dotProduct_sub]; linear_combination g3⟩

/-- the duals w_j = w0_j + U_j s are uniform given (U,s) -/
theorem dual_unif {J : Type} (Ut : J → Matrix n h F) (s : n → F) :
    Function.Bijective fun (w0 : J → h → F) j => w0 j + s ᵥ* Ut j := (Equiv.addRight fun j => s ᵥ* Ut j).bijective

/-- m uniform rows on top of k independent ones, height ≥ m + k: dependent w.p. ≤ 1/(q-1) -/
theorem rank_fail {m : Type} [Fintype m] (O : k → h → F) (li : LinearIndependent F O)
    (ht : Fintype.card m + Fintype.card k ≤ Fintype.card h) :
    (Fintype.card F - 1) * #{v : m → h → F | ¬ LinearIndependent F (Sum.elim O v)} ≤ Fintype.card (m → h → F) := by
  set W : Finset (h → F) := univ.image fun y : k → F => ∑ i, y i • O i with hW
  have q0 : 0 < Fintype.card F := Fintype.card_pos
  have cW : #W ≤ Fintype.card F ^ Fintype.card k := card_image_le.trans (by simp)
  have one : ∀ x : m → F, x ≠ 0 → #{v : m → h → F | ∑ i, x i • v i ∈ W} * Fintype.card F ^ Fintype.card m ≤ Fintype.card (m → h → F) := by
    intro x hx
    let φ : (m → h → F) →+ (h → F) :=
      { toFun := fun v => ∑ i, x i • v i, map_zero' := by simp, map_add' := by simp [sum_add_distrib] }
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
    have hi : x i ≠ 0 := hi
    have sj : Function.Surjective φ := fun t => ⟨Pi.single i ((x i)⁻¹ • t), by
      simp [φ, Pi.single_apply, smul_smul, hi]⟩
    have a := pre φ sj W
    have b := pre φ sj univ
    simp only [mem_univ, filter_true, card_univ] at b
    have a' : #{v : m → h → F | ∑ i, x i • v i ∈ W} = #W * #{x | φ x = 0} := by convert a
    rw [a', b, mul_right_comm]
    refine Nat.mul_le_mul ((Nat.mul_le_mul_right _ cW).trans ?_) (by convert le_rfl)
    rw [← pow_add, Fintype.card_fun]; exact Nat.pow_le_pow_right q0 (by omega)
  have two : ∀ v : m → h → F, ¬ LinearIndependent F (Sum.elim O v) →
      Fintype.card F - 1 ≤ #{x : m → F | x ≠ 0 ∧ ∑ i, x i • v i ∈ W} := by
    intro v hv
    rw [Fintype.not_linearIndependent_iff] at hv
    obtain ⟨g, s, j, hj⟩ := hv
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr] at s
    have x0 : (fun i => g (.inr i)) ≠ 0 := fun z => by
      have z' : ∀ i, g (.inr i) = 0 := congrFun z
      simp only [z', zero_smul, sum_const_zero, add_zero] at s
      rcases j with j | j
      exacts [hj (Fintype.linearIndependent_iff.1 li _ s j), hj (z' j)]
    rw [← card_univ, ← card_erase_of_mem (mem_univ (0:F))]
    refine card_le_card_of_injOn (fun c => c • fun i => g (.inr i)) (fun c hc => ?_) (smul_left_injective F x0).injOn
    have hc : c ≠ 0 := by simpa using hc
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
    refine ⟨smul_ne_zero hc x0, mem_image.2 ⟨fun i => -c * g (.inl i), mem_univ _, ?_⟩⟩
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← smul_sum, eq_neg_of_add_eq_zero_left s]; simp
  refine Nat.le_of_mul_le_mul_right ?_ (pow_pos q0 (Fintype.card m))
  calc _ ≤ (∑ v : m → h → F, #{x : m → F | x ≠ 0 ∧ ∑ i, x i • v i ∈ W}) * Fintype.card F ^ Fintype.card m := by
        refine Nat.mul_le_mul_right _ ?_
        rw [mul_comm, ← smul_eq_mul, ← sum_const]
        exact (sum_le_sum fun v hv => two v (by simpa using hv)).trans (sum_le_sum_of_subset (subset_univ _))
    _ = ∑ x : m → F, #{v : m → h → F | x ≠ 0 ∧ ∑ i, x i • v i ∈ W} * Fintype.card F ^ Fintype.card m := by
        rw [← sum_mul]; simp only [card_filter]; rw [sum_comm]
    _ ≤ ∑ _x : m → F, Fintype.card (m → h → F) := sum_le_sum fun x _ => by
        by_cases hx : x = 0
        · simp [hx]
        · simpa only [ne_eq, hx, not_false_eq_true, true_and] using one x hx
    _ = _ := by simp [mul_comm]

end Plant
#print axioms Plant.planted_column
#print axioms Plant.rank_fail
#print axioms Plant.dual_unif
