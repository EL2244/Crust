import Quantum.Proof.RangeDepthPlan
/-! # The algebra of generators and steps -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Quantum.Deep.Walk
open Classical Common Matrix Finset
variable {n B C V Y U A O : Type} [Fintype n] [Fintype B] [Fintype C] [Fintype V] [Fintype Y] [Fintype U] [Fintype A]
  [Fintype O]

theorem len_sq (v : n → ℂ) : len v ^ 2 = ∑ i, ‖v i‖ ^ 2 := Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)
theorem len_nonneg (v : n → ℂ) : 0 ≤ len v := Real.sqrt_nonneg _
theorem star_turn (u v : Option V) : star (turn u v) = -turn v u := by
  cases u <;> cases v <;> simp [turn]
theorem star_gen (T : Finset C) (D D' : DB C V) : star (gen T D D') = -gen T D' D := by
  unfold gen
  rw [star_sum, ← sum_neg_distrib]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : ∀ c, c ≠ x → D c = D' c
  · rw [if_pos h, if_pos fun c hc => (h c hc).symm, star_turn]
  · rw [if_neg h, if_neg fun h' => h fun c hc => (h' c hc).symm]; simp
theorem genR_skew (T : B → Finset C) : (genR T : Matrix (Real B C Y U A) _ ℂ)ᴴ = -genR T := by
  ext i i'
  rw [conjTranspose_apply, Matrix.neg_apply, genR, genR]
  by_cases h : i.1 = i'.1 ∧ i.2.2 = i'.2.2
  · rw [if_pos h, if_pos ⟨h.1.symm, h.2.symm⟩, star_gen, h.1]
  · rw [if_neg h, if_neg fun h' => h ⟨h'.1.symm, h'.2.symm⟩]; simp
theorem genI_skew (T : B → Finset C) (m : ℕ) : (genI (Y := Y) (U := U) T m)ᴴ = -genI T m := by
  ext i i'
  rw [conjTranspose_apply, Matrix.neg_apply, genI, genI]
  by_cases h : Good T m i ∧ Good T m i' ∧ i.1 = i'.1
  · rw [if_pos h, if_pos ⟨h.2.1, h.1, h.2.2.symm⟩, star_gen, h.2.2]
  · rw [if_neg h, if_neg fun h' => h ⟨h'.2.1, h'.1, h'.2.2.symm⟩]; simp
theorem genR_split (T : B → Finset C) :
    (genR fun _ => univ : Matrix (Real B C Y U A) _ ℂ) = genR T + genR fun b => (T b)ᶜ := by
  ext i i'
  simp only [Matrix.add_apply, genR]
  split
  · unfold gen; rw [sum_add_sum_compl]
  · simp

/-- One cell's part of gen. -/
def one (x : C) (D' D : DB C V) : ℂ := if ∀ c, c ≠ x → D' c = D c then turn (D' x) (D x) else 0
theorem one_one {x y : C} (hxy : x ≠ y) (D D'' : DB C V) : ∑ D', one x D D' * one y D' D'' =
    if ∀ c, c ≠ x → c ≠ y → D c = D'' c then turn (D x) (D'' x) * turn (D y) (D'' y) else 0 := by
  rw [sum_eq_single (Function.update D x (D'' x))]
  · unfold one
    rw [if_pos fun c hc => (Function.update_of_ne hc _ _).symm, Function.update_self, Function.update_of_ne hxy.symm]
    by_cases h : ∀ c, c ≠ x → c ≠ y → D c = D'' c
    · rw [if_pos h, if_pos]
      intro c hc
      by_cases e : c = x
      · subst e; exact Function.update_self ..
      · rw [Function.update_of_ne e]; exact h c e hc
    · rw [if_neg h, if_neg, mul_zero]
      intro h'; exact h fun c e hc => by rw [← h' c hc, Function.update_of_ne e]
  · intro D' _ hD
    unfold one
    split
    · rename_i h1
      rw [if_neg, mul_zero]
      intro h2; refine hD (funext fun c => ?_)
      by_cases e : c = x
      · subst e; rw [Function.update_self]; exact h2 c hxy
      · rw [Function.update_of_ne e]; exact (h1 c e).symm
    · exact zero_mul _
  · exact fun h => (h (mem_univ _)).elim
theorem gen_gen {T T' : Finset C} (h : Disjoint T T') (D D'' : DB C V) :
    ∑ D', gen T D D' * gen T' D' D'' = ∑ D', gen T' D D' * gen T D' D'' := by
  have e (T T' : Finset C) : ∑ D', gen T D D' * gen T' D' D'' = ∑ x ∈ T, ∑ y ∈ T', ∑ D', one x D D' * one y D' D'' := by
    simp only [gen, sum_mul_sum]
    rw [sum_comm]; refine sum_congr rfl fun x _ => ?_
    rw [sum_comm]; rfl
  rw [e, e, sum_comm (s := T')]
  refine sum_congr rfl fun x hx => sum_congr rfl fun y hy => ?_
  have hxy : x ≠ y := fun e => disjoint_left.1 h hx (e ▸ hy)
  rw [one_one hxy, one_one hxy.symm, mul_comm]
  exact if_congr ⟨fun h c a b => h c b a, fun h c a b => h c b a⟩ rfl rfl
theorem genR_mul (T : B → Finset C) {m : Type} (X : Matrix (Real B C Y U A) m ℂ) (i j) :
    ((genR T : Matrix (Real B C Y U A) _ ℂ) * X : Matrix _ m ℂ) i j = ∑ D', gen (T i.1) i.2.1 D' * X (i.1, D', i.2.2) j := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, sum_eq_single i.1]
  · rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun D' _ => ?_
    rw [sum_eq_single i.2.2] <;> simp +contextual [genR, eq_comm]
  · intro b _ hb; simp [genR, hb.symm]
  · simp
theorem genR_commute (T : B → Finset C) :
    Commute (genR T : Matrix (Real B C Y U A) _ ℂ) (genR fun b => (T b)ᶜ) := by
  ext i j
  rw [genR_mul, genR_mul]
  by_cases h : i.1 = j.1 ∧ i.2.2 = j.2.2
  · simp only [genR, if_pos h]; exact gen_gen disjoint_compl_right _ _
  · simp only [genR, if_neg h, mul_zero, sum_const_zero]

variable (a : C → Y → A) (κ : DB C (Y × U) → Matrix B B ℂ)
theorem actR_mul {m : Type} (X : Matrix (Real B C Y U A) m ℂ) (i j) :
    (actR a κ * X : Matrix _ m ℂ) i j = ∑ b, κ (lift a i.2.1 i.2.2) i.1 b * X (b, i.2) j := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_eq_single i.2] <;> simp +contextual [actR, eq_comm]
theorem actR_vec (v : Real B C Y U A → ℂ) (i) :
    (actR a κ *ᵥ v) i = (κ (lift a i.2.1 i.2.2) *ᵥ fun b => v (b, i.2)) i.1 := by
  simp only [mulVec, dotProduct]
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_eq_single i.2] <;> simp +contextual [actR, eq_comm]
theorem actI_vec (v : Ideal B C Y U → ℂ) (i) : (actI κ *ᵥ v) i = (κ i.2 *ᵥ fun b => v (b, i.2)) i.1 := by
  simp only [mulVec, dotProduct]
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_eq_single i.2] <;> simp +contextual [actI, eq_comm]
theorem actR_iota : (actR a κ * iota a : Matrix _ (Ideal B C Y U) ℂ) = (iota a * actI κ : Matrix _ (Ideal B C Y U) ℂ) := by
  ext i j
  refine (actR_mul a κ (iota a) i j).trans (Eq.trans ?_ (Matrix.mul_apply (M := iota a) (N := actI κ)).symm)
  rw [sum_eq_single j.1, sum_eq_single (i.1, lift a i.2.1 i.2.2)]
  · by_cases h : lift a i.2.1 i.2.2 = j.2
    · simp [iota, actI, h, mul_comm]
    · have : j ≠ (j.1, lift a i.2.1 i.2.2) := fun e => h (by rw [e])
      simp [iota, actI, h, this]
  · intro j' _ hj; simp [iota, hj]
  · simp
  · intro b _ hb
    have : j ≠ (b, lift a i.2.1 i.2.2) := fun e => hb (by rw [e])
    simp [iota, this]
  · simp
theorem emb_actF (Ψ : Joint B C Y U A) : emb (actF a κ Ψ) = actR a κ *ᵥ emb Ψ := by
  funext i
  rw [actR_vec]
  simp only [emb, actF, mulVec, dotProduct, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun f _ => ?_
  split
  · rename_i h
    have : lift a i.2.1 i.2.2 = some ∘ answers a (f, i.2.2) := by rw [h]; rfl
    rw [this]
  · simp
theorem len_emb (Ψ : Joint B C Y U A) : len (emb Ψ) = √(∑ w, ∑ b, ‖Ψ b w‖ ^ 2) := by
  unfold len
  congr 1
  have e (i : Real B C Y U A) : ‖emb Ψ i‖ ^ 2 = ∑ f : C → Y, if i.2.1 = some ∘ f then ‖Ψ i.1 (f, i.2.2)‖ ^ 2 else 0 := by
    unfold emb
    by_cases h : ∃ f : C → Y, i.2.1 = some ∘ f
    · obtain ⟨f, hf⟩ := h
      have u (g : C → Y) (hg : g ≠ f) : ¬ i.2.1 = some ∘ g := fun e =>
        hg (funext fun c => Option.some_injective _ (congrFun (e.symm.trans hf) c))
      rw [sum_eq_single f (fun g _ hg => if_neg (u g hg)) (by simp), sum_eq_single f (fun g _ hg => if_neg (u g hg)) (by simp),
        if_pos hf, if_pos hf]
    · push Not at h; simp [h]
  simp only [e]
  rw [sum_comm (s := (univ : Finset ((C → Y) × (A → U)))), Fintype.sum_prod_type]
  refine sum_congr rfl fun b _ => ?_
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, sum_comm, sum_comm (s := (univ : Finset (C → Y)))]
  refine sum_congr rfl fun Γ _ => ?_
  rw [sum_comm]
  simp
end Quantum.Deep.Walk
