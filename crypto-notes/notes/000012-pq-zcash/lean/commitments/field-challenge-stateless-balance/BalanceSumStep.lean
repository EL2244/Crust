import Mathlib
/-! Balance: del_cw (cw fixes (v,w)) and the asset form of the sum step. -/
open Finset Matrix
namespace CommitWordBinding

theorem fibre {A B : Type*} [AddCommGroup A] [AddCommGroup B] [Fintype A] [Fintype B] [DecidableEq B]
    (f : A →+ B) (hf : Function.Surjective f) (t : B) :
    #{a | f a = t} * Fintype.card B = Fintype.card A := by
  rw [← card_univ (α := A), card_eq_sum_card_fiberwise (f := f) (s := univ) (t := univ) (by simp),
    sum_congr rfl fun b _ => AddMonoidHom.card_fiber_eq_of_mem_range f (hf b) (hf t)]
  simp [mul_comm]

variable {K m nv nw : Type*} [Field K] [Fintype K] [DecidableEq K] [Fintype m] [Fintype nv] [Fintype nw]
  [DecidableEq m] [DecidableEq nv] [DecidableEq nw]

theorem hit {n : Type*} [Fintype n] [DecidableEq n] (u : n → K) (t : m → K) :
    #{M : Matrix m n K | u ≠ 0 ∧ M *ᵥ u = t} * Fintype.card (m → K) ≤ Fintype.card (Matrix m n K) := by
  by_cases hu : u = 0
  · simp [hu]
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hu
  have hj : u j ≠ 0 := hj
  have := fibre (Matrix.mulVec.addMonoidHomLeft (m := m) u) (fun b =>
    ⟨Matrix.of fun i l => if l = j then b i / u j else 0, by
      funext i; simp [Matrix.mulVec, dotProduct, hj]⟩) t
  simp only [ne_eq, hu, not_false_eq_true, true_and]
  exact this.le

/-- cw = G1 sd + Mc (v, G2 sd), any G1, G2, S+1 seeds. The share of matrices Mc under which some cw has two
different openings (v,w) is at most (C(S+1,2)+1) |V| / |cw space|. -/
theorem del_cw {S : ℕ} (G1 : Fin (S + 1) → m → K) (G2 : Fin (S + 1) → nw → K) :
    #{M : Matrix m (nv ⊕ nw) K | ∃ s s' v v', (v, G2 s) ≠ (v', G2 s') ∧
        G1 s + M *ᵥ Sum.elim v (G2 s) = G1 s' + M *ᵥ Sum.elim v' (G2 s')} * Fintype.card (m → K)
      ≤ ((S + 1).choose 2 + 1) * Fintype.card (nv → K) * Fintype.card (Matrix m (nv ⊕ nw) K) := by
  set P : Finset (Fin (S + 1) × Fin (S + 1)) := insert (0, 0)
    {x ∈ (univ : Finset (Fin (S + 1))) ×ˢ (univ : Finset (Fin (S + 1))) | x.1 < x.2} with hP
  have hc : #P ≤ (S + 1).choose 2 + 1 := by
    refine (card_insert_le _ _).trans ?_
    rw [card_product_filter_lt]; simp
  let B : (Fin (S + 1) × Fin (S + 1)) × (nv → K) → Finset (Matrix m (nv ⊕ nw) K) := fun x =>
    {M | Sum.elim x.2 (G2 x.1.1 - G2 x.1.2) ≠ 0 ∧
      M *ᵥ Sum.elim x.2 (G2 x.1.1 - G2 x.1.2) = G1 x.1.2 - G1 x.1.1}
  have key : ∀ (M : Matrix m (nv ⊕ nw) K) s s' v v', (v, G2 s) ≠ (v', G2 s') →
      G1 s + M *ᵥ Sum.elim v (G2 s) = G1 s' + M *ᵥ Sum.elim v' (G2 s') → M ∈ B ((s, s'), v - v') := by
    intro M s s' v v' ne e
    have d : Sum.elim (v - v') (G2 s - G2 s') = Sum.elim v (G2 s) - Sum.elim v' (G2 s') := by
      funext i; cases i <;> rfl
    refine mem_filter.2 ⟨mem_univ _, fun z => ne ?_, ?_⟩
    · refine Prod.ext (funext fun i => sub_eq_zero.1 (congrFun z (.inl i)))
        (funext fun i => sub_eq_zero.1 (congrFun z (.inr i)))
    · simp only [d, mulVec_sub]; linear_combination e
  refine (Nat.mul_le_mul_right _ ((card_le_card (t := (P ×ˢ univ).biUnion B) ?_).trans
    card_biUnion_le)).trans ?_
  · intro M hM
    obtain ⟨s, s', v, v', ne, e⟩ := (mem_filter.1 hM).2
    rcases lt_trichotomy s s' with c | rfl | c
    · exact mem_biUnion.2 ⟨_, by simp [hP, c], key M s s' v v' ne e⟩
    · exact mem_biUnion.2 ⟨((0, 0), v - v'), by simp [hP], by simpa [B] using key M s s v v' ne e⟩
    · exact mem_biUnion.2 ⟨_, by simp [hP, c], key M s' s v' v ne.symm e.symm⟩
  · rw [sum_mul]
    refine (sum_le_card_nsmul _ _ _ fun x _ => hit _ _).trans ?_
    rw [card_product, card_univ, smul_eq_mul]
    gcongr

variable {F : Type*} [Field F]
/-- asset form of the sum step: with true tags (tag2), true edges (edge_one) and the product
relation (product), Ver's total check is the pole equation of asset_bal -/
theorem asset_sum {k : ℕ} (v a z : Fin k → F) (p P : Fin k → Fin k → F) (γ T : F) (hγ : ∀ i, γ ≠ a i)
    (prod : ∀ i, (z i - ∑ j with j ≠ i, p i j) * (γ - a i) = v i)
    (edge : ∀ i j, i < j → p i j + p j i = P i j)
    (total : ∑ i, z i - ∑ i, ∑ j with i < j, P i j = T) : ∑ i, v i / (γ - a i) = T := by
  rw [sum_congr rfl fun i _ => (eq_div_of_mul_eq (sub_ne_zero.2 (hγ i)) (prod i)).symm, ← total,
    sum_sub_distrib, ← sum_congr rfl fun i _ => sum_congr rfl fun j hj => edge i j (mem_filter.1 hj).2]
  congr 1
  simp only [sum_add_distrib, sum_filter]
  have e : ∀ i j : Fin k, (if j ≠ i then p i j else 0)
      = (if i < j then p i j else 0) + (if j < i then p i j else 0) := by
    intro i j
    rcases lt_trichotomy i j with c | rfl | c
    · simp [c, c.not_gt, c.ne']
    · simp
    · simp [c, c.not_gt, c.ne]
  simp only [e, sum_add_distrib]
  congr 1
  exact sum_comm

example : ∃ M : Matrix (Fin 1) (Fin 1) (ZMod 2), (fun _ => 1 : Fin 1 → ZMod 2) ≠ 0 ∧
    M *ᵥ (fun _ => 1) = fun _ => 1 := ⟨1, by decide, by simp⟩
end CommitWordBinding
#print axioms CommitWordBinding.del_cw
#print axioms CommitWordBinding.asset_sum
