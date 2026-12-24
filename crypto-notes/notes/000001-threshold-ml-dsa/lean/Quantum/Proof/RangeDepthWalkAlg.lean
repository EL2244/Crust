import Quantum.Proof.RangeDepthWalkGen
/-! # Local steps, and the statement Algebra -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Quantum.Deep
namespace Walk
open Classical Common Matrix Finset
variable {n B C V Y U A O : Type} [Fintype n] [Fintype B] [Fintype C] [Fintype V] [Fintype Y] [Fintype U] [Fintype A]
  [Fintype O] (a : C → Y → A) {T : B → Finset C} {κ : O → DB C (Y × U) → Matrix B B ℂ}

theorem agree_of_gen {T : Finset C} {D D' : DB C V} (h : gen Tᶜ D D' ≠ 0) : ∀ c ∈ T, D c = D' c := by
  obtain ⟨x, hx, h⟩ := exists_ne_zero_of_sum_ne_zero h
  intro c hc
  by_cases e : ∀ c, c ≠ x → D c = D' c
  · exact e c fun u => mem_compl.1 hx (u ▸ hc)
  · exact (h (if_neg e)).elim
theorem actR_commute (h : Local T κ) (o : O) :
    Commute (actR a (κ o)) (genR fun b => (T b)ᶜ : Matrix (Real B C Y U A) _ ℂ) := by
  ext i j
  rw [actR_mul, genR_mul, sum_eq_single j.1, sum_eq_single j.2.1]
  · by_cases e : i.2.2 = j.2.2
    · simp only [genR, actR, e, and_self, if_true]
      have same (hg : gen (T i.1)ᶜ i.2.1 j.2.1 ≠ 0) :
          κ o (lift a i.2.1 j.2.2) i.1 j.1 = κ o (lift a j.2.1 j.2.2) i.1 j.1 :=
        h.reads o _ _ _ _ fun c hc => by unfold lift; rw [agree_of_gen hg c hc]
      by_cases hg : gen (T i.1)ᶜ i.2.1 j.2.1 = 0
      · by_cases hk : κ o (lift a i.2.1 j.2.2) i.1 j.1 = 0
        · rw [hg, hk, zero_mul, zero_mul]
        · rw [← h.keeps o _ _ _ hk, hg, zero_mul, mul_zero]
      · by_cases hk : κ o (lift a i.2.1 j.2.2) i.1 j.1 = 0
        · rw [← same hg, hk, zero_mul, mul_zero]
        · rw [← h.keeps o _ _ _ hk, same hg, mul_comm]
    · have e' : ¬ (j.2.1, i.2.2) = j.2 := fun u => e (congrArg Prod.snd u : (j.2.1, i.2.2).2 = j.2.2)
      simp [genR, actR, e, e']
  · intro D _ hD
    have : ¬ (D, i.2.2) = j.2 := fun u => hD (congrArg Prod.fst u)
    simp [actR, this]
  · simp
  · intro b _ hb; simp [genR, hb]
  · simp
/-- A step that acts on the first part, by matrices that the second part picks, loses norm. -/
theorem norm_blocks {E : Type} [Fintype E] (h : Local T κ) (m : E → DB C (Y × U)) (v : B × E → ℂ) (w : O → B × E → ℂ)
    (hw : ∀ o i, w o i = (κ o (m i.2) *ᵥ fun b => v (b, i.2)) i.1) : ∑ o, len (w o) ^ 2 ≤ len v ^ 2 := by
  simp only [len_sq, hw, Fintype.sum_prod_type_right]
  rw [sum_comm]
  refine sum_le_sum fun e _ => ?_
  simpa only [len_sq] using h.norm (m e) fun b => v (b, e)
theorem on_actI (h : Local T κ) (m : ℕ) (o : O) (ω : Ideal B C Y U → ℂ) (hω : On (Good T m) ω) :
    On (Good T m) (actI (κ o) *ᵥ ω) := by
  intro i hi
  rw [actI_vec] at hi
  obtain ⟨b, _, hb⟩ := exists_ne_zero_of_sum_ne_zero hi
  have g := hω _ (right_ne_zero_of_mul hb)
  unfold Good at g ⊢
  rw [h.keeps o _ _ _ (left_ne_zero_of_mul hb)]
  exact g
end Walk
open Classical _root_.Quantum.Deep.Walk in
theorem algebra : Algebra := fun _ _ _ _ _ _ _ _ _ _ _ _ a T m _ =>
  ⟨genR_skew T, genI_skew T m, genR_split T, genR_commute T, fun _ => actR_iota a _, fun _ => emb_actF a _, len_emb,
    fun h => ⟨actR_commute a h, fun v => norm_blocks h (fun e => lift a e.1 e.2) v _ fun _ => actR_vec a _ v,
      fun v => norm_blocks h id v _ fun _ => actI_vec _ v, on_actI h m⟩⟩
end Quantum.Deep
