import Sylvanite.Proof.Math.Oracle.Basic
/-! A uniform permutation extends `n` given pairs with probability at least `|B|^-n`. -/
open ENNReal
namespace Sylvanite
variable {B : Type} [Fintype B] [DecidableEq B]

private def ext (l : List (B × B)) : Finset (Equiv.Perm B) :=
  Finset.univ.filter fun π => ∀ e ∈ l, π e.1 = e.2

private theorem ext_cons {l : List (B × B)} {x y : B} (hx : x ∉ l.map Prod.fst)
    (hy : y ∉ l.map Prod.snd) : (ext l).card ≤ Fintype.card B * (ext ((x, y) :: l)).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun π => π x) (t := Finset.univ) (by simp)]
  refine (Finset.sum_le_card_nsmul _ _ (ext ((x, y) :: l)).card fun y' _ => ?_).trans_eq (by simp)
  refine Finset.card_le_card_of_injOn (fun π => Equiv.swap y' y * π) ?_
    fun _ _ _ _ h => mul_left_cancel h
  intro π hπ
  simp only [ext, Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and,
    Set.mem_ofPred_eq] at hπ ⊢
  obtain ⟨h, rfl⟩ := hπ
  intro e he
  rcases List.mem_cons.1 he with rfl | he
  · simp
  · rw [Equiv.Perm.mul_apply, h e he]
    refine Equiv.swap_apply_of_ne_of_ne (fun h' => hx ?_) fun h' => hy ?_
    · rw [← h e he] at h'
      exact List.mem_map.2 ⟨e, he, π.injective h'⟩
    · exact List.mem_map.2 ⟨e, he, h'⟩

private theorem card_le_ext (l : List (B × B)) (h₁ : (l.map Prod.fst).Nodup)
    (h₂ : (l.map Prod.snd).Nodup) :
    Fintype.card (Equiv.Perm B) ≤ Fintype.card B ^ l.length * (ext l).card := by
  induction l with
  | nil => simp [ext]
  | cons e l ih =>
    rw [List.map_cons, List.nodup_cons] at h₁ h₂
    refine (ih h₁.2 h₂.2).trans ?_
    rw [List.length_cons, pow_succ, mul_assoc]
    exact Nat.mul_le_mul_left _ (ext_cons h₁.1 h₂.1)

theorem one_le_pr_extends (l : List (B × B)) (h₁ : (l.map Prod.fst).Nodup)
    (h₂ : (l.map Prod.snd).Nodup) :
    1 ≤ (Fintype.card B : ℝ≥0∞) ^ l.length *
      Pr (PMF.uniformOfFintype (Equiv.Perm B)) fun π => ∀ e ∈ l, π e.1 = e.2 := by
  classical
  have h := card_le_ext l h₁ h₂
  rw [Pr, PMF.toOuterMeasure_uniformOfFintype_apply, ← mul_div_assoc,
    ENNReal.le_div_iff_mul_le (.inl (by simp)) (.inl (by simp)), one_mul, Fintype.card_subtype]
  have : (Finset.univ.filter fun π : Equiv.Perm B => π ∈ {a : Equiv.Perm B | ∀ e ∈ l, a e.1 = e.2})
      = ext l := by ext; simp [ext]
  rw [this]
  exact_mod_cast h

end Sylvanite
