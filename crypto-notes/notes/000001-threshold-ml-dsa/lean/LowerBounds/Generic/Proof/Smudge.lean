import LowerBounds.Exact.Proof.View
/-! # Smudging: a short shift of a wide uniform noise is hard to see

Let `e` be uniform on `[-B, B]^m` and `a` an integer vector. For every test with values in `[0, 1]`, the mean on `e + a`
exceeds the mean on `e` by at most `Σ |a_ν| / (2B + 1)`: the two boxes differ in at most that share of their points. -/
noncomputable section
namespace LowerBounds.Generic
open Classical Finset
open scoped BigOperators

/-- The box `[-B, B]`. -/
def box1 (B : ℕ) : Finset ℤ := Icc (-(B : ℤ)) B

theorem card_box1 (B : ℕ) : (box1 B).card = 2 * B + 1 := by
  rw [box1, Int.card_Icc]; omega

theorem card_shift_sdiff (B : ℕ) (a : ℤ) : ((box1 B).map (addRightEmbedding a) \ box1 B).card ≤ a.natAbs := by
  have hsub : (box1 B).map (addRightEmbedding a) \ box1 B ⊆ Icc ((B : ℤ) + 1) (B + a) ∪ Icc (-(B : ℤ) + a) (-(B : ℤ) - 1) := by
    intro y hy
    simp only [mem_sdiff, mem_map, addRightEmbedding_apply, box1, mem_Icc] at hy
    obtain ⟨⟨x, ⟨hx1, hx2⟩, rfl⟩, hn⟩ := hy
    simp only [mem_union, mem_Icc]
    omega
  refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
  rw [Int.card_Icc, Int.card_Icc]
  omega

/-- The shift of the box by `a` differs from the box in at most `Σ |a_ν| (2B + 1)^(m - 1)` points. -/
theorem card_shift_box {m : ℕ} (B : ℕ) (a : Fin m → ℤ) :
    ((Fintype.piFinset fun ν => (box1 B).map (addRightEmbedding (a ν))) \ Fintype.piFinset fun _ => box1 B).card ≤
      ∑ ν, (a ν).natAbs * (2 * B + 1) ^ (m - 1) := by
  have hsub : (Fintype.piFinset fun ν => (box1 B).map (addRightEmbedding (a ν))) \ (Fintype.piFinset fun _ => box1 B) ⊆
      univ.biUnion fun ν => Fintype.piFinset (Function.update (fun μ => (box1 B).map (addRightEmbedding (a μ))) ν
        ((box1 B).map (addRightEmbedding (a ν)) \ box1 B)) := by
    intro y hy
    rw [mem_sdiff, Fintype.mem_piFinset, Fintype.mem_piFinset] at hy
    simp only [not_forall] at hy
    obtain ⟨h1, ν, hν⟩ := hy
    refine mem_biUnion.2 ⟨ν, mem_univ _, Fintype.mem_piFinset.2 fun μ => ?_⟩
    by_cases h : μ = ν
    · subst h; rw [Function.update_self]; exact mem_sdiff.2 ⟨h1 μ, hν⟩
    · rw [Function.update_of_ne h]; exact h1 μ
  refine (card_le_card hsub).trans ((card_biUnion_le).trans (sum_le_sum fun ν _ => ?_))
  rw [Fintype.card_piFinset, ← mul_prod_erase univ _ (mem_univ ν), Function.update_self]
  refine Nat.mul_le_mul (card_shift_sdiff B (a ν)) (le_of_eq ?_)
  rw [prod_congr rfl fun μ hμ => by rw [Function.update_of_ne (ne_of_mem_erase hμ), card_map, card_box1], prod_const,
    card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]

theorem shift_box_eq {m : ℕ} (B : ℕ) (a : Fin m → ℤ) :
    (Fintype.piFinset fun _ => box1 B).map (addRightEmbedding a) =
      Fintype.piFinset fun ν => (box1 B).map (addRightEmbedding (a ν)) := by
  ext y
  simp only [mem_map, Fintype.mem_piFinset, addRightEmbedding_apply]
  constructor
  · rintro ⟨x, hx, rfl⟩ ν; exact ⟨x ν, hx ν, rfl⟩
  · intro h
    choose x hx hxy using h
    exact ⟨x, hx, funext hxy⟩

/-- **Smudging.** -/
theorem smudge {m : ℕ} (B : ℕ) (a : Fin m → ℤ) (G : (Fin m → ℤ) → ℝ) (hG : ∀ u, 0 ≤ G u ∧ G u ≤ 1) :
    𝔼 e : Fin m → Fin (2 * B + 1), G (fun ν => ((e ν).val : ℤ) - B + a ν) ≤
      𝔼 e : Fin m → Fin (2 * B + 1), G (fun ν => ((e ν).val : ℤ) - B) + ∑ ν, ((a ν).natAbs : ℝ) / (2 * B + 1) := by
  have hφ : Function.Injective fun j : Fin (2 * B + 1) => ((j.val : ℤ) - B) := fun i j h => Fin.ext (by simp at h; omega)
  have hS : ∀ x, x ∈ box1 B ↔ ∃ j : Fin (2 * B + 1), ((j.val : ℤ) - B) = x := fun x => by
    simp only [box1, mem_Icc]
    constructor
    · intro h; exact ⟨⟨(x + B).toNat, by omega⟩, by simp; omega⟩
    · rintro ⟨j, rfl⟩; have := j.isLt; omega
  show 𝔼 e : Fin m → Fin (2 * B + 1), G ((fun ν => ((e ν).val : ℤ) - B) + a) ≤ _
  rw [LowerBounds.Exact.expect_pi hφ hS (fun y => G (y + a)), LowerBounds.Exact.expect_pi hφ hS G]
  set Bx := Fintype.piFinset fun _ : Fin m => box1 B
  have hc : (Bx.card : ℝ) = (2 * B + 1 : ℝ) ^ m := by
    rw [Fintype.card_piFinset, prod_const, card_box1, card_univ, Fintype.card_fin]; push_cast; ring
  have hpos : (0 : ℝ) < Bx.card := by rw [hc]; positivity
  rw [expect_eq_sum_div_card, expect_eq_sum_div_card]
  have hsum : ∑ y ∈ Bx, G (y + a) = ∑ z ∈ Bx.map (addRightEmbedding a), G z := by
    rw [sum_map]; rfl
  have key : ∑ z ∈ Bx.map (addRightEmbedding a), G z ≤ ∑ y ∈ Bx, G y + ((Bx.map (addRightEmbedding a) \ Bx).card : ℝ) := by
    rw [← sum_inter_add_sum_sdiff (Bx.map (addRightEmbedding a)) Bx G]
    refine add_le_add (sum_le_sum_of_subset_of_nonneg inter_subset_right fun y _ _ => (hG y).1) ?_
    calc ∑ z ∈ Bx.map (addRightEmbedding a) \ Bx, G z ≤ ∑ _z ∈ Bx.map (addRightEmbedding a) \ Bx, (1 : ℝ) :=
          sum_le_sum fun z _ => (hG z).2
      _ = _ := by rw [sum_const, nsmul_eq_mul, mul_one]
  have hcard := card_shift_box B a
  rw [← shift_box_eq] at hcard
  rw [hsum, div_le_iff₀ hpos, add_mul, div_mul_cancel₀ _ hpos.ne']
  refine key.trans (add_le_add le_rfl ?_)
  calc ((Bx.map (addRightEmbedding a) \ Bx).card : ℝ) ≤ ∑ ν, ((a ν).natAbs : ℝ) * (2 * B + 1) ^ (m - 1) := by
        exact_mod_cast hcard
    _ = (∑ ν, ((a ν).natAbs : ℝ) / (2 * B + 1)) * Bx.card := by
        rw [hc, sum_mul]
        refine sum_congr rfl fun ν _ => ?_
        have hm : m = (m - 1) + 1 := by have := ν.isLt; omega
        rw [hm, pow_succ, Nat.add_sub_cancel]
        field_simp

end LowerBounds.Generic
