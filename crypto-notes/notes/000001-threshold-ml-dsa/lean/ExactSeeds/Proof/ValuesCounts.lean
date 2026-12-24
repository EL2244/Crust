import ExactSeeds.Proof.ValuesTools
/-! # The zone has one value in each class modulo the prime, and the counts of passing values -/
noncomputable section
namespace ExactSeeds.Proof
open Classical Finset Common

/-- Each run of 1,021 consecutive integers meets each class modulo 1,021. -/
theorem exists_rep (lo : ℤ) (x : Fp) : ∃ a : ℤ, lo ≤ a ∧ a < lo + 1021 ∧ (a : Fp) = x := by
  have : (x - lo).val < 1021 := ZMod.val_lt _
  exact ⟨lo + (x - lo).val, by omega, by omega, by
    rw [Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val, add_sub_cancel]⟩
theorem dvd_of_castP {a b : ℤ} (h : (a : Fp) = b) : (1021 : ℤ) ∣ b - a :=
  (ZMod.intCast_eq_intCast_iff_dvd_sub a b 1021).1 h

theorem zoneW (α : ZMod 16) (x : Fp) : ∃! w : Fq, top w = α ∧ kindW w = .live ∧ (distW w : Fp) = x := by
  obtain ⟨a, a0, a1, rfl⟩ := exists_rep (-509) x
  obtain ⟨k, hk⟩ : ∃ k : ℤ, 0 ≤ a ∧ k = a ∨ a < 0 ∧ k = a + 523776 := by
    by_cases h : 0 ≤ a
    · exact ⟨_, .inl ⟨h, rfl⟩⟩
    · exact ⟨_, .inr ⟨by omega, rfl⟩⟩
  have v : Valid α k := .inl (by omega)
  have e := kappa_point v
  have d := distW_cases (point α k)
  refine ⟨point α k, ⟨top_point v, kindW_live.2 (by omega), congrArg _ (by omega)⟩, fun w ⟨h1, h2, h3⟩ => ?_⟩
  have d' := distW_cases w
  have := dvd_of_castP h3
  rw [kindW_live] at h2
  exact (eq_point_iff v).2 ⟨h1, by omega⟩
theorem zoneY (x : Fp) : ∃! y : ℤ, -524287 ≤ y ∧ y ≤ 524288 ∧ kindY y = .live ∧ (distY y : Fp) = x := by
  obtain ⟨a, a0, a1, rfl⟩ := exists_rep (-508) x
  obtain ⟨y, hy⟩ : ∃ y : ℤ, 0 < a ∧ y = a - 524288 ∨ a ≤ 0 ∧ y = a + 524288 := by
    by_cases h : 0 < a
    · exact ⟨_, .inl ⟨h, rfl⟩⟩
    · exact ⟨_, .inr ⟨by omega, rfl⟩⟩
  have d := distY_cases y
  refine ⟨y, ⟨by omega, by omega, (kindY_live (by omega) (by omega)).2 (by omega), congrArg _ (by omega)⟩,
    fun y' ⟨h0, h1, h2, h3⟩ => ?_⟩
  have d' := distY_cases y'
  have := dvd_of_castP h3
  rw [kindY_live h0 h1] at h2
  omega
theorem zone : Zone := ⟨zoneW, zoneY⟩

theorem card_farW (α : ZMod 16) : #{w : Fq | top w = α ∧ kindW w = .far} = 523776 - 1024 := by
  simp only [kindW_far, ← mem_Icc]
  rw [card_kappa α _ fun k hk => .inl (by rw [mem_Icc] at hk; omega), Int.card_Icc]; rfl
theorem card_nearW (α : ZMod 16) {e : ℤ} (he : |e| ≤ 196) :
    #{w : Fq | top w = α ∧ kindW w ≠ .far ∧ ¬ Refused (leakAt (kindW w) (distW w) e)} = 631 := by
  have he' := abs_le.1 he
  have key (w : Fq) : (kindW w ≠ .far ∧ ¬ Refused (leakAt (kindW w) (distW w) e)) ↔
      kappa w ∈ Icc (197 - e) 511 ∪ Icc 523264 (523579 - e) := by
    rw [passW_iff w he, Ne, kindW_far, mem_union, mem_Icc, mem_Icc]; omega
  simp only [key]
  rw [card_kappa α _ fun k hk => .inl (by rw [mem_union, mem_Icc, mem_Icc] at hk; omega),
    card_union_of_disjoint (disjoint_left.2 fun k a b => by rw [mem_Icc] at a b; omega), Int.card_Icc, Int.card_Icc]
  omega
theorem card_farY : #{y ∈ Icc (-524287 : ℤ) 524288 | kindY y = .far} = 1048576 - 1024 := by
  rw [show ({y ∈ Icc (-524287 : ℤ) 524288 | kindY y = .far} : Finset ℤ) = Icc (-523775) 523776 from ext fun y => ?_,
    Int.card_Icc]
  · rfl
  · rw [mem_filter, mem_Icc, mem_Icc]
    exact ⟨fun ⟨h, k⟩ => (kindY_far h.1 h.2).1 k, fun h => ⟨by omega, (kindY_far (by omega) (by omega)).2 h⟩⟩
theorem card_nearY {e : ℤ} (he : |e| ≤ 196) :
    #{y ∈ Icc (-524287 : ℤ) 524288 | kindY y ≠ .far ∧ ¬ Refused (leakAt (kindY y) (distY y) e)} = 631 := by
  have he' := abs_le.1 he
  rw [show ({y ∈ Icc (-524287 : ℤ) 524288 | kindY y ≠ .far ∧ ¬ Refused (leakAt (kindY y) (distY y) e)} : Finset ℤ) =
      Icc (-524091 - e) (-523776) ∪ Icc 523777 (524091 - e) from ext fun y => ?_,
    card_union_of_disjoint (disjoint_left.2 fun k a b => by rw [mem_Icc] at a b; omega), Int.card_Icc, Int.card_Icc]
  · omega
  · rw [mem_filter, mem_union, mem_Icc, mem_Icc, mem_Icc]
    by_cases h : -524287 ≤ y ∧ y ≤ 524288
    · rw [passY_iff h.1 h.2 he, Ne, kindY_far h.1 h.2]; omega
    · exact iff_of_false (fun x => h x.1) (by omega)
theorem passing : Passing := fun _ he => ⟨fun α => ⟨card_farW α, card_nearW α he⟩, card_farY, card_nearY he⟩
end ExactSeeds.Proof
