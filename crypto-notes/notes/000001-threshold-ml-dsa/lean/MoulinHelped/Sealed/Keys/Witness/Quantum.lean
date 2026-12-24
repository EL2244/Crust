import MoulinHelped.Sealed.Keys.Claims
/-! # Room for the quantum form -/
noncomputable section
namespace MoulinHelped.Sealed.Keys
open MoulinMajority Classical Finset Function Common Common.Threshold Common.Hop

/-- Two committees of 128 machines, at 64 of 128 with f = 63. -/
def broad : Setup := ⟨256, 2 ^ 62, 1, 2 ^ 64, 1, 2 ^ 64, ∅, fun j => j.val / 128, fun j => j.val % 128 + 1, fun _ => 64, fun _ => .c32, fun _ => 63⟩
theorem broad_ok : broad.Ok := by
  refine ⟨fun j => ⟨Nat.le_add_left .., Nat.mod_lt _ (by decide)⟩, fun ρ => ⟨fun a ha b hb h => ?_, (card_le_card inter_subset_right).trans (Nat.zero_le _), ?_⟩⟩
  · have ha' : a.val / 128 = ρ := (mem_filter.1 ha).2
    have hb' : b.val / 128 = ρ := (mem_filter.1 hb).2
    have : a.val < b.val := h
    show a.val % 128 + 1 < b.val % 128 + 1
    omega
  · by_cases h : ρ < 2
    · refine .inr ⟨⟨show 1 ≤ 63 by decide, show 63 < 64 by decide⟩, ?_, rfl⟩
      let f (k : Fin 127) : Party broad := ⟨128 * ρ + k, by show _ < 256; omega⟩
      have : #(univ.image f) = 127 := by
        rw [card_image_of_injective _ fun a b e => Fin.ext (by have := congrArg Fin.val e; simp only [f] at this; omega), card_univ, Fintype.card_fin]
      exact this.ge.trans (card_le_card fun j m => by
        obtain ⟨k, -, rfl⟩ := mem_image.1 m
        exact mem_filter.2 ⟨mem_univ _, by show (128 * ρ + k) / 128 = ρ; omega⟩)
    · refine .inl (eq_empty_of_forall_notMem fun j hj => h ?_)
      have : j.val / 128 = ρ := (mem_filter.1 hj).2
      have : j.val < 256 := j.2
      omega
set_option exponentiation.threshold 1024 in
theorem roomy_quantum : RoomyQuantum := by
  have root {x : ℝ} {k : ℕ} (h : x ≤ (1 / 2 ^ k) ^ 2) : √x ≤ 1 / 2 ^ k := Real.sqrt_le_iff.2 ⟨by positivity, h⟩
  refine ⟨broad, rfl, by decide, by decide, ⟨⟨broad_ok, by decide, by decide, by decide⟩, ⟨by decide, by decide, by decide, by norm_num [moves]⟩, by norm_num [own, broad]⟩, ?_, ?_⟩
  · unfold rootTerm own secrets
    dsimp only [Gains.quantum, broad]
    refine le_trans (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (root (k := 130) ?_) zero_le_two) (by norm_num))
      (mul_le_mul_of_nonneg_left (root (k := 48) ?_) zero_le_two)) (root (k := 99) ?_ |>.trans_eq' rfl)) (mul_le_mul_of_nonneg_left (root (k := 112) ?_) zero_le_two)) ?_ <;> norm_num
  · have : √(2 * (1 * (2 : ℝ) ^ 32 + 1 * 2 ^ 64) * (1 * 2 ^ 128 + 1 * 2 ^ 64)) ≤ 2 ^ 97 := Real.sqrt_le_iff.2 ⟨by positivity, by norm_num⟩
    have e : (Gains.quantum (2 ^ 128) (2 ^ 32) (2 ^ 64)).collide 1 (own broad (2 ^ 54)) (1 / 2 ^ 512) ≤
        (2 * 2 ^ 97 + own broad (2 ^ 54)) ^ 2 * ((1 * 2 ^ 128 + 1 * 2 ^ 64 + own broad (2 ^ 54)) * (1 / 2 ^ 512)) := by
      simp only [Gains.quantum, Nat.cast_one, show max ((2 : ℝ) * 1 - 1) 0 = 1 by norm_num, Nat.cast_pow, Nat.cast_ofNat]
      gcongr
    unfold addedTerm
    refine le_trans (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add le_rfl e) le_rfl) le_rfl) le_rfl) le_rfl) ?_
    unfold own secrets
    dsimp only [Gains.quantum, broad]
    norm_num
end MoulinHelped.Sealed.Keys
