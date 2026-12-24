import ExactSeeds.Proof.KeptPlan
/-! # The values that show one look

A far value with high bits `a` is `a G + γ₂ - κ` for a `κ` in `[512, G - 513]`, so these values form an interval. -/
noncomputable section
namespace ExactSeeds.Proof.Kept
open Classical Finset Common Common.Regularity Common.Regularity.Ring

theorem both_int (j : ℤ) :
    both (j : Fq) = if (4190208 - 16 * j) % 8380417 = 8380416 then -1 else (4190208 - 16 * j) % 8380417 := by
  have e : ((4190208 : Fq) - 16 * (j : Fq)) = ((4190208 - 16 * j : ℤ) : Fq) := by push_cast; rfl
  simp only [both, e, ZMod.val_intCast]
  norm_num [q]

theorem far_iff (w : Fq) : kindW w = .far ↔ both w ≠ -1 ∧ 512 ≤ both w / 16 ∧ both w / 16 ≤ 523263 := by
  have h : -1 ≤ both w ∧ both w < 8380416 := by
    rw [← ZMod.intCast_zmod_cast w, both_int]
    split_ifs <;> omega
  have e : kindW w = .far ↔ both w ≠ -1 ∧ ¬(-509 ≤ distW w ∧ distW w ≤ 511) ∧ ¬(-512 ≤ distW w ∧ distW w ≤ -510) := by
    unfold kindW
    split_ifs with h1 h2 h3
    · exact iff_of_false id fun h => h.1 h1
    · exact iff_of_false id fun h => h.2.1 h2
    · exact iff_of_false id fun h => h.2.2 h3
    · exact iff_of_true rfl ⟨h1, h2, h3⟩
  rw [e, distW, kappa, G]
  generalize both w = x at *
  split_ifs <;> omega

theorem top_iff (w : Fq) (a : ZMod 16) : top w = a ↔ both w % 16 = a.val := by
  have h := a.val_lt
  conv_lhs => rw [top, ← ZMod.natCast_zmod_val a, ← Int.cast_natCast, ZMod.intCast_eq_intCast_iff']
  push_cast
  omega

theorem look_none (w : Fq) (a : ZMod 16) : look w = (a, none) ↔ top w = a ∧ kindW w = .far := by
  simp only [look, Prod.mk.injEq]
  split_ifs with h <;> simp [h]

theorem piece_none (a : ZMod 16) : piece (a, none) = span (a.val * 523776 - 261375) 522752 := by
  ext w
  have ha := a.val_lt
  rw [piece, mem_filter, look_none, top_iff, far_iff, mem_span]
  simp only [mem_univ, true_and]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨a.val * 523776 + 261888 - both w / 16, by omega, by push_cast; omega, ?_⟩
    obtain ⟨j, rfl⟩ := ZMod.intCast_surjective w
    rw [both_int] at h1 h2 h3 h4 ⊢
    rw [ZMod.intCast_eq_intCast_iff']
    simp only [q, Nat.cast_ofNat]
    split_ifs at h1 h2 h3 h4 ⊢ <;> omega
  · rintro ⟨j, h1, h2, rfl⟩
    push_cast at h2
    have e : (4190208 - 16 * j) % 8380417 = 4190208 - 16 * j + 8380417 * a.val := by
      rw [← Int.add_mul_emod_self_left _ 8380417 a.val]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    rw [both_int, e]
    split_ifs <;> omega

theorem piece_some (a : ZMod 16) (w : Fq) : piece (a, some w) ⊆ {w} := by
  intro x hx
  have h := congrArg Prod.snd (mem_filter.1 hx).2
  simp only [look] at h
  split_ifs at h
  exact mem_singleton.2 (Option.some.inj h)

theorem cells : Cells := ⟨fun a => ⟨_, piece_none a⟩, piece_some⟩

/-- No look is shown by more than 522,752 values. -/
theorem card_piece_le (c : Look) : #(piece c) ≤ 522752 := by
  obtain ⟨a, _ | w⟩ := c
  · rw [piece_none, card_span _ (by norm_num [q])]
  · exact (card_le_card (piece_some a w)).trans (by rw [card_singleton]; norm_num)

end ExactSeeds.Proof.Kept
