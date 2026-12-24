import Block.Joined.Layout.Rounds
/-! # Some streams hold any public signs -/
noncomputable section
namespace Block.Joined.Path
open Classical Function Block.Joined.Layout
open MoulinTracked.Lines (p18)

theorem signAt_inj : Injective (uncurry signAt) := by
  rintro ⟨l, k⟩ ⟨l', k'⟩ e
  have hl : l.val < 670400 := l.2
  have hl' : l'.val < 670400 := l'.2
  have hk := k.2
  have hk' := k'.2
  simp only [uncurry, signAt, show p18.skip = (446906, 82) from rfl, Prod.mk.injEq, Fin.ext_iff, Fin.val_ofNat] at e ⊢
  norm_num at e
  split_ifs at e <;> omega
theorem streams (A : p18.Public) : ∃ y, signsOf y = A := by
  let bit (a i) (b : Fin 8) : Bool := if h : ∃ x, uncurry signAt x = (a, i, b) then !A h.choose.1 h.choose.2 else false
  refine ⟨fun a i => ⟨Nat.ofBits (bit a i), Nat.ofBits_lt_two_pow _⟩, funext₂ fun l k => ?_⟩
  have h : ∃ x, uncurry signAt x = ((signAt l k).1, (signAt l k).2.1, (signAt l k).2.2) := ⟨(l, k), rfl⟩
  simp only [signsOf, Nat.testBit_ofBits_lt _ _ (signAt l k).2.2.2, Fin.eta, bit, dif_pos h, Bool.not_not]
  rw [signAt_inj (a₂ := (l, k)) h.choose_spec]
end Block.Joined.Path
