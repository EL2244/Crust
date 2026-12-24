import MoulinCores.Statement.Engine.Numbers

/-! # The caps in numbers, at the row 17 of 25 -/
noncomputable section
namespace MoulinCores.Run.Witness
open Common SeedEngine Frame

/-- **The caps leave room.** With 25 holders, 34 blocks, batches of 128 and trees of 20 layers, `2^127` calls of the engine's hash, `2^127` calls of
`Hash` and `2^114` other moves meet both caps of `NumbersOnEngine`. A move counts as 5,462 calls of the engine's hash and 4,610 calls of the game. -/
theorem caps_met {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} (X : F.Rules C C') (holders : p.N = 25)
    (blocks : p.slots = 34) (most : F.most = 128) (deep : F.deep = 20) :
    Capped X (2 ^ 127) (2 ^ 114) ∧ 2 ^ 127 + F.perMove * 2 ^ 114 ≤ 2 ^ 128 ∧ F.perMove = 4610 ∧ X.profile.width = 4379 ∧
      ∀ h m, (⟨h, m, m, m, 0⟩ : Setting.Counts).calls (F.setting C C') = h + 5462 * m := by
  have calls (h m) : (⟨h, m, m, m, 0⟩ : Setting.Counts).calls (F.setting C C') = h + 5462 * m := by
    show h + (2 + (Fintype.card (Fin p.N) + 1) * parts F.deep) * m = _
    rw [Fintype.card_fin, holders, deep]; rfl
  have width : X.profile.width = 4379 := by show p.N + F.most * p.slots + 2 = _; rw [holders, blocks, most]
  have move : F.perMove = 4610 := by rw [perMove, blocks, most]
  exact ⟨⟨by rw [calls]; norm_num, by norm_num, by rw [width]; norm_num⟩, by rw [move]; norm_num, move, width, calls⟩

/-- **How many moves fit.** With 25 holders, 34 blocks, batches of 128 and trees of 20 to 23 layers, `2^127`
calls of each hash and `2^114` other moves meet both caps of `NumbersOnEngine`. The cap on calls of the engine's hash admits fewer than `2^116` moves, so the
cap of `2^120` moves is not reached. -/
theorem caps_reach {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} (X : F.Rules C C') (holders : p.N = 25)
    (blocks : p.slots = 34) (most : F.most = 128) (low : 20 ≤ F.deep) (high : F.deep ≤ 23) :
    (Capped X (2 ^ 127) (2 ^ 114) ∧ 2 ^ 127 + F.perMove * 2 ^ 114 ≤ 2 ^ 128) ∧ ∀ h m, Capped X h m → m < 2 ^ 116 := by
  have calls (h m) : (⟨h, m, m, m, 0⟩ : Setting.Counts).calls (F.setting C C') = h + (2 + (25 + 1) * parts F.deep) * m := by
    show h + (2 + (Fintype.card (Fin p.N) + 1) * parts F.deep) * m = _
    rw [Fintype.card_fin, holders]
  have range : 210 ≤ parts F.deep ∧ parts F.deep ≤ 276 := by
    generalize F.deep = d at low high
    interval_cases d <;> decide
  have width : X.profile.width = 4379 := by show p.N + F.most * p.slots + 2 = _; rw [holders, blocks, most]
  have move : F.perMove = 4610 := by rw [perMove, blocks, most]
  refine ⟨⟨⟨by rw [calls]; omega, by norm_num, by rw [width]; norm_num⟩, by rw [move]; norm_num⟩, fun h m cap => ?_⟩
  have all := cap.1
  have each := Nat.mul_le_mul_right m (show 5462 ≤ 2 + (25 + 1) * parts F.deep by omega)
  rw [calls] at all
  omega

end MoulinCores.Run.Witness
