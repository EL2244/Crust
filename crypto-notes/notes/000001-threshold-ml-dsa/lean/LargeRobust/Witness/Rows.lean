import LargeRobust.Statement.Claims
import LargeFew.Witness.Wire.Rings

/-! # The premises are met at the printed sizes -/
noncomputable section
namespace LargeRobust.Witness
open Common SeedEngine Finset Function Classical
open MoulinTables (Row)
open LargeTables (Profile)
open LargeFew.Witness (exists_galois field_points card_field card_first)

/-- N holders, f corrupt, T signers and panels of T₁ and T₂. -/
structure Size where (N f T T₁ T₂ : ℕ)
/-- The panels are the first holders, the widths are the least ones, the ranking is Moulin's, and a coin has 256 bits. -/
abbrev row (s : Size) : Profile where
  N := s.N
  f := s.f
  T := s.T
  T₁ := s.T₁
  T₂ := s.T₂
  chain := false
  wide _ _ := {t | t.val < s.T₁}
  narrow _ _ := {t | t.val < s.T₂}
  dev := (√((Row.three.smooth₁ + 32 * 1183 ^ 2) / (s.T₁ - s.f : ℕ)), √((Row.three.smooth₂ + 1200 ^ 2) / (s.T₂ - s.f : ℕ)))
  rank := Moulin.ranked
  Toss := ZMod (2 ^ 256)
theorem row_ok {s : Size} (a : s.N + s.f < 2 * s.T) (b : s.N ≤ 255) (c : s.f < s.T₁) (d : s.f < s.T₂) (e : s.T₁ ≤ s.N) (g : s.T₂ ≤ s.N) : (row s).Ok := by
  have s1 : 0 ≤ Row.three.smooth₁ := by unfold Row.smooth₁; positivity
  have s2 : 0 ≤ Row.three.smooth₂ := by unfold Row.smooth₂; positivity
  have w {x : ℝ} {m : ℕ} (hx : 0 ≤ x) (hm : 0 < m) : x ≤ m * √(x / m) ^ 2 := by
    rw [Real.sq_sqrt (by positivity), mul_div_cancel₀ _ (by positivity)]
  exact ⟨a, ⟨b.trans (by norm_num), c, d⟩, fun _ => ⟨fun _ => card_first e, fun _ => card_first g⟩,
    ⟨Real.sqrt_nonneg _, Real.sqrt_nonneg _, w (by positivity) (Nat.sub_pos_of_lt c), w (by positivity) (Nat.sub_pos_of_lt d)⟩, MoulinTables.Honest.ranked_injective⟩
/-- A Galois ring with eight digits modulo 2^64 with its trace, and the field of 256 elements, serve up to 255 holders. -/
theorem exists_wires (p : Profile) (h : p.N ≤ 255) : ∃ W : Wires p, (W.pts.Slot W.slot ∧ W.ptsE.Slot W.slotE) ∧ W.tr W.one = 1 ∧
    Fintype.card W.F = 2 ^ 512 ∧ Nat.card W.E = 256 := by
  obtain ⟨R, g⟩ := exists_galois 8 0 (by norm_num)
  obtain ⟨u, hu⟩ := g.one
  have le : Fintype.card (Option p.Party) ≤ 2 ^ 8 := by simp; omega
  obtain ⟨x, hx⟩ := g.points (by norm_num) _ le
  let _ := Fintype.ofFinite (GaloisField 2 8)
  obtain ⟨y, hy⟩ := field_points _ (GaloisField 2 8) (card_field (n := 8) (by norm_num) ▸ le)
  refine ⟨⟨R.P, ⟨fun j => x (some j), fun _ _ e => hx _ _ (by simpa using e)⟩, x none, R.tr.toAddMonoidHom, u, GaloisField 2 8,
    ⟨fun j => y (some j), fun _ _ e => hy _ _ (by simpa using e)⟩, y none⟩, ⟨fun _ => hx _ _ nofun, fun _ => hy _ _ nofun⟩, hu, ?_, GaloisField.card 2 8 (by norm_num)⟩
  show Fintype.card R.P = _
  rw [Fintype.card_congr R.digits.equivFun.toEquiv, Fintype.card_fun, ZMod.card, Fintype.card_fin, ← pow_mul]
/-- 17 of 25, 34 of 50, 67 of 100 and 134 of 200. At the first three sizes one pair of panels is that of the calm row, and one fits N - f preparers. -/
def sizes : List Size := [⟨25, 8, 17, 13, 19⟩, ⟨25, 8, 17, 13, 17⟩, ⟨50, 16, 34, 25, 36⟩, ⟨50, 16, 34, 25, 34⟩, ⟨100, 33, 67, 50, 68⟩, ⟨100, 33, 67, 50, 67⟩,
  ⟨200, 66, 134, 111, 133⟩]
/-- **The premises hold** at these sizes, for each set C⁺ of f holders and each corrupt set inside it, and such sets exist. -/
theorem rows : ∀ s ∈ sizes, ∃ W : Wires (row s), Fintype.card W.F = 2 ^ 512 ∧ Nat.card W.E = 256 ∧ (∃ C' : Finset (row s).Party, #C' = s.f) ∧
    ∀ C C' : Finset (row s).Party, C ⊆ C' → #C' = s.f → Bounded W C C' := by
  intro s hs
  have b : s.N + s.f < 2 * s.T ∧ s.N ≤ 255 ∧ s.f < s.T₁ ∧ s.f < s.T₂ ∧ s.T₁ ≤ s.N ∧ s.T₂ ≤ s.N ∧ 3 * s.f < s.N ∧ 2 * s.f < s.T ∧ s.T ≤ s.N - s.f := by
    simp only [sizes, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  obtain ⟨W, slot, one, c, d⟩ := exists_wires (row s) b.2.1
  exact ⟨W, c, d, ⟨_, card_first (show s.f ≤ s.N by omega)⟩, fun C C' sub e =>
    ⟨⟨row_ok b.1 b.2.1 b.2.2.1 b.2.2.2.1 b.2.2.2.2.1 b.2.2.2.2.2.1, rfl, b.2.2.2.2.2.2, slot, one⟩, sub, e⟩⟩

end LargeRobust.Witness
