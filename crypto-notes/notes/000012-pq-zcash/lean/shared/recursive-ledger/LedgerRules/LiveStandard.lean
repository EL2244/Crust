import LedgerRules.LiveEnd
import LedgerRules.QuadSlotGames
/-! The standard parameters: C = 4, empty slot, lag 511, window 2. -/
namespace LedgerRules.ChainCircuits
open Safe List
theorem live4 : Par.stdFour.Live := ⟨rfl, by decide, by decide, by decide⟩
/-- so gamesQuad and bytesQuad apply -/
theorem quadOk_live {cv R} : Par.stdFour.QuadOk false cv 13 8 R := ⟨stdFour_ok, live4, by simp only [hQuad]; decide, by decide⟩
abbrev dial4 (R : Nat → Nat) (r : Fin 64) (t : Nat) : Dial := ⟨.stdFour, 13, 8, R t, r, none⟩
theorem dials4 (R r) : DialOk .stdFour (dial4 R r) := ⟨⟨stdFour_ok, by decide⟩, fun _ => ⟨stdFour_ok, Nat.lt_trans r.2 (by decide)⟩⟩
/-- the dial premises wi, hm, wd of whole_live -/
theorem dials4_live (net chid pk Kp R r t) : let F := famQ net chid pk Kp 4 (dials4 R r)
    (F.at' t).Wide ∧ (F.at' t).C ≤ (dial4 R r t).m ∧ ∀ u, (dial4 R r u).p.room ≤ wideQuad .stdFour false (dial4 R r t).d :=
  ⟨⟨by show Par.stdFour.branch.toNat < _; decide, by show 32 - 12 ≤ 24; decide, by show 65536 < _; decide⟩, by show 4 ≤ 8; decide,
    fun _ => by show 65536 ≤ wideQuad .stdFour false 13; decide⟩
/-- a form lives 3,584 blocks or more; 4,095 rows carry four inputs 1,023 epochs and one input 4,095 -/
theorem life4 (n t : Nat) (h : t < n + 3584) : t < (Par.stdFour.x n + 2) * Par.stdFour.E := by
  show t < ((n - 1 - 511) / 4096 + 2) * 4096; omega
theorem age4 {k a : Nat} (h : a ≤ 1023 ∨ k = 1 ∧ a ≤ 4095) : min 4 k * a ≤ 4095 := by
  obtain h | ⟨rfl, h⟩ := h
  · exact Nat.le_trans (Nat.mul_le_mul (Nat.min_le_left ..) h) (by decide)
  · simpa using h
end LedgerRules.ChainCircuits
