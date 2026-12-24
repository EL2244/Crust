import Gyre.Party.Witness.Premises
import Gyre.Party.Statement.Wide
/-! # The premises of the claim on bytes with wide masks can hold together -/
noncomputable section
namespace Gyre.Party.Bridge.Witness
open Common Gyre.Engine Classical Finset

/-- `T` of `N` with `f` corrupt parties, `r` rows, and the rows that the code deals with wide masks. -/
def wideSetup (N T f r : ℕ) : Setup := ⟨N, T, f, r, 2 ^ 30, {j | j.val < f},
  fun B m => B.elim ((2944 + 11544) ⌈/⌉ (T - f)) fun B => (2944 + B * (suiteOf true).len) ⌈/⌉ (m - f)⟩
theorem codedFor {N T f r : ℕ} (few : f < T) (room : 2944 + 64 * 155759 ≤ (T - f) * r) : CodedFor true (wideSetup N T f r) :=
  ⟨fun _ => rfl, fun _ _ => rfl, fun B hB m (lo : T ≤ m) _ => by
    have : (T - f) * r ≤ (m - f) * r := Nat.mul_le_mul_right _ (by omega)
    refine ⟨(ceilDiv_le_iff_le_mul (show 0 < T - f by omega)).2 (show 2944 + 11544 ≤ (T - f) * r by omega), ?_⟩
    exact (ceilDiv_le_iff_le_mul (show 0 < m - f by omega)).2
      ((Nat.add_le_add_left (Nat.mul_le_mul_right 155759 hB) _).trans (room.trans this))⟩
/-- 17 of 25 with eight corrupt parties, and the adversary that makes two moves. -/
theorem wide_met : ∃ enc₀, WidePremises (wideSetup 25 17 8 (2 ^ 21)) sized enc₀ idle (2 ^ 128) (2 ^ 40) (2 ^ 60) (2 ^ 44) 6 := by
  obtain ⟨e, he⟩ := encodes (wideSetup 25 17 8 (2 ^ 21)) sized
  obtain ⟨_, -, -, -, -, -, sizes, -, a, q, m, l⟩ := met
  exact ⟨e, he, ⟨by decide, by decide, by decide, by decide⟩, codedFor (by norm_num) (by norm_num), by decide, by decide, sizes, bounded, a, q, m, l⟩
/-- The rows of the setup for short masks are too few for wide masks. -/
theorem tooFew : ¬ CodedFor true (wideSetup 25 17 8 (2 ^ 20)) := fun h => absurd (h.2.2 64 le_rfl 17 le_rfl (by decide)).2 (by decide)
end Gyre.Party.Bridge.Witness
