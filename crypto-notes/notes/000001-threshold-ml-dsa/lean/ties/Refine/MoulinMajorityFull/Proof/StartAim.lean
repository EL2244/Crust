import Refine.MoulinMajorityFull.Proof.AbsLine
namespace Refine.MoulinMajorityFull.StartAim

theorem up_le (p c : ℕ) : upTo p c ≤ c + 3 := by unfold upTo; omega
theorem calls (h : Host) (p : ℕ) (hc : h.calls + 3 < 2 ^ 64) : (h.aim p).calls = upTo p h.calls :=
  Nat.mod_eq_of_lt (lt_of_le_of_lt (up_le p h.calls) hc)
theorem gives (h : Host) (p : ℕ) : (h.aim p).Gives ↔ h.Gives := Iff.rfl
theorem gives2 (h : Host) (p : ℕ) : (h.aim p).fresh.2.Gives ↔ h.fresh.2.Gives := by
  unfold Host.fresh; dsimp only
  by_cases hg : h.Gives
  · rw [if_pos hg, if_pos ((gives h p).2 hg)]; exact Iff.rfl
  · rw [if_neg hg, if_neg (mt (gives h p).1 hg)]; exact Iff.rfl
theorem second (h : Host) : (h.aim 0).fresh.2.aim 1 = (h.aim 0).fresh.2 := by
  have e : (h.aim 0).fresh.2.calls = (upTo 0 h.calls % 2 ^ 64 + 1) % 2 ^ 64 := by
    unfold Host.fresh; dsimp only; split <;> rfl
  have e2 : upTo 1 (h.aim 0).fresh.2.calls % 2 ^ 64 = (h.aim 0).fresh.2.calls := by
    rw [e]; unfold upTo; omega
  unfold Host.aim at e2 ⊢
  rw [e2]
end Refine.MoulinMajorityFull.StartAim
