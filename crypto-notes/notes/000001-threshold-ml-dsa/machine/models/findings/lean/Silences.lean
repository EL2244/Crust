import Outage
import Examples
/-! Histories with honest silences exist, for each count, and the bound has the stated values. -/
namespace Moulin.Ident
open Classical

/-- From each history, one more set can fail by the silence of one honest signer. -/
theorem RunH.silence {N : Nat} {P : Params} {C : PSet N} (hT : 2 * P.f + 1 ≤ P.T) (hN : P.T ≤ N)
    (hf : card C ≤ P.f) (hC : card C ≤ P.e N) {s n h} (r : RunH P C s n h) : ∃ u, RunH P C u (n + 1) (h + 1) := by
  obtain ⟨pl, hc, hW⟩ := (never_bottom (wd := anyLate C) hT hN hf hC r.run).2
  obtain ⟨k, hp⟩ := hc.planOK
  have : ∃ x, pl.W x = true ∧ C x = false := Classical.byContradiction fun no => by
    have : card pl.W ≤ card C := card_mono fun x hx => by
      cases e : C x
      · exact absurd ⟨x, hx, e⟩ no
      · rfl
    omega
  obtain ⟨x, hx, hcx⟩ := this
  let fd : Finding N P.f := ⟨[x], [], emp, none⟩
  have so : Sound (anyLate C) pl fd :=
    ⟨fun y hy => by simp only [fd, List.mem_singleton] at hy; subst hy; exact ⟨hp.WS _ hx, rfl⟩,
      by simp [fd], by simp [fd, emp], by simp [fd]⟩
  have e : honestSilent C fd = 1 := by simp [honestSilent, fd, hcx]
  exact ⟨_, e ▸ RunH.finding fd r hc so (by simp [fd]) (Or.inl (by simp [fd])) (Notes.noList rfl)⟩

theorem values : (8 * ((majority 17).f + 2) + (majority 17).j0 25 + 1 = 85 ∧ 2 * 8 + 2 = 18) ∧
    (42 * ((majority 86).f + 2) + (majority 86).j0 128 + 1 = 1870 ∧ 2 * 42 + 2 = 86) ∧
    Phi ((majority 17).e 25) 8 + (majority 17).j0 25 / (17 - 2 * (majority 17).f) + 1 = 49 ∧
    Phi ((majority 86).e 128) 42 + (majority 86).j0 128 / (86 - 2 * (majority 86).f) + 1 = 956 := by decide

end Moulin.Ident
