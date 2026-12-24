import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.CoreFallAmong
import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.CoreFallGame
/-! # A fall: each session keeps a good signer -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Adaptive.Sessions
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
variable {G : Setup} {V α β : Type} {D : Form G V} {w : Both D} {m : ℕ} {j : Party G}
namespace Both
/-- A party that is not corrupt in the log after the fall stands. -/
theorem Falls.stands (h : w.Falls m j) {i} : (w.S.log.add (.corrupt j)).Corrupt i ↔ i ∈ w.s.vault.fallen ++ [j] := by
  let _ := at' w.s.vault.fallen
  rw [List.mem_append, List.mem_singleton, ← mem_at, ← h.inv.static.bad, ← h.inv.static.log, or_comm]
  exact List.mem_cons.trans (or_congr_left ⟨fun e => by cases e; rfl, fun e => e ▸ rfl⟩)
theorem Falls.ok (h : w.Falls m j) : @Setup.Ok (at' (w.s.vault.fallen ++ [j])) G :=
  ok_at h.fit fun ρ => le_trans (card_le_card (inter_subset_inter_left fun i mi =>
    mem_filter.2 ⟨mem_univ _, h.stands.2 (List.mem_toFinset.1 mi)⟩)) (h.budget.1 ρ)
theorem Falls.signer (h : w.Falls m j) {rid t root} (r : w.B.roots.lookup rid = some (t, root)) :
    ∃ g ∈ t.signers, g ∉ w.s.vault.fallen ++ [j] ∧ w.Line g rid := by
  let _ := at' w.s.vault.fallen
  obtain ⟨i, run, x, y, n, notes, e⟩ := h.inv.runs.marked rid t root r
  obtain ⟨g, mg, u, v⟩ := h.budget.2 i run x y t rid n notes (.tail _ e)
  exact ⟨g, mg, mt h.stands.2 u, v⟩
/-- No open hash lies at the commit round or after it in a session that fails at the fall. -/
theorem Falls.early (h : w.Falls m j) {k t x v H root} (a : @At (at' w.s.vault.fallen) G V D w k t x v H) (o : @Open (at' w.s.vault.fallen) G V D w t v H)
    (r : w.B.roots.lookup x.rid = some (t, root)) (wh : @Books.Whole G V D w.B (at' (w.s.vault.fallen ++ [j])) .failed x.rid t.parties) :
    H.length + 1 < lockAt t := by
  let _ := at' w.s.vault.fallen
  by_cases ne : H = []
  · subst ne; unfold lockAt; split <;> simp
  obtain ⟨g, mg, st, ln⟩ := h.signer r
  exact h.inv.early h.apart (mem_sdiff.2 ⟨mg, fun c => st (List.mem_append_left _ (mem_at.1 c))⟩) ln a ne (o.resolve_left ne)
    (wh g (mem_sdiff.2 ⟨signers_sub mg, mt mem_at.1 st⟩))
end Both
end MoulinMajority.Adaptive.Sealed.OnBytes.Core
