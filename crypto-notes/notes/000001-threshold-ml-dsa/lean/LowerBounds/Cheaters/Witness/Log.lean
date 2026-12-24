import LowerBounds.Cheaters.Proof.Log
/-! # A control for the log: with a bound on delay, silence shows

The coordinator (`false`) posts a request on the empty log, and party `true` posts an answer once a request is in a
block. With every delay 0, the only scheduler within a bound of 0, the honest answer is in the second block, while a
party that stops never posts. So `SlowLooksSilent` needs delays with no bound. -/
noncomputable section
namespace LowerBounds.Cheaters
open Classical Common

/-- The toy code. -/
def reqPost : Bool → List (Block Bool Unit) → Option Unit
  | false, b => if b = [] then some () else none
  | true, b => if ∃ B ∈ b, ((false, ()) : Bool × Unit) ∈ B then some () else none

theorem answer_shows : ((true, ()) : Bool × Unit) ∈ (ledger reqPost (fun _ _ => 0) 2).blocks.getD 1 ∅ := by
  simp [ledger, Ledger.step, reqPost]

theorem stopped_never (H k : ℕ) : ((true, ()) : Bool × Unit) ∉
    (ledger (stopping reqPost true fun _ => True) (fun _ _ => 0) H).blocks.getD k ∅ := by
  have hdue : ∀ h k, ((true, ()) : Bool × Unit) ∉ (ledger (stopping reqPost true fun _ => True) (fun _ _ => 0) h).due k := by
    intro h
    induction h with
    | zero => intro k; simp [ledger]
    | succ h ih => intro k; simp [ledger, Ledger.step, stopping] at ih ⊢; exact ih k
  have hblk : ∀ h, ∀ B ∈ (ledger (stopping reqPost true fun _ => True) (fun _ _ => 0) h).blocks,
      ((true, ()) : Bool × Unit) ∉ B := by
    intro h
    induction h with
    | zero => simp [ledger]
    | succ h ih =>
      intro B hB
      rw [blocks_succ, List.mem_append, List.mem_singleton] at hB
      rcases hB with hB | rfl
      · exact ih B hB
      · exact hdue _ _
  rw [List.getD_eq_getElem?_getD]
  rcases h : (ledger (stopping reqPost true fun _ => True) (fun _ _ => 0) H).blocks[k]? with _ | B
  · simp
  · exact hblk H B (List.mem_of_getElem? h)

/-- With every delay 0 the honest log and the log of a party that stops differ by the second block. -/
theorem bound_shows_silence : (ledger reqPost (fun _ _ => 0) 2).blocks ≠
    (ledger (stopping reqPost true fun _ => True) (fun _ _ => 0) 2).blocks := by
  intro h
  exact stopped_never 2 1 (h ▸ answer_shows)

end LowerBounds.Cheaters
