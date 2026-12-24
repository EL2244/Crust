import MoulinHelped.Sealed.OnBytes.ChosenMoves.Witness.Beside.StoresSteps
/-! # The move beside a corrupt member: Lap -/
open MoulinMajority
noncomputable section
namespace MoulinHelped.Moved.ByteMove.Hand
open MoulinHelped.ByteMove
open MoulinHelped.ByteMove.Hand hiding Early' Fits Has KeyRun Kind Late' Plain Sc Sit Tri act all_rounds at' commonOf handB handB_entry handD handKey handOf handOwn handP handSc handW hand_blank hand_ok heard keyRun_zero listOf list_blank listed lvl lvl_next lvl_other lvl_out lvl_self member_hand outOf out_zero ownOf privateOf rosterOf sumOf tH tK
open Classical Finset Function Shared.Games Moulin.Proof Common
open MoulinHelped.Approvals (pubs hashOf)
open MoulinHelped.Linking (passAt)
open MoulinHelped.ByteMove.Hand.OnBytes
theorem all_rounds {X : ℕ → Finset Sit → Prop} {N : ℕ} (step : ∀ n < N, ∀ D, ∀ j ∉ D, X n D → X n (insert j D))
    (next : ∀ n < N, X n univ → X (n + 1) ∅) (first : X 0 ∅) : ∀ n ≤ N, X n ∅ := by
  intro n
  induction n with
  | zero => exact fun _ => first
  | succ n ih =>
    refine fun u => next n u ?_
    have (D : Finset Sit) : X n D := D.induction_on (ih (by omega)) fun j D m => step n u D j m
    exact this _
def lvl (n : ℕ) (D : Finset Sit) (j : Sit) : ℕ := if j ∈ D then n + 1 else n
theorem lvl_self {n D} (j : Sit) : lvl n (insert j D) j = n + 1 := if_pos (mem_insert_self ..)
theorem lvl_out {n D} {j : Sit} (u : j ∉ D) : lvl n D j = n := if_neg u
theorem lvl_other {n D} {i j : Sit} (u : i ≠ j) : lvl n (insert j D) i = lvl n D i := by simp [lvl, u]
theorem lvl_next (n) (j : Sit) : lvl (n + 1) ∅ j = lvl n univ j := by simp [lvl]
end MoulinHelped.Moved.ByteMove.Hand
