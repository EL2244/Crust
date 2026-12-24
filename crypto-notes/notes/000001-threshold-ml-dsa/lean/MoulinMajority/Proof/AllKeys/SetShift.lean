import Moulin.Proof.Gauss.Core.CallNear
open Common.Hop Shared.Gauss.Core.Anew
noncomputable section
namespace MoulinMajority.AllKeys.SetMany
open Classical Function Common Shared.Gauss
open Shared.Gauss.Core.Anew (Low low down down_ask)
variable {S α : Type} (ε : ℝ) (new : Bool) (g : (z : Empty ⊕ Bytes) → Two Nothing (fun _ => Out) z)

def lift {β : Type} (d : ℕ) (r : β × ℕ × (Bytes → Option Out)) : β × ℕ × (Bytes → Option Out) := (r.1, r.2.1 + d, r.2.2)

theorem low_shift (m d c : ℕ) (X : Bytes → Option Out) (x : Redraw.Call Bytes S) :
    fixed (fun y => g (.inr y)) (Core.Anew.low m ε new x (c + d, X)) =
      (fixed (fun y => g (.inr y)) (Core.Anew.low (m - d) ε new x (c, X))).map (lift d) := by
  cases x with
  | ask y => simp only [Core.Anew.low, fixed_map, PMF.map_comp]; rfl
  | set p =>
    simp only [Core.Anew.low]
    by_cases h : c < m - d ∧ ∀ x, (p.map fun z => x ∈ z.1) True ≤ .ofReal ε
    · rw [if_pos h, if_pos ⟨Nat.lt_sub_iff_add_lt.1 h.1, h.2⟩]
      show p.bind _ = (p.bind _).map _
      rw [PMF.map_bind]
      refine congrArg _ (funext fun z => ?_)
      show PMF.bind _ _ = (PMF.bind _ _).map _
      rw [PMF.map_bind]
      refine congrArg _ (funext fun y => ?_)
      show PMF.pure _ = (PMF.pure _).map _
      rw [PMF.pure_map]; simp only [lift, Nat.add_right_comm]
    · have h' : ¬ (c + d < m ∧ ∀ x, (p.map fun z => x ∈ z.1) True ≤ .ofReal ε) :=
        fun e => h ⟨Nat.lt_sub_iff_add_lt.2 e.1, e.2⟩
      rw [if_neg h, if_neg h']
      show PMF.pure _ = (PMF.pure _).map _
      rw [PMF.pure_map]; rfl

theorem down_shift (m d : ℕ) (p : Low S α) : ∀ c X, Core.Anew.down m ε new g p (c + d, X) =
    (Core.Anew.down (m - d) ε new g p (c, X)).map (lift d) := by
  induction p with
  | ret a => intro c X; show PMF.pure _ = (PMF.pure _).map _; rw [PMF.pure_map]; rfl
  | draw q k ih => intro c X; exact (congrArg q.bind (funext fun b => ih b c X)).trans (PMF.map_bind ..).symm
  | ask x k ih =>
    intro c X
    rcases x with x | e
    · rw [down_ask, down_ask, low_shift, PMF.bind_map, PMF.map_bind]
      exact congrArg _ (funext fun r => ih r.1 r.2.1 r.2.2)
    · exact e.elim
end MoulinMajority.AllKeys.SetMany
