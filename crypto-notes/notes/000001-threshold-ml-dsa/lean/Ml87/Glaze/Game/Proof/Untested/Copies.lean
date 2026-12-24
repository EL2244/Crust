import Ml87.Glaze.Game.Proof.Untested.Plan
-- A copy of `Glaze.Game.Proof.Untested.Copies` at the constants of ML-DSA-87.
/-! # With all rules kept the scheme is the same, and the network can be played -/
noncomputable section
namespace Glaze.Game.Untested.Proof
open Common hiding Vec
open Common.Threshold Common.Threshold.Witness Common.KeyOnly Function Classical JointTest Glaze.Game.Run
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting}

theorem Copies.control_eq (k : Public) (i : Party Γ.ρ) (run x l) : Duties.control ⟨True, True, True⟩ k i run x l = control k i run x l := by
  rcases x with x | x
  · rfl
  cases x with
  | prove id b n os =>
    simp only [Duties.control, control, forall_const]
    cases l.pools id with
    | none => rfl
    | some p =>
      dsimp only
      cases p.stage b <;> rfl
  | reveal id b cms sums =>
    simp only [Duties.control, not_true, false_and, if_false]
    cases l.pools id <;> rfl
  | _ => rfl
theorem Copies.operate_eq (k : Public) (i : Party Γ.ρ) : Duties.operate ⟨True, True, True⟩ k i = operate k i := by
  funext x s
  cases x <;> first | rfl | exact if_pos trivial
/-- The caps, for the scheme with another step. -/
def Copies.caps (Γ : Setting) (Qa Qs : ℕ) (f) : Model { scheme Γ with step := f } := { Model.static fun c => c.T - 1 with
  allows w := (model Γ Qa Qs).allows ⟨w.pub, w.events.map fun | .step i run x y n => .step i run x y n | .corrupt i => .corrupt i⟩ }
theorem Copies.caps_heq (Qa Qs f) (e : f = (scheme Γ).step) : HEq (Copies.caps Γ Qa Qs f) (model Γ Qa Qs) := by
  subst e
  refine heq_of_eq (congrArg (fun a => ({ Model.static fun c => c.T - 1 with allows := a } : Model (scheme Γ))) (funext fun w => ?_))
  exact congrArg (fun l => (model Γ Qa Qs).allows ⟨w.pub, l⟩) ((List.map_congr_left fun a _ => by cases a <;> rfl).trans (List.map_id _))
theorem allKept : AllKept := fun Γ => ⟨by simp only [Duties.scheme, scheme, Copies.control_eq, Copies.operate_eq],
  fun Qa Qs => by
    refine .trans (heq_of_eq ?_) (Copies.caps_heq Qa Qs (Duties.scheme ⟨True, True, True⟩ Γ).step (by simp only [Copies.control_eq, Copies.operate_eq]))
    refine congrArg (fun a => ({ Model.static fun c => c.T - 1 with allows := a } : Model (Duties.scheme ⟨True, True, True⟩ Γ))) (funext fun w => ?_)
    exact congrArg (fun l => (model Γ Qa Qs).allows ⟨w.pub, l⟩) (List.map_congr_left fun a _ => by cases a <;> rfl)⟩

theorem Copies.rows_small : ∀ ρ ∈ rows, 2 ≤ ρ.T' ∧ 0 < ρ.K ∧ ρ.K ≤ 2 ^ 9 := by decide +kernel
theorem playable : Playable := fun Γ row alone S size same ls n hn => by
  obtain ⟨t, k0, k1⟩ := Copies.rows_small _ row
  obtain ⟨i, hi, j, hj, ne⟩ := one_lt_card.1 (show 1 < #S by omega)
  obtain ⟨I, -, hI⟩ := exists_subset_card_eq (s := (univ : Finset B32)) (n := n) (by
    rw [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; exact hn.trans (by norm_num))
  refine ⟨⟨S, i, j, [], I.toList, ⟨0, k0⟩⟩, rfl, by simpa using hI, size, ls, hi, mem_erase.2 ⟨ne.symm, hj⟩, I.nodup_toList, ?_, ?_, alone, same⟩
  · rw [length_toList, hI]; exact (Nat.mul_le_mul hn k1).trans (by norm_num)
  · rw [length_toList, hI]; exact hn.trans (by norm_num)

end Glaze.Game.Untested.Proof
