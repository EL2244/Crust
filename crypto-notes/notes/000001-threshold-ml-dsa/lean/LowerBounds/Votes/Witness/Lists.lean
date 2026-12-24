import LowerBounds.Votes.Proof.OneHop
/-! # A witness and a control for the count of signatures

In both systems the first `T` validators vote, each with one message, and the node accepts once it has messages from
`T - 2` peers. With signed votes the node lies in the class and meets the bound. With votes that count on their
links alone it is just as safe in these runs and recovers no signature, so the class is needed. -/
noncomputable section
namespace LowerBounds.Votes.OneHop
open Classical Finset

/-- 25 validators: the node is 0, the leader is 1, and the validators below 17 vote. -/
def toy (signed : Bool) : View 25 Unit Unit Unit where
  P := 0
  l := 1
  ne := by decide
  μ := .pure ()
  sent := fun _ i => if i.val < 17 then [(1, ())] else []
  accepts := fun _ inbox => 15 ≤ ((univ \ {0, 1} : Finset (Fin 25)).filter fun i => inbox i ≠ []).card
  recovers := fun _ _ msgs => if signed ∧ msgs ≠ [] then {()} else ∅

theorem toy_safe (b : Bool) : (toy b).Safe 17 0 := by
  intro K _ hK
  refine le_of_eq ((PMF.toOuterMeasure_apply_eq_zero_iff _ _).2 (Set.disjoint_left.2 fun ω _ h => ?_))
  have : ((univ \ {0, 1} : Finset (Fin 25)).filter fun i => (toy b).onlyFrom K ω i ≠ []) ⊆ K := fun i hi => by
    by_contra hk
    exact (mem_filter.1 hi).2 (if_pos ⟨(mem_filter.1 hi).1, hk⟩)
  have h2 := card_le_card this
  have h3 : 15 ≤ _ := h
  omega

theorem toy_accepts (b : Bool) : (toy b).accepts () ((toy b).sent ()) := by
  have : ((univ \ {0, 1} : Finset (Fin 25)).filter fun i => (toy b).sent () i ≠ []) =
      (univ \ {0, 1} : Finset (Fin 25)).filter fun i => i.val < 17 := filter_congr fun i _ => by simp [toy]
  show 15 ≤ _
  rw [this]; decide

/-- **Witness.** A list of signed votes is safe, lies in the class, and accepts with exactly `2f - 1 = 15` signers. -/
theorem witness : (toy true).ReadsSignatures ∧ (toy true).Safe 17 0 ∧ (toy true).accepts () ((toy true).sent ()) ∧
    ((toy true).signers ()).card = 15 := by
  refine ⟨fun ω inbox i _ _ h ha => ?_, toy_safe _, toy_accepts _, ?_⟩
  · have : inbox i = [] := by simpa [toy] using h
    rwa [← this, Function.update_eq_self]
  · have : (toy true).signers () = (univ \ {0, 1} : Finset (Fin 25)).filter fun i => i.val < 17 := by
      ext i; simp [View.signers, View.peers, toy]
    rw [this]; decide

/-- **Control.** Votes that count on their links alone are safe in these runs and accepted with no signature. -/
theorem control_links : (toy false).Safe 17 0 ∧ (toy false).accepts () ((toy false).sent ()) ∧
    (toy false).signers () = ∅ :=
  ⟨toy_safe _, toy_accepts _, by simp [View.signers, toy]⟩

end LowerBounds.Votes.OneHop
