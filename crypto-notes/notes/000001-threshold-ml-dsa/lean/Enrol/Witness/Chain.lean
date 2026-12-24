import Enrol.Witness.Real

/-!
# A chain counts the members that its second run loses

`ChainHides` counts the members of the first new committee that are lost in run 2 as known receivers
in run 1. This count is needed. At 17 of 25, let run 1 expose 16 old parties and 16 candidates, and let
run 2 expose one further member of the committee. Run 1 alone loses 16 old parties and run 2 alone loses
one, both below the threshold 17, and yet the two views together fix the secret.
-/

namespace Enrol.Witness

open Enrol Polynomial Finset

/-- In a chain of two runs, `T'` members `K` that are each exposed as a candidate in run 1 or as an old
party in run 2 fix the secret. -/
theorem chainFixes (F P Q R : Type) [Field F] [DecidableEq P] [DecidableEq Q] [DecidableEq R]
    (A : Old F P) (c1 : Committee F Q) (D1 S : Finset P) (E1 : Reads P Q)
    (c2 : Committee F R) (D2 : Finset {k // k ∈ c1.members}) (E2 : Reads {k // k ∈ c1.members} R)
    (h1 : S ⊆ D1) (h2 : A.T ≤ S.card) (K : Finset Q) (hK : K ⊆ c1.members) (hc : c1.T' ≤ K.card)
    (hE : ∀ k (h : k ∈ c1.members), k ∈ K → k ∈ E1.new ∨ (⟨k, h⟩ : {k // k ∈ c1.members}) ∈ E2.old) :
    Fixes (fun s (ω : Coins A Q × (R → {k // k ∈ c1.members} → F)) =>
      (view A c1 D1 E1 s ω.1.1 ω.1.2,
       runView c1.asOld c2 D2 E2 (newPoly c1 A.x S (A.first s ω.1.1) ω.1.2) ω.2)) := by
  intro s s' ω ω' h
  have hv := congrArg Prod.fst h
  have hr := congrArg Prod.snd h
  have hd : ∀ (s : F) (a : Fin (A.T - 1) → F), (A.first s a).degree < A.T := fun s a => by
    have := natDegree_first A s a
    have h0 := A.one_le
    exact lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast (by omega))
  obtain ⟨-, -, z, d, e, -, c⟩ :=
    Main.arrives F P Q c1 A.x A.x_inj A.T (A.first s ω.1.1) S ω.1.2 (hd _ _) h2
  obtain ⟨-, -, z', d', e', -, c'⟩ :=
    Main.arrives F P Q c1 A.x A.x_inj A.T (A.first s' ω'.1.1) S ω'.1.2 (hd _ _) h2
  have hcast : ((c1.T' : ℕ) : WithBot ℕ) ≤ (K.card : ℕ) := by exact_mod_cast hc
  have heq := Polynomial.eq_of_degrees_lt_of_eval_index_eq K (c1.y_inj.mono hK) (lt_of_lt_of_le d hcast)
    (lt_of_lt_of_le d' hcast) (fun k hk => by
      rcases hE k (hK hk) hk with hn | ho
      · rw [← c k, ← c' k]
        unfold newOffset
        congr 1
        · refine Finset.sum_congr rfl fun j hj => ?_
          congr 1
          by_cases hb : k ∈ c1.B
          · rw [z j k hb, z' j k hb]
          · have := congrFun (congrFun (congrArg (fun v => v.2.2) hv) j) k
            simpa [view, runView, h1 hj, hK hk, hb] using this
        · refine Finset.sum_congr rfl fun j hj => ?_
          congr 1
          have hk' : E1.knows k j := Or.inr (Or.inl hn)
          have := congrFun (congrFun (congrArg (fun v => v.2.1) hv) k) j
          simpa [view, runView, hk'] using this
      · have := congrFun (congrArg (fun v => v.1) hr) ⟨k, hK hk⟩
        simpa [runView, ho, Committee.asOld] using this)
  rw [heq, e', first_eval_zero, first_eval_zero] at e
  exact e.symm

namespace Real

/-- Run 2 exposes the member 16 alone, as an old party. -/
def oneMore : Reads {k // k ∈ (com false).members} (Fin 25) :=
  ⟨univ.filter fun k => k.val = 16, ∅, fun _ => ∅⟩

/-- The control for the count in `ChainHides`: run 1 alone loses 16 old parties and run 2 alone loses one.
With that one member counted as a known receiver, run 1 loses all 25, and for each output of 17 or more
deals the views of both runs fix the secret. -/
theorem chainNeedsY (S : Finset (Fin 25)) (hS : 17 ≤ S.card) :
    (lost (com false) univ full).card = 16 ∧ (lost (com true) univ oneMore).card = 1 ∧
    (lostWith (com false) univ full
      ((lost (com true) univ oneMore).map (Function.Embedding.subtype _))).card = 25 ∧
    Fixes (fun s (ω : Coins old (Fin 25) × (Fin 25 → {k // k ∈ (com false).members} → Zq)) =>
      (view old (com false) univ full s ω.1.1 ω.1.2,
       runView (com false).asOld (com true) univ oneMore
         (newPoly (com false) old.x S (old.first s ω.1.1) ω.1.2) ω.2)) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel,
   chainFixes _ _ _ _ old (com false) univ S full (com true) univ oneMore (subset_univ _) hS
     (below 17) (subset_univ _) (by decide) (by decide +kernel)⟩

end Real

end Enrol.Witness
