import Sylvanite.Proof.Impl.Tokens.VisitsRefineCore
/-! A lemma on `Client.pick` when the blanks that a plan takes are those of one pile `x`. -/
open Aeneas Aeneas.Std ENNReal sylvanite_tokens
namespace Sylvanite.Tok.Visits
open Final hiding Bytes
open Final.Model machine Impl Impl.Tok Impl.Tok.Cl Engine Gate Sylvanite.Ind Ind
theorem pick_pile {κ} {q : Client.Plan} {s : List Blank} {x : Pile} (lt : q.now < x.2) (kd : ∀ y ∈ s, y.inp.kind = κ)
    (e : ∀ y ∈ s, q.now < y.ends → (q.Takes y ↔ pileOf y = x)) :
    (Client.pick κ q s).1 = (s.filter (pileOf · = x)).head? ∧ ∀ z, (Client.pick κ q s).2.filter (pileOf · = z) =
      if z = x then (s.filter (pileOf · = x)).tail else if q.now < z.2 then s.filter (pileOf · = z) else [] := by
  have lv {s : List Blank} (kd : ∀ y ∈ s, y.inp.kind = κ) (z : Pile) : (s.filter (q.Live κ ·)).filter (pileOf · = z) =
      if q.now < z.2 then s.filter (pileOf · = z) else [] := by
    rw [List.filter_filter]
    split
    · exact List.filter_congr fun y m => by
        by_cases r : pileOf y = z
        · subst r; simpa [Client.Plan.Live, kd y m, pileOf]
        · simp [r]
    · exact List.filter_eq_nil_iff.2 fun y m => by
        simp only [Bool.and_eq_true, decide_eq_true_eq, not_and]; rintro rfl r; exact ‹¬ _› r.2
  induction s with
  | nil => simp [Client.pick]
  | cons y s ih =>
    have kd' := fun z m => kd z (.tail _ m)
    have ih := ih kd' fun z m => e z (.tail _ m)
    have ey := e y (.head _)
    unfold Client.pick
    by_cases li : q.now < y.ends
    · rw [if_neg (not_not.2 ⟨kd y (.head _), li⟩)]
      by_cases r : pileOf y = x
      · rw [if_pos ((ey li).2 r)]
        refine ⟨by simp [r], fun z => ?_⟩
        rw [lv kd']
        by_cases u : z = x
        · subst u; simp [r, lt]
        · have : pileOf y ≠ z := fun w => u (w ▸ r)
          simp [u, this]
      · rw [if_neg (mt (ey li).1 r)]
        refine ⟨by simp [r, ih.1], fun z => ?_⟩
        by_cases u : pileOf y = z
        · subst u; simp [r, ih.2, show q.now < (pileOf y).2 from li]
        · simp only [List.filter_cons, u, r, decide_false, Bool.false_eq_true, if_false, ih.2]
    · rw [if_pos fun r => li r.2]
      have r : pileOf y ≠ x := by rintro rfl; exact li lt
      refine ⟨by simp [r, ih.1], fun z => ?_⟩
      by_cases u : pileOf y = z
      · subst u; simp [r, ih.2, show ¬ q.now < (pileOf y).2 from li]
      · simp only [List.filter_cons, u, r, decide_false, Bool.false_eq_true, if_false, ih.2]

end Sylvanite.Tok.Visits
