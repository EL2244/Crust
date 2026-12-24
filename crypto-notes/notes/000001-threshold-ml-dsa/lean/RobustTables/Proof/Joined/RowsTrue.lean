import RobustTables.Proof.Joined.RowsHold
import RobustTables.Proof.Both.Rows

/-! # The joined account of a run: the rows on a true hand, and the claims from the factors beside the key -/
noncomputable section
namespace RobustTables.Knots
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Joint
open RobustTools (Quad Claim Checks Wording Tallying)
open Rowing (Reads reads_hand eval_packed element_iff entry_iff)
namespace Values
variable {p : Profile} {X : Firm p} {J : X.Joint} [Fintype X.R.Slot] [Fintype X.R.R₁] {C : Finset p.Party} {U : Sets p.Party p.f} {ε : ℝ}
  {w : (J.R.words C).Table} {t : (J.R.tallying C).Table} {G : J.R.Ground} {θ : Name → List J.Bundle} {b : Name} {j : p.Party} {v : J.Held}

/-- The rows of a bundle give the difference of its sums. -/
theorem bundle_eq (h : Reads U w t G b j v) (ok : J.Ok C) (hX : X.Ok ε) (u : J.R.Sight) (m : J.R.Msg) (B : J.Bundle) (used : ∀ x ∈ B, j ∈ (u.frame b (.inl x.2)).P) :
    bundleValue b j u m B v = J.Y.in₁ (B.sum (Wording.real w (u.sending C U.1 G b j))) - J.Y.in₁ (B.sum m) := by
  induction B with
  | nil => simp [bundleValue, Bundle.sum]
  | cons x B ih =>
    have ih := ih fun y hy => used y (List.mem_cons_of_mem _ hy)
    simp only [bundleValue, Bundle.sum, List.map_cons, List.sum_cons, map_add, map_mul] at ih ⊢
    rw [ih, eval_packed h ok hX m (used x List.mem_cons_self), ok.rings.1, ok.rings.1]
    ring
/-- On a true hand the zeros say what was sent. -/
theorem zero_iff (h : Reads U w t G b j v) (ok : J.Ok C) (hX : X.Ok ε) (r : J.Record) : Zero θ b j r v ↔
    (∀ y ∈ r.said, let m := Wording.real w (y.1.sending C U.1 G b j)
      (∀ B ∈ θ b, (sentOf b j y.1 B).sum y.2 = (sentOf b j y.1 B).sum m) ∧ ∀ x, j ∈ (y.1.frame b (.inr x)).P → y.2 (.inr x) = m (.inr x)) ∧
    ∀ e ∈ r.entry, e = Tallying.real t (.enter r.now.last j ⟨X.crew b, univ, r.now.name⟩ (r.now.entering C G b j U)) () := by
  refine and_congr (forall₂_congr fun y _ => and_congr (forall₂_congr fun B _ => ?_) (forall₂_congr fun x hx => element_iff h ok hX _ hx))
    (forall₂_congr fun e _ => entry_iff h ok e _ (trueInputs_eq b j r.now e v))
  rw [bundle_eq h ok hX _ _ (sentOf b j y.1 B) fun x hx => of_decide_eq_true (List.mem_filter.1 hx).2, sub_eq_zero, ok.ledger.words.2.2.1.eq_iff, eq_comm]
end Values
open Values

theorem rowsAny_of (beside : BesideKey) : RowsAny := by
  intro p X J _ _ C U ε W G θ b j r h y fine ok ⟨under, known, offers, named⟩ hand sound
  have reads := hand .word ▸ reads_hand (U := U) (j := j) fine.ok ok under known offers named
  exact (zero_iff reads ok fine.ok r).1 ((holds_joined θ b j beside fine.ok ok r _ _).1 ((sound_joined θ b j r h y).1 sound)).2
theorem joinedRunRows_of (beside : BesideKey) : JoinedRunRows := by
  intro p X J _ _ C U ε W G θ b j r h fine ok _ ⟨under, known, offers, named⟩ hand K S
  have reads := hand .word ▸ reads_hand (U := U) (j := j) fine.ok ok under known offers named
  exact (sound_true θ b j beside fine.ok ok r h).trans (zero_iff reads ok fine.ok r)
theorem joinedFollows_of (beside : BesideKey) : JoinedFollows := fun _ _ _ _ _ _ θ b j r hX ok h sound =>
  (sound_true θ b j beside hX ok r h).2 (zero_of_run θ b j r h sound)
/-- A plain statement follows from itself. -/
theorem follows_lone {p : Profile} {X : Firm p} {J : X.Joint} (C : Finset p.Party) (T : J.Statement) : Follows C (fun c => Groups.lone (T c)) T := fun h sound => by
  obtain ⟨first, alone⟩ := Groups.firstPart (J.accounting C).toChecks
  rw [first, flat, alone]
  exact sound
theorem joinedRule_of (follows : JoinedFollows) : JoinedRule := fun p X J _ C ε hX ok =>
  ⟨fun θ => ⟨ok, fun b j r => follows p X J C ε θ b j r hX ok⟩, ok, fun b j r => follows_lone C (onRun b j r)⟩

end RobustTables.Knots
