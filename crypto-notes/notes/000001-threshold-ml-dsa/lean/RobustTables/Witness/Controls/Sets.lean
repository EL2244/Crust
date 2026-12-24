import RobustTables.Witness.Controls.Audit
import RobustTables.Witness.Controls.Met

/-! # Controls: all parties that pass hold one set of audited attempts -/
noncomputable section
namespace RobustTables.Witness.Controls
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm
open MoulinCores (bits)
open MoulinTables.Witness (made fresh)
variable {p : Profile} {X : Firm p} {r : Rules X} {C C' : Finset p.Party} {Q : ℕ} {G : Fix X} {key : Key} {j l : p.Party} {ε : ℝ}

/-- Party `j` passes with the empty set and sends Commit on attempt 0. Then `l` passes with the set `{0}` and is asked for (A1). It gives whether `j` has
answered, and the answer of `l`. -/
def twoSets (j l : p.Party) : X.Player (Prop × Option (Salt × X.Claimed)) := do
  begin; passing j 0 ∅; act (.hold j (.attempt 0)); let m ← act (.commit j 0)
  passing l 0 {0}; let a ← act (.audit l 0)
  pure (m ≠ none, a)
theorem committed_first (ok : X.Fine C C' ε) (three : Threes X) (hk : KeyTest key.2) (hj : j ∉ C) (hl : l ∉ C) (ne : l ≠ j) (hQ : 0 < Q)
    {P : Prop × Option (Salt × X.Claimed) → X.State → Prop} (nx : ∀ (F : X.Front) (W : X.Held) V, Blank F.names → F.stage l 0 = .ready → F.chosen 0 = some ∅ →
      0 ∈ W.desk.book.committed → Ends r C C' Q G key P (do act (.pass l 0 {0}); let a ← act (.audit l 0); pure (True, a)) (F, W, V)) :
    Ends r C C' Q G key P (twoSets j l) ({}, {}, {}) := by
  have pre : j ∈ p.preparers := by simp [ok.ok.holders.2.2]
  refine ends_then (begin_ends hk) ?_
  rintro _ _ _ V ⟨n, rfl, rfl⟩
  simp only [passing, LawfulMonad.bind_assoc]
  refine on_lock (by simp [Front.MayLock, three.crew, three.items, hj]) fun _ _ => on_ready (by simp [Front.move]) (on_pass (by simp [Front.move]) ?_)
  refine on_hold (by simp [three.mayHold, Front.move, made, pre, hj]) ⟨blank_begun, fun _ => rfl⟩ fun _ _ => ?_
  refine on_commit (by simp [three.mayHold, Front.move, Desk.Waits, Book.setMarks, fresh]) rfl
    ⟨by simp [made, Book.setMarks], by simp [made, Book.setMarks], by simpa [made, Book.setMarks] using hQ, split_sums ok _ _⟩ ?_
  refine on_lock (by simp [Front.MayLock, Front.move, three.crew, three.items, hl, ne]) fun _ _ => on_ready (by simp [Front.move]) ?_
  simp only [ne_eq, reduceCtorEq, not_false_eq_true]
  exact nx _ _ _ blank_begun (by simp [Front.move]) (by simp [Front.move]) (by simp)
/-- **Played with two sets `K` in one batch.** The profile is any one in bounds. Party `j` is honest, and `l` is another member of attempt 0 outside `C⁺`,
whose named points are zero. If a pass does not test the set, then at each end `j` has answered the request for Commit, the attempt counts as committed, and
the points that `l` shows in (A1) times a public weight are its mask `μ`. In the game the second pass is refused, and `l` gives no answer. The copy keeps one
record of `K`, which the last pass writes, and after this pass the script asks `l` alone. The release on this attempt is not played. -/
theorem two_sets_played (ok : X.Fine C C' ε) (three : Threes X) (hk : KeyTest key.2) (hj : j ∉ C) (hl : l ∈ members 0 \ C') (ne : l ≠ j) (hQ : 0 < Q) :
    (∀ y ∈ (fixed G.all (runBy { oneSet := False } C C' Q key (twoSets j l) ({}, {}, {}))).support, y.1.1 ∧ 0 ∈ y.2.2.1.desk.book.committed ∧
      X.R.ptsQ.weight 0 (insert l C') l • shownMask y.1.2 = (y.2.2.2.nonces 0).mask) ∧
    ∀ y ∈ (fixed G.all (played C C' Q key (twoSets j l))).support, y.1.1 ∧ y.1.2 = none := by
  obtain ⟨member, out⟩ := mem_sdiff.1 hl
  have hl : l ∉ C := fun h => out (ok.sub h)
  refine ⟨committed_first (P := fun a s => a.1 ∧ 0 ∈ s.2.1.desk.book.committed ∧
      X.R.ptsQ.weight 0 (insert l C') l • shownMask a.2 = (s.2.2.nonces 0).mask) ok three hk hj hl ne hQ fun F W V zero ready _ done => ?_,
    runBy_all C C' Q key _ ▸ committed_first (P := fun a _ => a.1 ∧ a.2 = none) ok three hk hj hl ne hQ fun F W V _ ready chosen _ => ?_⟩
  · refine on_pass (by simp [ready, three.attempts]) (on_audit ⟨by simp [three.audits, Front.move], member⟩ (ends_pure ⟨trivial, done, funext fun i => ?_⟩))
    have z : F.at' (some (.attempt 0)) = {} := zero _
    have e := (Points.shares_fill ok.ok.rings.zero.2.2 Set.univ C' ((V.nonces 0).mask i) fun _ => 0).interpolate (P := insert l C') (Set.subset_univ _)
      (by rw [card_insert_of_notMem out]; omega)
    rw [sum_insert out, sum_eq_zero fun u hu => by rw [Points.fill_mem ok.ok.rings.zero.2.2 _ _ hu, mul_zero], add_zero] at e
    simp only [shownMask, claimed, Front.at', Front.move, show (F.names (some (.attempt 0))).getD {} = {} from z]
    exact e
  · refine ends_gives (a := ()) (s' := (F, W, V)) (by simp [moveBy, chosen, fixed_pure]) (ends_gives (a := none) (s' := (F, W, V)) ?_ (ends_pure ⟨trivial, rfl⟩))
    simp only [moveBy, Firm.move, three.audits, ready, reduceCtorEq, false_and, if_false]; rfl

/-- **The premises of `two_sets_played` on profile and parties can be met** among four holders, with party 3 corrupt, `j = 0` and `l = 1`. -/
theorem two_sets_met : ∃ X : Firm four, X.Fine {3} {3} (bits 256) ∧ Threes X ∧ (0 : four.Party) ∉ ({3} : Finset _) ∧ (1 : four.Party) ∈ members 0 \ {3} :=
  let ⟨X, _, ok, three⟩ := four_met
  ⟨X, ok, three, by decide, by simp [members]⟩

end RobustTables.Witness.Controls
