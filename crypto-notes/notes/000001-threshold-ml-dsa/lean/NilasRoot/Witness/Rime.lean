import NilasRoot.Proof.Rime
/-! # Limits of Rime as a root

Four small facts that the header of `NilasRoot.Statement.Rime` states. Offers, commitments and runs name no string, so
they need no approver. Past any of Rime's counts no signature of the root is valid, so no event of a join under Rime is
counted, and one run past the cap is enough. And the move that an approver reads names a process by its number, so the
same move reaches whichever group and party the network put at that place. -/
noncomputable section
namespace NilasRoot.RimeLimits
open Classical Function Common Rime Rime.Model NilasRoot
variable {ρ : Row} {W : Rime.World ρ.n}
theorem unnamed (x k least n hd salt j) : (Root.rime (W := W) x k least).names (.request n .offer) = none ∧
    (Root.rime (W := W) x k least).names (.request n (.commit hd salt)) = none ∧
    (Root.rime (W := W) x k least).names (.start j) = none := ⟨rfl, rfl, rfl⟩
theorem past (x k least m f s) (h : ¬ Model.Within k least s) : Leaves Not ((Root.rime (W := W) x k least).valid () m f s) := by
  show Leaves Not (Option.elim _ _ _)
  cases s.description with
  | none => exact id
  | some p =>
    refine leaves_bind (leaves_true _) ?_
    rintro (_ | g) -
    · exact id
    · exact leaves_bind (leaves_true _) fun _ _ y => h y.2.2.2.2
/-- Past one of Rime's counts, a join under Rime counts no event, a forgery under a certified key of the leaf included. -/
theorem silent (x k least Z₁ leaf holds ctx enc) (E o s) (h : ¬ Model.Within k least s.2.1) :
    Leaves Not (accepted (Y := .plain sharedH _ Z₁ ((Root.rime (W := W) x k least).over rimeHash) leaf holds ctx enc) E o s) := by
  unfold accepted
  cases Join.read _ o.m with
  | none => exact id
  | some f => exact leaves_bind (leaves_via (leaves_via (past x k least o.m o.w s.2.1 h) _) _) fun a ha =>
      leaves_bind (leaves_true _) fun _ _ y => ha y.1
/-- One run more than the cap is enough. -/
theorem one_run (k least) (s : Model.State ρ W) (h : k.qRun < s.runs.length) : ¬ Model.Within k least s :=
  fun y => absurd y.1 (not_le.2 h)
/-- A request names a process by number: it excuses a certificate for whichever group stands at that number. -/
theorem by_number (x k least f) (s : Model.State ρ W) (y) (p) :
    (Root.rime (W := W) x k least).enough f { s with processes := [p] } [.request 0 y] ↔ p.1.gid = f.2 := by
  refine ⟨?_, fun e => ⟨0, y, by simp, p, rfl, e⟩⟩
  rintro ⟨n, y', h, q, hq, e⟩
  obtain ⟨rfl, -⟩ : n = 0 ∧ HEq y' y := by simpa using h
  obtain rfl : p = q := by simpa using hq
  exact e
end NilasRoot.RimeLimits
