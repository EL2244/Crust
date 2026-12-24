import Model.SG.Walk
/-! Where the smaller cap has room, both caps give one program. -/
namespace E2E.SG
open MM Classical Skel E2E E2E.RO
variable {K : Kem1} {U : Setup} {cap : Caps} {E : Env} {s : RWorld K} {h k : Nat} {P : RProc K} {rid : Y} (le : k ≤ cap.kg)
include le

theorem same_passed (r : P.hd.kind = .keygen → rid ∈ s.kgs ∨ s.kgs.length < k) (cs first) :
    rpassed U cap E s h P rid cs first = rpassed U { cap with kg := k } E s h P rid cs first := by
  unfold rpassed
  generalize P.hd.kind = y at r
  cases y
  · dsimp only
    have n : ∀ j, k ≤ j → ¬ (rid ∉ s.kgs ∧ j ≤ s.kgs.length) := fun j _ q => (r rfl).elim q.1 fun a => by have := q.2; omega
    rw [if_neg (n _ le), if_neg (n _ (Nat.le_refl k))]
  · rfl
  · rfl
attribute [local irreducible] Par.step rpassed in
theorem same_run (r : P.hd.kind = .keygen → P.t.dead P.i = false → 2 ≤ (P.t.tr P.i).length → rid ∈ s.kgs ∨ s.kgs.length < k) (x sum rc) :
    rrun U cap E s h P rid x sum rc = rrun U { cap with kg := k } E s h P rid x sum rc := by
  unfold rrun; dsimp only
  refine ite_congr rfl (fun _ => rfl) fun c => congrArg _ (funext fun _ => funext fun _ => ite_congr rfl (fun _ => rfl) fun _ =>
    congrArg _ (funext fun _ => congrArg _ (funext fun _ => congrArg _ (funext fun _ => ?_))))
  generalize e : Par.step _ _ _ _ = y
  obtain ⟨o, t⟩ := y
  cases o with
  | pass o cs f => dsimp only; exact same_passed le (fun a => by exact r a (Bool.eq_false_iff.2 fun d => c (.inl d)) (pass_two (congrArg (·.1) e))) _ _
  | _ => rfl
attribute [local irreducible] rrun in
theorem same_step (np : Nat) (named : Bool) (q : RCmd K) (r : ∀ P rid, Due s q P rid → rid ∈ s.kgs ∨ s.kgs.length < k) :
    rstep U cap E np named s q = rstep U { cap with kg := k } E np named s q := by
  cases q with
  | reply h x sum rc =>
    simp only [rstep]; split
    · next P hP =>
      split
      · next a b c => exact same_run le (fun y d n => r P _ ⟨⟨_, _, _, _, rfl, hP⟩, a, b, c, y, d, n⟩) _ _ _
      · rfl
      · rfl
    · rfl
  | _ => rfl
theorem same_ctrl (np : Nat) (named : Bool) (q : RCmd K) (r : ∀ P rid, Due s q P rid → rid ∈ s.kgs ∨ s.kgs.length < k) :
    rctrl U cap E np named s q = rctrl U { cap with kg := k } E np named s q :=
  same_step le np named q (by cases q <;> exact r)

end E2E.SG
