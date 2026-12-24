import Graupel.Proof.BindSlot
import Graupel.Proof.HeadPoly
import Graupel.Proof.RangeWitBase
import Graupel.Proof.RowsField
import Graupel.Proof.TwoSignCoreEarly
import Graupel.Proof.TwoSignLabelAll
import Graupel.Proof.TwoSignLockNine
import Graupel.Proof.TwoSignLockTen
import Graupel.Proof.TwoSignSetCount
import Graupel.Proof.TwoSignTableAll
import Graupel.Proof.TwoSignTopShape
import Graupel.Proof.TwoUpFit
import Graupel.Proof.TwoWholeWidePlan
import Graupel.Witness.Reuse.Spec
import Graupel.Witness.RunGame
/-! # Graupel: what the variant's step and the real step do to a batch -/
noncomputable section
namespace Graupel.Reuse
open Classical Finset Function Common Common.Threshold Graupel.Control Graupel.Live
variable {E : Evaluator} {F : Primitives E} {g : (z : Oracle) → z.Ans} {keys : Party → Key}
  {s : State E} {r : ℕ} {t : Task} {rid view : Digest} {x : Bodies}

/-! ## The variant's step -/
theorem stepCut_other {y : Input} (h : ∀ sg rid I m, y ≠ .sign sg rid I m) : stepCut s r y = step s r y := by
  cases y with
  | sign sg rid I m => exact (h sg rid I m rfl).elim
  | _ => unfold stepCut; split <;> simp_all
theorem stepCut_sign {sg I m} (run : s.run r = .idle) :
    stepCut s r (.sign sg rid I m) = (fun y => (y.1, { y.2 with batch := s.batch })) <$> step s r (.sign sg rid I m) := by
  unfold stepCut; simp only [run]

/-! ## The batches that a step leaves -/
/-- The batch d is as before, or dropped. -/
def Keeps (s s' : State E) : Prop := ∀ d, s'.batch d = s.batch d ∨ s'.batch d = some .dropped
theorem keeps_self : Keeps s s := fun _ => .inl rfl
theorem keeps_put (x : Run E) : Keeps s (s.put r x) := fun _ => .inl rfl
theorem keeps_drop (rid : Digest) : Keeps s ((s.put r .idle).store rid .dropped) := fun d => by
  by_cases e : d = rid
  · subst e; exact .inr (update_self ..)
  · exact .inl (update_of_ne e ..)
theorem step_openers_keeps (o : Attempt → ByParty Opener) : Sure (answers F g keys) (step s r (.openers o)) fun y => Keeps s y.2 := by
  unfold step
  cases hr : s.run r with
  | opened t rid view μ x kept =>
    dsimp only
    split_ifs
    all_goals first
      | exact keeps_self
      | exact keeps_drop rid
      | refine sure_skip fun c => ?_
        split_ifs
        all_goals first
          | exact keeps_drop rid
          | exact sure_skip fun _ => sure_map.2 (sure_all _ fun _ => keeps_put _)
  | _ => exact keeps_self
theorem step_values_keeps (v : ByAttempt (Fin P4)) : Sure (answers F g keys) (step s r (.values v)) fun y => Keeps s y.2 := by
  unfold step
  cases hr : s.run r with
  | told t rid view live =>
    dsimp only
    split_ifs
    all_goals first
      | exact keeps_self
      | exact keeps_drop rid
      | exact sure_skip fun _ => sure_map.2 (sure_all _ fun _ => keeps_put _)
  | _ => exact keeps_self

/-! ## An attempt that a party has opened -/
/-- The party holds no batch rid, or has dropped it, or has opened attempt a of it. -/
def Closed (rid : Digest) (a : Attempt) (s : State E) : Prop :=
  s.batch rid = none ∨ s.batch rid = some .dropped ∨ ∃ t view x kept, s.batch rid = some (.ready t view x kept) ∧ kept a = none
theorem Closed.keeps {s' : State E} {a} (h : Closed rid a s) (k : Keeps s s') : Closed rid a s' := by
  rcases k rid with e | e <;> rw [Closed, e]
  exacts [h, .inr (.inl rfl)]
/-- In the real game, a request for an attempt that is closed is refused, and every request leaves it closed. -/
theorem step_sign_closed {a sg rid' I m} (h : Closed rid a s) : Sure (answers F g keys) (step s r (.sign sg rid' I m)) fun y =>
    Closed rid a y.2 ∧ (rid' = rid → a ∈ I → y = (.refused, s)) := by
  unfold step
  cases hr : s.run r with
  | idle =>
    dsimp only
    cases hb : s.batch rid' with
    | none => exact ⟨h, fun _ _ => rfl⟩
    | some b =>
      cases b with
      | ready t view x kept =>
        simp only
        by_cases ok : sg = t.signers ∧ I.Nonempty ∧ ∀ a ∈ I, (kept a).isSome
        · rw [if_pos ok]
          refine sure_skip fun _ => sure_skip fun _ => sure_map.2 (sure_all _ fun _ => ⟨?_, fun e m => ?_⟩)
          · by_cases e : rid' = rid
            · subst e
              rcases h with n | n | ⟨t', view', x', kept', e', n⟩
              · rw [hb] at n; cases n
              · rw [hb] at n; cases n
              · rw [hb] at e'
                obtain ⟨rfl, rfl, rfl, rfl⟩ := Batch.ready.inj (Option.some.inj e')
                refine .inr (.inr ⟨_, _, _, _, update_self .., ?_⟩)
                split_ifs <;> first | rfl | exact n
            · have same (u : Run E) (b : Batch E) : ((s.put r u).store rid' b).batch rid = s.batch rid := update_of_ne (Ne.symm e) ..
              unfold Closed; rw [same]; exact h
          · subst e
            rcases h with n | n | ⟨t', view', x', kept', e', n⟩
            · rw [hb] at n; cases n
            · rw [hb] at n; cases n
            · rw [hb] at e'
              obtain ⟨rfl, rfl, rfl, rfl⟩ := Batch.ready.inj (Option.some.inj e')
              exact absurd (ok.2.2 a m) (by simp [n])
        · rw [if_neg ok]; exact ⟨h, fun _ _ => rfl⟩
      | _ => exact ⟨h, fun _ _ => rfl⟩
  | _ => exact ⟨h, fun _ _ => rfl⟩

/-! ## Steps that are those of step -/
/-- st is step on each input but a request. -/
def Agrees (st : State E → ℕ → Input → Code E (Output × State E)) : Prop :=
  ∀ s r y, (∀ sg rid I m, y ≠ .sign sg rid I m) → st s r y = step s r y
theorem agrees_step : Agrees (E := E) step := fun _ _ _ _ => rfl
theorem agrees_cut : Agrees (E := E) stepCut := fun _ _ _ h => stepCut_other h
theorem Agrees.sure {st : State E → ℕ → Input → Code E (Output × State E)} (ag : Agrees st) {y : Input}
    {P : Output × State E → Prop} (h : Sure (answers F g keys) (step s r y) P) (hy : ∀ sg rid I m, y ≠ .sign sg rid I m) :
    Sure (answers F g keys) (st s r y) P := (ag s r y hy).symm ▸ h
end Graupel.Reuse
