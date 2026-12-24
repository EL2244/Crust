import Refine.GlazeLasting.Statement.Values
import Refine.GlazeProof.Proof.Runs
import Refine.MoulinUnaided.Proof.Driver
/-! # Rules for steps that may refuse and may not end -/
noncomputable section
namespace Refine.GlazeLasting.Pool
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting
open Glaze (Runs)
variable {α β γ δ : Type}
abbrev G := ExceptT error.Abort Option

theorem alike_ok {R : α → β → Prop} {r b} (h : Alike R r (.ok b)) : ∃ a, r = .Ok a ∧ R a b := by
  cases r <;> simp only [Alike] at h
  exact ⟨_, rfl, h⟩
theorem alike_err {R : α → β → Prop} {r e} (h : Alike R r (.error e)) : r = .Err e := by
  cases r <;> simp only [Alike] at h
  rw [h]
theorem alike_either {R : α → β → Prop} {r m} (h : Alike R r m) : (∃ a b, r = .Ok a ∧ m = .ok b ∧ R a b) ∨ ∃ e, r = .Err e ∧ m = .error e := by
  cases m with
  | ok b => obtain ⟨a, e, h⟩ := alike_ok h; exact .inl ⟨a, b, e, rfl, h⟩
  | error e => exact .inr ⟨e, alike_err h, rfl⟩
theorem outcome_unit {r : core.result.Result Unit error.Abort} {m} (h : outcome id r = m) : Alike (fun _ _ => True) r m := by
  subst h; cases r <;> simp [outcome, Alike]
theorem check_eq (a : error.Abort) (b : Bool) : error.check a b = ok (if b then .Ok () else .Err a) := by
  cases b <;> simp [error.check, ct.open]
theorem check_need (a : error.Abort) {b : Bool} {p : Prop} (h : b = true ↔ p) : error.check a b ⦃ r => Alike (fun _ _ => p) r (need p a) ⦄ := by
  rw [check_eq, need]
  cases b
  · have n : ¬ p := fun c => by simpa using h.2 c
    simp [n, Alike]
  · simp [h.1 rfl, Alike]
theorem engine_err {T} (e) : core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual T
    error.Abort.Insts.CoreConvertFromAbort (.Err e) = ok (.Err (.Engine e)) := by
  simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, error.Abort.Insts.CoreConvertFromAbort.from]

theorem run_bind (z : G β) (k : β → G δ) : (z >>= k).run = z.run >>= fun r => match r with | .ok b => (k b).run | .error e => some (.error e) := by
  show (z.run >>= ExceptT.bindCont k) = _
  congr 1; funext r; cases r <;> rfl
theorem lift_ok (b : β) (k : β → G δ) : ((liftM (Except.ok b : Except error.Abort β) : G β) >>= k).run = (k b).run := rfl
theorem lift_err (e) (k : β → G δ) : ((liftM (Except.error e : Except error.Abort β) : G β) >>= k).run = some (.error e) := rfl
variable {x : Result α} {f : α → Result γ} {k : β → G δ} {Q : γ → Except error.Abort δ → Prop}
/-- A step that may refuse and may not end. -/
theorem go_bind {z : G β} {P : α → Except error.Abort β → Prop} (h : Runs x z.run P) (yes : ∀ a b, P a (.ok b) → Runs (f a) (k b).run Q)
    (no : ∀ a e, P a (.error e) → f a ⦃ r => Q r (.error e) ⦄) : Runs (x >>= f) (z >>= k).run Q := by
  rw [run_bind]
  refine Runs.bind h fun a y _ hy => ?_
  cases y with
  | ok b => exact yes a b hy
  | error e => exact Runs.some (no a e hy)
/-- A step that may refuse. -/
theorem go_except {y : Except error.Abort β} {P : α → Except error.Abort β → Prop} (h : x ⦃ a => P a y ⦄)
    (yes : ∀ a b, y = .ok b → P a (.ok b) → Runs (f a) (k b).run Q) (no : ∀ a e, P a (.error e) → f a ⦃ r => Q r (.error e) ⦄) :
    Runs (x >>= f) ((liftM y : G β) >>= k).run Q := by
  refine Runs.step (spec_mono h fun a ha => ?_)
  cases y with
  | ok b => exact yes a b rfl ha
  | error e => exact Runs.some (no a e ha)
/-- A step that may not end. -/
theorem go_option {o : Option β} {P : α → β → Prop} (h : Runs x o P) (yes : ∀ a b, o = some b → P a b → Runs (f a) (k b).run Q) :
    Runs (x >>= f) ((liftM o : G β) >>= k).run Q := by
  cases o with
  | none => exact Runs.bind (g := fun _ => none) h nofun
  | some b => exact Runs.step (spec_mono h fun a ha => yes a b rfl ha)
theorem go_pure {y : Result γ} {b : δ} (h : y ⦃ r => Q r (.ok b) ⦄) : Runs y (pure b : G δ).run Q := Runs.some h
/-- The last step of the text is mapped. -/
theorem go_map {z : G β} {g : β → δ} {P : α → Except error.Abort β → Prop} (h : Runs x z.run P)
    (h' : ∀ a y, P a y → f a ⦃ r => Q r (y.map g) ⦄) : Runs (x >>= f) (g <$> z).run Q := by
  rw [← bind_pure_comp]
  exact go_bind h (fun a b hb => go_pure (h' a _ hb)) fun a e he => h' a _ he
/-- The same for steps that always end. -/
theorem ex_bind {y : Except error.Abort β} {g : β → Except error.Abort δ} {P : α → Except error.Abort β → Prop} (h : x ⦃ a => P a y ⦄)
    (yes : ∀ a b, y = .ok b → P a (.ok b) → f a ⦃ r => Q r (g b) ⦄) (no : ∀ a e, P a (.error e) → f a ⦃ r => Q r (.error e) ⦄) :
    (x >>= f) ⦃ r => Q r (y >>= g) ⦄ := by
  refine spec_bind h fun a ha => ?_
  cases y with
  | ok b => exact yes a b rfl ha
  | error e => exact no a e ha
end Refine.GlazeLasting.Pool
