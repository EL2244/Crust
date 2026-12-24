import Graupel.Statement.LockHides
/-! # The shared rules, case by case -/
noncomputable section
namespace Graupel.Lock
open Classical Function Common
variable {S : Setting} {M : Type → Type _} [Monad M] {σ E E' : Type} (C : Rules S M σ E) {t : Attempts S E} {τ : S.Attempt}
def Attempts.Opens (t : Attempts S E) (τ : S.Attempt) : Prop := t.stage τ = .new ∧ t.count < S.cap
def Attempts.mark (t : Attempts S E) (τ : S.Attempt) (x : Stage E) : Attempts S E := ⟨t.count + 1, update t.stage τ x⟩
def Attempts.close (t : Attempts S E) (τ : S.Attempt) : Attempts S E := ⟨t.count, update t.stage τ .over⟩
def Rules.after (t : Attempts S E) (τ : S.Attempt) (w : (Fin 16 → S.Value) × σ) :
    Option Picked → M (Option ((Fin 16 → S.Value) × Option Picked) × Attempts S E × σ)
  | none => pure (some (w.1, none), t.mark τ .over, w.2)
  | some a => (fun e => (some (w.1, some a), t.mark τ (.ready (S.hash (w.1 a.pick)) a e.1), e.2)) <$>
      C.picked (τ, S.hash (w.1 a.pick)) a w.2
theorem serve_ora (z : Oracle S) (s) : C.serve (.oracle z) s = (·, s) <$> C.read s.2 z := rfl
theorem serve_opens (h : t.Opens τ) (x s) :
    C.serve (.challenge τ x) (t, s) = C.opens τ s >>= fun w => C.select x w.1 >>= C.after t τ w := by
  simp only [Rules.serve, h.1, if_pos h.2]; rfl
theorem serve_late (h : ¬ t.Opens τ) (x s) : C.serve (.challenge τ x) (t, s) = pure (none, t, s) := by
  simp only [Rules.serve]
  split
  · exact if_neg fun c => h ⟨‹_›, c⟩
  · rfl
theorem serve_ready {c a e} (h : t.stage τ = .ready c a e) (q s) :
    C.serve (.lock τ q) (t, s) = (fun y => (some y, t.close τ, s)) <$> C.answer (τ, c) a e q s := by
  simp only [Rules.serve, h]; rfl
def Attempts.Waits (t : Attempts S E) (τ : S.Attempt) : Prop := ∃ c a e, t.stage τ = .ready c a e
theorem serve_idle (h : ¬ t.Waits τ) (q s) : C.serve (.lock τ q) (t, s) = pure (none, t, s) := by
  simp only [Rules.serve]
  split
  · exact (h ⟨_, _, _, ‹_›⟩).elim
  · rfl
theorem waits_mark {x : Stage E} {k} (h : (t.mark τ x).Waits k) : t.Waits k ∨ k = τ :=
  or_iff_not_imp_right.2 fun e => by simpa only [Attempts.Waits, Attempts.mark, update_of_ne e] using h
theorem waits_close {k} (h : (t.close τ).Waits k) : t.Waits k ∧ k ≠ τ := by
  have e : k ≠ τ := by rintro rfl; obtain ⟨c, a, e, h⟩ := h; simp [Attempts.close] at h
  exact ⟨by simpa only [Attempts.Waits, Attempts.close, update_of_ne e] using h, e⟩
def Stage.dress (f : Seed → Picked → E → E') : Stage E → Stage E'
  | .new => .new | .ready c a e => .ready c a (f c a e) | .over => .over
def Attempts.dress (f : S.Attempt → Seed → Picked → E → E') (t : Attempts S E) : Attempts S E' := ⟨t.count, fun τ => (t.stage τ).dress (f τ)⟩
variable {f f' : S.Attempt → Seed → Picked → E → E'}
theorem dress_update (h : ∀ τ', τ' ≠ τ → f' τ' = f τ') (x : Stage E) :
    (fun τ' => (update t.stage τ x τ').dress (f' τ')) = update (t.dress f).stage τ (x.dress (f' τ)) := by
  funext τ'
  by_cases e : τ' = τ
  · subst e; simp only [update_self]
  · simp only [update_of_ne e, h τ' e, Attempts.dress]
theorem dress_mark (h : ∀ τ', τ' ≠ τ → f' τ' = f τ') (x : Stage E) :
    (t.mark τ x).dress f' = (t.dress f).mark τ (x.dress (f' τ)) := congrArg (Attempts.mk _) (dress_update h x)
theorem dress_close : (t.close τ).dress f = (t.dress f).close τ := congrArg (Attempts.mk _) (dress_update (fun _ _ => rfl) _)
theorem dress_opens : (t.dress f).Opens τ ↔ t.Opens τ := by
  unfold Attempts.Opens Attempts.dress
  cases h : t.stage τ <;> simp [h, Stage.dress]
theorem dress_ready {c a e} (h : t.stage τ = .ready c a e) : (t.dress f).stage τ = .ready c a (f τ c a e) := by
  simp only [Attempts.dress, h, Stage.dress]
theorem dress_waits : (t.dress f).Waits τ ↔ t.Waits τ := by
  unfold Attempts.Waits Attempts.dress
  cases h : t.stage τ <;> simp [h, Stage.dress]
theorem dress_new (new : t.stage τ = .new) (h : ∀ τ', τ' ≠ τ → f' τ' = f τ') : t.dress f' = t.dress f := by
  refine congrArg (Attempts.mk _) (funext fun τ' => ?_)
  by_cases e : τ' = τ
  · subst e; rw [new]; rfl
  · rw [h τ' e]
end Graupel.Lock
