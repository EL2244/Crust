import NistP.Scalar.CombLast
import NistP.Scalar.CombThm

/-!
# Schedules whose last addition may add a point to itself: the theorem
-/
namespace NistP.Sched

theorem safe_append {A : Type*} [AddCommGroup A] {T : ℕ → ℕ → A} {x : ℕ} (ss : List Step)
    (s : Step) (env : List A) :
    Safe T x env (ss ++ [s]) ↔ Safe T x env ss ∧ s.Ok T x (run T x env ss) := by
  induction ss generalizing env with
  | nil => simp [Safe, run]
  | cons t ss ih => simp only [List.cons_append, Safe, run, ih, and_assoc]

/-- For all `k₀ ≤ k < n` and tables of multiples of any finite point: the last step adds registers `a`
and `b`, no step before it is exceptional, its operands are finite and not opposite, and if it is
exceptional they are equal. -/
def OnlyLast (C : Curve) (S : Schedule) (r : Recoding) (k₀ a b : ℕ) : Prop :=
  S.steps.getLast? = some (.add a b) ∧
  ∀ (H : C.Point) (T : ℕ → ℕ → C.Point), H ≠ 0 → S.TablesOk H T → ∀ k, k₀ ≤ k → k < C.n →
    let x := r.x C.n k
    let regs := run T x [] S.steps.dropLast
    Safe T x [] S.steps.dropLast ∧ regs.getD a 0 ≠ 0 ∧ regs.getD b 0 ≠ 0 ∧
      regs.getD a 0 + regs.getD b 0 ≠ 0 ∧ (¬ S.Safe T x → regs.getD a 0 = regs.getD b 0)

theorem Certified.onlyLast (C : Curve) {S : Schedule} {r : Recoding} {D : ℤ} {k₀ a b : ℕ}
    (h : Certified (S.weakLast a b) C.n r D k₀ []) (hl : S.steps.getLast? = some (.add a b)) :
    OnlyLast C S r k₀ a b := by
  refine ⟨hl, fun H T hH hT k hk₀ hk => ?_⟩
  have h1 := (h.sound (C.addOrderOf_eq hH) rfl hT hk₀ hk).2 (by simp)
  simp only [Schedule.Safe, Schedule.weakLast, safe_append, Step.Ok, Step.forbid, Step.mayVanish,
    Lin.eval, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, one_smul,
    add_zero] at h1
  obtain ⟨h1, ⟨h2, h3, h4⟩, -⟩ := h1
  refine ⟨h1, h2, h3, h4, fun hn => by_contra fun hne => hn ?_⟩
  rw [Schedule.Safe, ← List.dropLast_append_getLast? _ hl, safe_append, ok_add, addOk_iff]
  exact ⟨h1, h2, h3, sub_ne_zero.2 hne, h4⟩

end NistP.Sched
