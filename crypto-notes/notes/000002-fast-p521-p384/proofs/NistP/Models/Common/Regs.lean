import NistP.Scalar.CombThm

/-!
# The registers of a safe schedule

What step `i` of a schedule says about register `i` and about the registers that it reads.
-/
namespace NistP.Sched

variable {A : Type*} [AddCommGroup A] {S : Schedule} {T : ℕ → ℕ → A} {x : ℕ}

/-- Register `i` after the whole schedule has run. -/
def Schedule.reg (S : Schedule) (T : ℕ → ℕ → A) (x i : ℕ) : A := (run T x [] S.steps).getD i 0

theorem Schedule.result_eq : S.result T x = S.reg T x S.out := rfl

private theorem take_getD (l : List A) {i j : ℕ} (h : j < i) : (l.take i).getD j 0 = l.getD j 0 := by
  simp [List.getD_eq_getElem?_getD, h]

namespace Schedule
variable {i a b c : ℕ}

/-- The point that a table lookup gives. -/
def looked (T : ℕ → ℕ → A) (x tab : ℕ) (top : Sel) (low : List Sel) : A :=
  if top.eval x then T tab (index x (top.eval x) low) else -T tab (index x (top.eval x) low)

theorem reg_look {tab top low} (h : S.steps[i]? = some (.look tab top low)) :
    S.reg T x i = looked T x tab top low := (step_spec h).1

theorem reg_ne_zero {s : Step} (hs : S.Safe T x) (h : S.steps[i]? = some s) (hz : s.mayVanish = false) :
    S.reg T x i ≠ 0 := by
  have := step_spec (T := T) (x := x) h
  dsimp only at this
  rw [reg, this.1]; exact (this.2 hs).2 hz

theorem reg_neg (h : S.steps[i]? = some (.neg a)) (ha : a < i) : S.reg T x i = -S.reg T x a := by
  have := (step_spec (T := T) (x := x) h).1
  rwa [eval_neg, take_getD _ ha] at this

theorem reg_dbl (hs : S.Safe T x) (h : S.steps[i]? = some (.dbl a)) (ha : a < i) :
    S.reg T x i = S.reg T x a + S.reg T x a ∧ S.reg T x a + S.reg T x a ≠ 0 := by
  have := step_spec (T := T) (x := x) h
  dsimp only at this
  rw [eval_dbl, ok_dbl, take_getD _ ha] at this
  exact ⟨this.1, this.2 hs⟩

theorem reg_add (hs : S.Safe T x) (h : S.steps[i]? = some (.add a b)) (ha : a < i) (hb : b < i) :
    S.reg T x i = S.reg T x a + S.reg T x b ∧ AddOk (S.reg T x a) (S.reg T x b) := by
  have := step_spec (T := T) (x := x) h
  dsimp only at this
  rw [eval_add, ok_add, take_getD _ ha, take_getD _ hb] at this
  exact ⟨this.1, this.2 hs⟩

theorem reg_sub (hs : S.Safe T x) (h : S.steps[i]? = some (.sub a b)) (ha : a < i) (hb : b < i) :
    S.reg T x i = S.reg T x a - S.reg T x b ∧ AddOk (S.reg T x a) (S.reg T x b) := by
  have := step_spec (T := T) (x := x) h
  dsimp only at this
  rw [eval_sub, ok_sub, take_getD _ ha, take_getD _ hb] at this
  exact ⟨this.1, this.2 hs⟩

theorem reg_dblAdd (hs : S.Safe T x) (h : S.steps[i]? = some (.dblAdd a b)) (ha : a < i) (hb : b < i) :
    S.reg T x i = S.reg T x a + S.reg T x a + S.reg T x b ∧ DblAddOk (S.reg T x a) (S.reg T x b) := by
  have := step_spec (T := T) (x := x) h
  dsimp only at this
  rw [eval_dblAdd, ok_dblAdd, take_getD _ ha, take_getD _ hb] at this
  exact ⟨this.1, this.2 hs⟩

/-- `2 A + B` by a formula that allows `B = -A`. -/
theorem reg_dblAdd_opp (hs : S.Safe T x) (h : S.steps[i]? = some (.dblAdd a b true)) (ha : a < i) (hb : b < i) :
    S.reg T x i = S.reg T x a + S.reg T x a + S.reg T x b ∧ S.reg T x a ≠ S.reg T x b ∧
      S.reg T x a + S.reg T x a + S.reg T x b ≠ 0 := by
  have := step_spec (T := T) (x := x) h
  dsimp only at this
  rw [eval_dblAdd, ok_dblAdd_opp, take_getD _ ha, take_getD _ hb] at this
  exact ⟨this.1, (this.2 hs).2.2⟩

theorem reg_add3 (hs : S.Safe T x) (h : S.steps[i]? = some (.add3 a b c)) (ha : a < i) (hb : b < i)
    (hc : c < i) :
    S.reg T x i = S.reg T x a + S.reg T x b + S.reg T x c ∧ AddOk (S.reg T x a) (S.reg T x b) ∧
      AddOk (S.reg T x a + S.reg T x b) (S.reg T x c) := by
  have := step_spec (T := T) (x := x) h
  dsimp only at this
  rw [eval_add3, ok_add3, take_getD _ ha, take_getD _ hb, take_getD _ hc] at this
  exact ⟨this.1, this.2 hs⟩

theorem reg_col (hs : S.Safe T x) (h : S.steps[i]? = some (.col a b c)) (ha : a < i) (hb : b < i)
    (hc : c < i) :
    S.reg T x i = (S.reg T x a + S.reg T x b) + (S.reg T x a + S.reg T x c) ∧
      AddOk (S.reg T x a) (S.reg T x b) ∧ AddOk (S.reg T x a) (S.reg T x c) ∧
      AddOk (S.reg T x a + S.reg T x b) (S.reg T x a + S.reg T x c) := by
  have := step_spec (T := T) (x := x) h
  dsimp only at this
  rw [eval_col, ok_col, take_getD _ ha, take_getD _ hb, take_getD _ hc] at this
  exact ⟨this.1, this.2 hs⟩

end Schedule
end NistP.Sched
