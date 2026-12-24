import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import NistP.Inversion.Divstep

/-!
# Invariants of divsteps

For every rule: `f` stays odd, the greatest common divisor is kept, `max(|f|, |g|)` never grows, and
`g = 0` is final.
-/
namespace NistP.Inversion

theorem sign_cases (b : Bool) : sign b = 1 ∨ sign b = -1 := by cases b <;> simp [sign]

theorem bit_cases (b : Bool) : bit b = 0 ∨ bit b = 1 := by cases b <;> simp [bit]

/-- The three cases of a step from an odd `f`, as exact linear relations. -/
theorem step_cases (k : Kind) (s : State) (hf : s.f % 2 = 1) :
    (s.g % 2 = 0 ∧ (step k s).y = s.y + bit k.inc ∧ (step k s).f = s.f ∧ 2 * (step k s).g = s.g) ∨
    (s.g % 2 = 1 ∧ 0 ≤ s.y ∧ (step k s).y = -s.y - bit k.off ∧ (step k s).f = s.g ∧
      2 * (step k s).g = s.g + sign k.swapAdd * s.f) ∨
    (s.g % 2 = 1 ∧ s.y < 0 ∧ (step k s).y = s.y + bit k.inc ∧ (step k s).f = s.f ∧
      2 * (step k s).g = s.g + sign k.keepAdd * s.f) := by
  unfold step
  by_cases hg : s.g % 2 = 0
  · left; simp only [hg, ite_true, true_and]; omega
  · right
    by_cases hy : 0 ≤ s.y
    · left; simp only [hg, hy, ite_true, ite_false, true_and]
      rcases sign_cases k.swapAdd with h | h <;> rw [h] <;> omega
    · right; simp only [hg, hy, ite_false, true_and]
      rcases sign_cases k.keepAdd with h | h <;> rw [h] <;> omega

theorem step_odd (k : Kind) (s : State) (hf : s.f % 2 = 1) : (step k s).f % 2 = 1 := by
  rcases step_cases k s hf with h | h | h <;> omega

/-- STATUS: under every rule `f` stays odd. -/
theorem run_odd (r : Rule) (s : State) (hf : s.f % 2 = 1) (n : Nat) : (run r s n).f % 2 = 1 := by
  induction n with
  | zero => exact hf
  | succ n ih => exact step_odd _ _ ih

private theorem gcd_half (f g : Int) (hf : f % 2 = 1) : Int.gcd f (2 * g) = Int.gcd f g := by
  have h2 : Int.gcd f 2 = 1 := by
    have : f = 1 + 2 * (f / 2) := by omega
    rw [this, Int.gcd_comm, Int.gcd_add_mul_left_right]; rfl
  have h2' : Nat.Coprime 2 f.natAbs := by
    rw [Nat.coprime_comm]; exact h2
  unfold Int.gcd
  rw [Int.natAbs_mul]
  exact Nat.Coprime.gcd_mul_left_cancel_right _ h2'

theorem step_gcd (k : Kind) (s : State) (hf : s.f % 2 = 1) :
    Int.gcd (step k s).f (step k s).g = Int.gcd s.f s.g := by
  rw [← gcd_half _ _ (step_odd k s hf)]
  rcases step_cases k s hf with ⟨_, _, h1, h2⟩ | ⟨_, _, _, h1, h2⟩ | ⟨_, _, _, h1, h2⟩ <;> rw [h1, h2]
  · rw [Int.gcd_comm s.f]
    rcases sign_cases k.swapAdd with h | h <;> rw [h]
    · simp
    · rw [show s.g + -1 * s.f = s.g - s.f by ring]; simp
  · simp

/-- STATUS: under every rule the greatest common divisor of `f` and `g` is kept. -/
theorem run_gcd (r : Rule) (s : State) (hf : s.f % 2 = 1) (n : Nat) :
    Int.gcd (run r s n).f (run r s n).g = Int.gcd s.f s.g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [← ih]; exact step_gcd _ _ (run_odd r s hf n)

theorem run_add (r : Rule) (s : State) (m n : Nat) :
    run r s (m + n) = run (r.drop m) (run r s m) n := by
  induction n with
  | zero => rfl
  | succ n ih => show step _ (run r s (m + n)) = _; rw [ih]; rfl

theorem run_congr {r r' : Rule} (s : State) (n : Nat) (h : ∀ k < n, r k = r' k) :
    run r s n = run r' s n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show step _ _ = step _ _
    rw [ih fun k hk => h k (by omega), h n (by omega)]

theorem run_append (r r' : Rule) (s : State) (m n : Nat) :
    run (r.append m r') s (m + n) = run r' (run r s m) n := by
  rw [run_add, run_congr (r := r.append m r') (r' := r) s m (fun k hk => by simp [Rule.append, hk])]
  exact run_congr _ _ fun k _ => by simp [Rule.append, Rule.drop]

theorem halfDelta_drop (m : Nat) : halfDelta.drop m = halfDelta := rfl

theorem step_of_g_zero (k : Kind) (s : State) (hg : s.g = 0) :
    (step k s).g = 0 ∧ (step k s).f = s.f := by
  simp [step, hg]

/-- STATUS: once `g = 0`, further steps leave `f` and `g` unchanged. -/
theorem run_of_g_zero (r : Rule) (s : State) {m n : Nat} (hmn : m ≤ n) (hg : (run r s m).g = 0) :
    (run r s n).g = 0 ∧ (run r s n).f = (run r s m).f := by
  induction n, hmn using Nat.le_induction with
  | base => exact ⟨hg, rfl⟩
  | succ n _ ih =>
    have := step_of_g_zero (r n) (run r s n) ih.1
    exact ⟨this.1, this.2.trans ih.2⟩

/-- When `g = 0`, `|f|` is the greatest common divisor of the inputs. -/
theorem natAbs_f_of_g_zero (r : Rule) (s : State) (hf : s.f % 2 = 1) (n : Nat)
    (hg : (run r s n).g = 0) : (run r s n).f.natAbs = Int.gcd s.f s.g := by
  rw [← run_gcd r s hf n, hg, Int.gcd_zero_right]

theorem step_abs_le (k : Kind) (s : State) (hf : s.f % 2 = 1) {B : Int} (h1 : |s.f| ≤ B)
    (h2 : |s.g| ≤ B) : |(step k s).f| ≤ B ∧ |(step k s).g| ≤ B := by
  rw [abs_le] at h1 h2; rw [abs_le, abs_le]
  rcases step_cases k s hf with h | h | h
  · omega
  · rcases sign_cases k.swapAdd with e | e <;> rw [e] at h <;> omega
  · rcases sign_cases k.keepAdd with e | e <;> rw [e] at h <;> omega

/-- STATUS: under every rule a common bound on `|f|` and `|g|` holds after any number of steps. -/
theorem run_abs_le (r : Rule) (s : State) (hf : s.f % 2 = 1) {B : Int} (h1 : |s.f| ≤ B)
    (h2 : |s.g| ≤ B) (n : Nat) : |(run r s n).f| ≤ B ∧ |(run r s n).g| ≤ B := by
  induction n with
  | zero => exact ⟨h1, h2⟩
  | succ n ih => exact step_abs_le _ _ (run_odd r s hf n) ih.1 ih.2

/-- The counter moves by at most one in absolute value. -/
theorem step_y_abs_le (k : Kind) (s : State) : |(step k s).y| ≤ |s.y| + 1 := by
  have := bit_cases k.inc; have := bit_cases k.off
  have := le_abs_self s.y; have := neg_abs_le s.y
  rw [abs_le]; unfold step
  split_ifs <;> simp only <;> omega

/-- STATUS: after `n` steps the counter has grown by at most `n` in absolute value. -/
theorem run_y_abs_le (r : Rule) (s : State) (n : Nat) : |(run r s n).y| ≤ |s.y| + n := by
  induction n with
  | zero => simp [run]
  | succ n ih =>
    have := step_y_abs_le (r n) (run r s n)
    show |(step _ _).y| ≤ _
    push_cast; omega

/-- A step commutes with `(f, g) ↦ (-f, -g)`. -/
theorem step_neg (k : Kind) (y f g : Int) (hf : f % 2 = 1) :
    step k ⟨y, -f, -g⟩ = ⟨(step k ⟨y, f, g⟩).y, -(step k ⟨y, f, g⟩).f, -(step k ⟨y, f, g⟩).g⟩ := by
  have a := step_cases k ⟨y, f, g⟩ hf
  have b := step_cases k ⟨y, -f, -g⟩ (by show -f % 2 = 1; omega)
  generalize step k ⟨y, -f, -g⟩ = u at b
  generalize step k ⟨y, f, g⟩ = v at a
  cases u; simp only [State.mk.injEq, mul_neg] at *
  omega

/-- STATUS: the half-delta kind is the divstep of the literature with `δ = y + 1/2`, written on `2δ`. -/
theorem halfKind_eq (y f g : Int) :
    divstepDoubled (2 * y + 1) f g =
      (2 * (step halfKind ⟨y, f, g⟩).y + 1, (step halfKind ⟨y, f, g⟩).f, (step halfKind ⟨y, f, g⟩).g) := by
  unfold divstepDoubled step halfKind
  rcases Int.emod_two_eq_zero_or_one g with h | h <;> by_cases hy : 0 ≤ y <;>
    simp [h, hy, sign, bit, show (0 < 2 * y + 1) = (0 ≤ y) from propext (by omega), sub_eq_add_neg] <;>
    ring

/-- STATUS: the kind `oneKind` is the divstep of Bernstein and Yang with `δ = y + 1`. -/
theorem oneKind_eq (y f g : Int) :
    divstep (y + 1) f g =
      ((step oneKind ⟨y, f, g⟩).y + 1, (step oneKind ⟨y, f, g⟩).f, (step oneKind ⟨y, f, g⟩).g) := by
  unfold divstep step oneKind
  rcases Int.emod_two_eq_zero_or_one g with h | h <;> by_cases hy : 0 ≤ y <;>
    simp [h, hy, sign, bit, show (0 < y + 1) = (0 ≤ y) from propext (by omega), sub_eq_add_neg] <;>
    ring

end NistP.Inversion
