import NistP.Scalar.ExactCheck
import NistP.Scalar.ScheduleSound

/-!
# Listing the solutions in an interval, given an exact test for numbers with given high bits
-/
namespace NistP.Sched

/-- `t q j` tells whether some `x` with `x >>> j = q` has the property `P`. -/
def Decides (t : ℕ → ℕ → Bool) (P : ℕ → Prop) : Prop := ∀ q j, t q j = true ↔ ∃ x, x >>> j = q ∧ P x

theorem lt_of_shiftRight_lt {x y j : ℕ} (h : x >>> j < y >>> j) : x < y := by
  by_contra h'
  simp only [Nat.shiftRight_eq_div_pow] at h
  exact absurd (Nat.div_le_div_right (c := 2 ^ j) (not_lt.1 h')) (not_le.2 h)

variable {t : ℕ → ℕ → Bool} {P : ℕ → Prop}

theorem least_spec (h : Decides t P) (j q : ℕ) (hq : t q j = true) :
    least t j q >>> j = q ∧ P (least t j q) ∧ ∀ x, x >>> j = q → P x → least t j q ≤ x := by
  induction j generalizing q with
  | zero =>
    obtain ⟨x, rfl, hx⟩ := (h q 0).1 hq
    exact ⟨rfl, hx, fun y hy _ => hy.ge⟩
  | succ j ih =>
    simp only [least, forceNat_eq, test_eq, Nat.mul_eq, Nat.add_eq, Nat.shiftRight_succ]
    split
    · obtain ⟨h1, h2, h3⟩ := ih _ ‹_›
      refine ⟨by omega, h2, fun x hx hP => ?_⟩
      rcases (show x >>> j = 2 * q ∨ 2 * q < x >>> j by omega) with e | e
      · exact h3 x e hP
      · exact (lt_of_shiftRight_lt (h1 ▸ e)).le
    · rename_i hn
      have no : ∀ x, P x → x >>> j / 2 = q → x >>> j = 2 * q + 1 := fun x hP hx => by
        have : x >>> j ≠ 2 * q := fun e => hn ((h _ _).2 ⟨x, e, hP⟩)
        omega
      obtain ⟨x, hx, hP⟩ := (h q _).1 hq
      obtain ⟨h1, h2, h3⟩ := ih _ ((h _ _).2 ⟨x, no x hP hx, hP⟩)
      exact ⟨by omega, h2, fun y hy hP => h3 y (no y hP hy) hP⟩

theorem climb_spec (h : Decides t P) (r j q : ℕ) :
    (∀ y, climb t r j q = some y → P y ∧ q < y >>> j ∧
      ∀ x, P x → q < x >>> j → x >>> j >>> r = q >>> r → y ≤ x) ∧
    (climb t r j q = none → ∀ x, P x → q < x >>> j → x >>> j >>> r ≠ q >>> r) := by
  induction r generalizing j q with
  | zero => exact ⟨fun y e => by simp [climb] at e, fun _ x _ hx => hx.ne'⟩
  | succ r ih =>
    have e2 : Nat.mod q 2 = q % 2 := rfl
    have e3 : Nat.div q 2 = q / 2 := rfl
    simp only [climb, forceNat_eq, test_eq, Nat.add_eq, e2, e3, Bool.and_eq_true, Nat.beq_eq]
    split
    · rename_i hc
      obtain ⟨h1, h2, h3⟩ := least_spec h j _ hc.2
      refine ⟨fun y e => ?_, fun e => by simp at e⟩
      cases e
      refine ⟨h2, by omega, fun x hP hx _ => ?_⟩
      rcases (show x >>> j = q + 1 ∨ q + 1 < x >>> j by omega) with e | e
      · exact h3 x e hP
      · exact (lt_of_shiftRight_lt (h1 ▸ e)).le
    · rename_i hc
      have up : ∀ x, P x → q < x >>> j → q / 2 < x >>> (j + 1) := fun x hP hx => by
        have : q % 2 = 0 → x >>> j ≠ q + 1 := fun h0 e => hc ⟨h0, (h _ _).2 ⟨x, e, hP⟩⟩
        rw [Nat.shiftRight_succ]; omega
      have sh : ∀ x : ℕ, x >>> j >>> (r + 1) = x >>> (j + 1) >>> r := fun x => by
        rw [Nat.shiftRight_succ_inside, Nat.shiftRight_succ]
      obtain ⟨i1, i2⟩ := ih (j + 1) (q / 2)
      simp only [sh, Nat.shiftRight_succ_inside q]
      refine ⟨fun y e => ?_, fun e x hP hx => i2 e x hP (up x hP hx)⟩
      obtain ⟨h1, h2, h3⟩ := i1 y e
      rw [Nat.shiftRight_succ] at h2
      exact ⟨h1, by omega, fun x hP hx => h3 x hP (up x hP hx)⟩

theorem listFrom_spec (h : Decides t P) {lo hi fix : ℕ}
    (hR : ∀ x, lo ≤ x → x ≤ hi → x >>> fix = lo >>> fix) (c a : ℕ) (ha : lo ≤ a) :
    (∀ x ∈ listFrom t hi fix c a, a ≤ x ∧ x ≤ hi ∧ P x) ∧ (listFrom t hi fix c a).Pairwise (· < ·) ∧
    ((listFrom t hi fix c a).length < c → ∀ x, a ≤ x → x ≤ hi → P x → x ∈ listFrom t hi fix c a) := by
  induction c generalizing a with
  | zero => simp [listFrom]
  | succ c ih =>
    have first : (∀ y, (if t a 0 = true then some a else climb t fix 0 a) = some y → P y ∧ a ≤ y ∧
        ∀ x, P x → a ≤ x → x ≤ hi → y ≤ x) ∧
        ((if t a 0 = true then some a else climb t fix 0 a) = none →
          ∀ x, P x → a ≤ x → ¬ x ≤ hi) := by
      split
      · obtain ⟨x, rfl, hx⟩ := (h a 0).1 ‹_›
        exact ⟨fun y e => by cases e; exact ⟨hx, le_rfl, fun _ _ h _ => h⟩, fun e => by simp at e⟩
      · rename_i hn
        have lt : ∀ x, P x → a ≤ x → a < x := fun x hP hx =>
          lt_of_le_of_ne hx fun e => hn ((h _ _).2 ⟨x, e.symm, hP⟩)
        have same : ∀ x, a ≤ x → x ≤ hi → x >>> 0 >>> fix = a >>> fix := fun x h1 h2 => by
          rw [Nat.shiftRight_zero, hR x (by omega) h2, hR a ha (by omega)]
        obtain ⟨c1, c2⟩ := climb_spec h fix 0 a
        refine ⟨fun y e => ?_, fun e x hP h1 h2 => c2 e x hP (lt x hP h1) (same x h1 h2)⟩
        obtain ⟨h1, h2, h3⟩ := c1 y e
        exact ⟨h1, h2.le, fun x hP h4 h5 => h3 x hP (lt x hP h4) (same x h4 h5)⟩
    simp only [listFrom, forceNat_eq, test_eq, Nat.ble_eq, Nat.add_eq]
    split
    swap
    · exact ⟨by simp, by simp, fun _ x h1 h2 => by omega⟩
    split
    · rename_i e
      exact ⟨by simp, by simp, fun _ x h1 h2 hP => absurd h2 (first.2 e x hP h1)⟩
    · rename_i y e
      obtain ⟨h1, h2, h3⟩ := first.1 y e
      split
      · obtain ⟨i1, i2, i3⟩ := ih (y + 1) (by omega)
        refine ⟨?_, ?_, fun hl x h4 h5 hP => ?_⟩
        · rw [List.forall_mem_cons]
          exact ⟨⟨h2, ‹_›, h1⟩, fun x hx => ⟨by have := (i1 x hx).1; omega, (i1 x hx).2⟩⟩
        · exact List.pairwise_cons.2 ⟨fun x hx => (i1 x hx).1, i2⟩
        · rcases (h3 x hP h4 h5).eq_or_lt with rfl | h6
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (i3 (by simpa using hl) x h6 h5 hP)
      · exact ⟨by simp, by simp, fun _ x h4 h5 hP => by have := h3 x hP h4 h5; omega⟩

end NistP.Sched
