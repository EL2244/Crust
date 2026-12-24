import Pingo.Squares.Proof.Walk

/-! # The other forms of the programs: lists of assignments, and walks that stand still -/
namespace Pingo.Squares
open Finset Function

theorem exec_append (c c' : Code) (ρ : Reg → ℤ) : Code.exec (c ++ c') ρ = c'.exec (c.exec ρ) := List.foldl_append ..

/-- The registers hold the state `s` of a scan on `n`, and `x` in the register that a scan does not write. -/
def Stores (n x : ℤ) (s : State) (ρ : Reg → ℤ) : Prop :=
  ρ .n = n ∧ ρ .s = isqrt n ∧ ρ .even = x ∧ ρ .found = s.found.toNat ∧ ![ρ .out0, ρ .out1, ρ .out2] = s.out

/-- They hold a walk as well. -/
def Walks (n x y m : ℤ) (w : Walker) (ρ : Reg → ℤ) : Prop := Stores n x w.state ρ ∧ ρ .y = y ∧ ρ .m = m ∧ ρ .u = w.u ∧ ρ .v = w.v

variable {n x y m : ℤ} {ρ : Reg → ℤ}

theorem step_walks {w : Walker} (h : Walks n x y m w ρ) : Walks n x y m (w.step y m) (stepCode.exec ρ) := by
  obtain ⟨⟨h1, h2, h3, h4, h5⟩, h6, h7, h8, h9⟩ := h
  obtain ⟨⟨f, o⟩, u, v⟩ := w
  simp only at h4 h5 h8 h9
  subst h5
  simp only [Walks, Stores, stepCode, keep, Code.exec, List.foldl_cons, List.foldl_nil, Term.eval, update_apply, reduceCtorEq,
    if_true, if_false, h1, h2, h3, h4, h6, h7, h8, h9, Walker.step, true_and, ← sq]
  generalize u ^ 2 + v ^ 2 - m = e
  rcases lt_trichotomy e 0 with he | rfl | he
  · simp [he.le, he.ne, he.not_ge]
  · cases f <;> simp
  · simp [he.ne', he.not_ge]

theorem steps_walks (k : ℕ) : ∀ {w : Walker} {ρ : Reg → ℤ}, Walks n x y m w ρ →
    Walks n x y m ((Walker.step y m)^[k] w) (Code.exec (List.replicate k stepCode).flatten ρ) := by
  induction k with
  | zero => exact id
  | succ k ih => intro w ρ h; rw [List.replicate_succ, List.flatten_cons, exec_append, iterate_succ_apply]; exact ih (step_walks h)

theorem try_stores {s : State} (b j : ℕ) (h : Stores n x s ρ) :
    Stores n x (walk (first n j) (n - first n j ^ 2) (length b j) s) ((tryCode b j).exec ρ) := by
  rw [tryCode, exec_append]
  refine (steps_walks (length b j) ?_).1
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have e : (isqrt n - j) * (1 - if isqrt n - j ≤ 0 then 1 else 0) = first n j := by
    unfold first; split_ifs with h
    · rw [max_eq_right h]; ring
    · rw [max_eq_left (not_le.1 h).le]; ring
  simp only [Walks, Stores, Code.exec, List.foldl_cons, List.foldl_nil, Term.eval, update_apply, reduceCtorEq, if_true,
    if_false, h1, h2, h3, h4, h5, e, ← sq, and_self]

theorem scan_stores (b J : ℕ) (ρ : Reg → ℤ) : Stores (ρ .n) (ρ .even) (run (ρ .n) b J) ((scanCode b J).exec ρ) := by
  induction J with
  | zero =>
    simp only [scanCode, Stores, run, Code.exec, List.range_zero, List.flatMap_nil, List.append_nil, List.foldl_cons,
      List.foldl_nil, Term.eval, update_apply, reduceCtorEq, if_true, if_false, true_and]
    exact ⟨rfl, by ext i; fin_cases i <;> rfl⟩
  | succ J ih =>
    rw [scanCode, List.range_succ, List.flatMap_append, ← List.append_assoc, exec_append, List.flatMap_singleton, run_succ]
    exact try_stores b J ih

theorem fixedSteps_proof : FixedSteps := by
  refine ⟨fun b J ρ => (scan_stores b J ρ).2.2.2.2, fun ρ => ?_, fun ρ => ?_, fun b J => ?_, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · rw [fourCode, exec_append]
    generalize hρ : Code.exec _ ρ = ρ'
    have h1 : ρ' .even = evenRoot (ρ .n) ∧ ρ' .n = ρ .n - evenRoot (ρ .n) ^ 2 := by
      simp only [← hρ, Code.exec, List.foldl_cons, List.foldl_nil, Term.eval, update_apply, reduceCtorEq, if_true, if_false,
        evenRoot, ← sq, and_self]
    obtain ⟨-, -, h2, -, h3⟩ := scan_stores 34 98 ρ'
    rw [h1.2] at h3
    intro ρ''
    rw [four, scan, ← h3, ← h1.1, ← h2]; rfl
  · simp only [restCode, Code.exec, List.foldl_cons, List.foldl_nil, Term.eval, update_apply, reduceCtorEq, if_true, if_false,
      rest, ← sq]
  · induction J with
    | zero => rfl
    | succ J ih =>
      rw [scanCode, List.range_succ, List.flatMap_append, ← List.append_assoc, List.length_append, ← scanCode, ih, steps, steps,
        sum_range_succ, List.flatMap_singleton, tryCode]
      simp [stepCode]; ring

theorem still_stays {p : ℤ × ℤ} (h : p.1 ^ 2 + p.2 ^ 2 = m) (k : ℕ) : (still m)^[k] p = p :=
  iterate_fixed (by simp [still, h]) k

/-- A walk that finds within `k` steps keeps the values at which the standing walk ends. -/
theorem agree (y m : ℤ) (k : ℕ) : ∀ w : Walker, w.state.found = false →
    ((Walker.step y m)^[k] w).state.found = true → ∀ k' ≥ k,
    ((Walker.step y m)^[k] w).state.out = ![y, ((still m)^[k'] (w.u, w.v)).1, ((still m)^[k'] (w.u, w.v)).2] ∧
    ((still m)^[k'] (w.u, w.v)).1 ^ 2 + ((still m)^[k'] (w.u, w.v)).2 ^ 2 = m := by
  induction k with
  | zero => intro w h0 h1; simp [h0] at h1
  | succ k ih =>
    intro w h0 h1 k' hk
    obtain ⟨k'', rfl⟩ : ∃ k'', k' = k'' + 1 := ⟨k' - 1, by omega⟩
    rw [iterate_succ_apply] at h1 ⊢
    by_cases he : w.u ^ 2 + w.v ^ 2 - m = 0
    · have e1 : (w.step y m).state.found = true := if_pos ⟨he, h0⟩
      have e2 : (w.step y m).state.out = ![y, w.u, w.v] := if_pos ⟨he, h0⟩
      obtain ⟨-, h5⟩ := steps_keep (y := y) (m := m) k _ (Or.inl e1)
      rw [still_stays (p := (w.u, w.v)) (by simp only; linarith), h5, e2]
      exact ⟨rfl, by simp only; linarith⟩
    · have miss : ¬(w.u ^ 2 + w.v ^ 2 - m = 0 ∧ w.state.found = false) := fun h => he h.1
      have e1 : (w.step y m).state.found = false := (if_neg miss).trans h0
      have es : still m (w.u, w.v) = ((w.step y m).u, (w.step y m).v) := by
        simp only [still, Walker.step]
        rcases lt_or_gt_of_ne he with h | h
        · rw [if_pos h, if_neg h.not_gt, if_pos h.le, if_pos h.le]
        · rw [if_neg h.not_gt, if_pos h, if_neg h.not_ge, if_neg h.not_ge]
      rw [iterate_succ_apply, es]
      exact ih _ e1 h1 k'' (by omega)

theorem standing_eq {b : ℕ} (hb : Even b) (hn : 0 ≤ n) (h : n < 2 ^ b) (L : ℕ → ℕ) (hL : ∀ j, length b j ≤ L j) (J : ℕ) :
    standing n L J = if (run n b J).found then some (scan n b J) else none := by
  unfold scan
  induction J with
  | zero => rfl
  | succ J ih =>
    have e : standing n L (J + 1) = (standing n L J).or
        (let y := first n J
         let p := (still (n - y ^ 2))^[L J] (0, isqrt (n - y ^ 2))
         if p.1 ^ 2 + p.2 ^ 2 = n - y ^ 2 then some ![y, p.1, p.2] else none) := by
      simp [standing, List.range_succ, List.findSome?_append]
    rw [e, ih, run_succ]
    obtain ⟨f1, f2⟩ := finds_proof (first n J) (n - first n J ^ 2) (length b J) (run n b J)
    cases hf : (run n b J).found
    · by_cases h4 : ∃ u v : ℤ, n - first n J ^ 2 = u ^ 2 + v ^ 2
      · obtain ⟨h5, -⟩ := f1 hf h4 (long_enough hb hn h J)
        obtain ⟨h6, h7⟩ := agree (first n J) (n - first n J ^ 2) (length b J)
          ⟨run n b J, 0, isqrt (n - first n J ^ 2)⟩ hf h5 (L J) (hL J)
        have h6' : (walk (first n J) (n - first n J ^ 2) (length b J) (run n b J)).out = _ := h6
        simp only at h7
        simp [h5, h6', h7]
      · obtain ⟨h5, -⟩ := f2 (Or.inr h4)
        have : ¬(((still (n - first n J ^ 2))^[L J] (0, isqrt (n - first n J ^ 2))).1 ^ 2 +
            ((still (n - first n J ^ 2))^[L J] (0, isqrt (n - first n J ^ 2))).2 ^ 2 = n - first n J ^ 2) :=
          fun h8 => h4 ⟨_, _, h8.symm⟩
        simp [h5, hf, this]
    · obtain ⟨h5, h6⟩ := f2 (Or.inl hf)
      simp [h5, hf, h6]

theorem standing_proof : Standing := by
  intro n b J L hb hn h hL
  rw [standing_eq hb hn h L hL]
  obtain ⟨h1, h2⟩ := run_spec hb hn h J
  exact ⟨fun hr => by rw [(h1 hr).1]; rfl, fun hr => by rw [(h2 hr).1]; rfl⟩

theorem widths_proof : Widths := by
  refine ⟨fun n b j hb hn h => ⟨left_nonneg hn j, left_lt hb hn h j⟩, fun y m k s => ?_⟩
  induction k with
  | zero => simp [walker]
  | succ k ih =>
    rw [walker, iterate_succ_apply', ← walker]
    simp only [Walker.step]
    push_cast
    split_ifs <;> omega

end Pingo.Squares
