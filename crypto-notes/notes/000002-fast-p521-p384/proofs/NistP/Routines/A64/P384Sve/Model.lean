import NistP.Models.P384Sve.Mul
/-! # P-384 in SVE lanes: [k]P on a state that keeps `W = Q + 2 s` -/
namespace NistP.Routines.A64.P384Sve
open NistP.Formulas NistP.Models.P384Ifma128 NistP.Sched
open NistP.Models.P384Sve hiding window window_spec mul_rel doubles

variable {F : Type} [CommRing F]

/-- The formulas have `n t m Q s z`, and use `Q` and `s` only as `W = Q + 2 s`; the code keeps `n t m W z`. -/
def long (l : List F) : List F := [l.getD 0 0, l.getD 1 0, l.getD 2 0, l.getD 3 0, 0, l.getD 4 0]
def short (l : List F) : List F := [l.getD 0 0, l.getD 1 0, l.getD 2 0, l.getD 3 0 + 2 * l.getD 4 0, l.getD 5 0]
def twice (l : List F) : List F := short (dbl.eval (long l))
/-- Five doublings, the last one, and the addition of the entry `xe ne`. -/
def window (s : List F) (xe ne : F) : List F := short (add.eval (last.eval (long (twice^[5] s)) ++ [xe, ne]))

theorem again {R : P384.Point} {f l} (h : St R f l) : St R f (long (short l)) := by
  obtain ⟨n, t, m, Q, s, z, rfl, x, y, r, a, b, c, d⟩ := h
  exact ⟨_, _, _, _, _, _, rfl, x, y, r, a, b, c, by simp only [short, List.getD_cons_zero, List.getD_cons_succ]; linear_combination d⟩

theorem doubles {R : P384.Point} {f l} (h : St R f (long l)) (j : ℕ) : St ((2 : ℤ) ^ j • R) f (long (twice^[j] l)) := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    rw [Function.iterate_succ_apply', pow_succ', mul_smul]
    exact again (dbl_spec h₂ h₃ ih (two_ne ih.ne)).1

theorem window_spec {R T : P384.Point} {f xe ne l} (h : St R f (long l)) (hT : Entry T f xe ne) (ok : AddOk (2 ^ 6 • R) T) :
    St (T - 2 ^ 6 • R) f (long (window l xe ne)) := by
  have d := doubles h 5
  obtain ⟨n, m, z, e, r⟩ := (dbl_spec h₂ h₃ d (two_ne d.ne)).2
  rw [show (2 : ℤ) • (2 : ℤ) ^ 5 • R = 2 ^ 6 • R by module] at r
  rw [window, e]
  exact again (add_spec h₂ h₃ r hT ok.ne ok.ne_neg)

/-- STATUS: P-384, SVE lanes, `[k]P`, as a relation: if the states begin with the entry of the top digit and each is made from
the one before by a window, the last one gives Jacobian coordinates of `k P`, for every finite point `P` and `1 ≤ k < n`. -/
theorem mul_rel {T} {P : P384.Point} (hP : P ≠ 0) (hT : Table P T) {k : ℕ} (h0 : 0 < k) (hk : k < P384.n)
    (xe ne : ℕ → P384.F) (hr : ∀ w < 64, Row T (recode k).1 w (xe w) (ne w)) (st : ℕ → List P384.F)
    (hs : st 0 = short (start.eval [xe 63, ne 63, T.getD 64 0, 3]))
    (hw : ∀ j < 63, st (j + 1) = window (st j) (xe (62 - j)) (ne (62 - j))) {n t m W z} (e : st 63 = [n, t, m, W, z]) :
    ∃ X Y Z, finish.eval [n, m, z, T.getD 64 0, if (recode k).2 then 1 else 0] = [X, Y, Z] ∧ Rep.jac (k • P) X Y Z := by
  have hc : recode k = p384Six.choose k := by
    show _ = avoid _ (badScalar _ 6) _
    rw [badScalar_384.2.2.2.2.1]; rfl
  have hsafe : Safe _ 6 _ _ := p384Six.safe k h0 hk
  have hcong := p384Six.congr k h0 hk
  have hlt : (p384Six.choose k).1 < 2 ^ (378 + 6) := lt_of_le_of_lt hsafe.le p384Six.bound_lt
  rw [← hc] at hsafe hcong hlt
  generalize recode k = r at *
  obtain ⟨K, neg⟩ := r
  dsimp only at *
  have hn := P384.addOrderOf_eq hP
  have key := hsafe.loop hn (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
    (fun i l A => St (sgn (decide (i % 2 = 0)) • A) (T.getD 64 0) (long l)) (fun i => st (63 - i)) 63
    (fun i hi A h _ ok => by
      obtain ⟨-, h1⟩ := row_entry hT (hr i (by omega))
      rw [oddDigit_add_pow (by omega)] at h1
      have := hw (62 - i) (by omega)
      rw [show 62 - i + 1 = 63 - i by omega, show 62 - (62 - i) = i by omega, show 62 - i = 63 - (i + 1) by omega] at this
      rw [this]
      have q : decide ((i + 1) % 2 = 0) = !decide (i % 2 = 0) := by by_cases c : i % 2 = 0 <;> simp [c] <;> omega
      rw [q] at h
      revert h h1
      cases decide (i % 2 = 0) <;> simp only [sgn, Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false, one_smul, neg_smul] <;> intro h h1
      · have := window_spec h h1 (by rw [neg_nsmul]; exact ok.neg_left)
        rwa [neg_nsmul, sub_neg_eq_add, add_comm] at this
      · have := window_spec h h1 ok.neg_right
        rwa [show ∀ u v : P384.Point, -u - v = -(v + u) from fun u v => by abel] at this)
    (by
      obtain ⟨hf, h1⟩ := row_entry hT (hr 63 (by decide))
      rw [show 6 * 63 = 378 from rfl, oddDigit_top hlt (by decide)] at h1
      rw [Nat.sub_self, hs]
      exact again (start_spec h₃ rfl h1 hf))
  rw [Nat.sub_zero, e] at key
  obtain ⟨X, Y, Z, e', r⟩ := finish_spec h₂ h₃ (St.bare key) neg
  refine ⟨X, Y, Z, e', ?_⟩
  rw [← smul_of_choice hn (x := (K, neg)) hcong]
  cases neg <;> simpa [sgn] using r

end NistP.Routines.A64.P384Sve
