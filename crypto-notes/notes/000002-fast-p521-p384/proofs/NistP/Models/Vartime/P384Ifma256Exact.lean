import NistP.Models.Vartime.P384Ifma256
import NistP.Models.Vartime.ColumnRels
import Batteries.Tactic.OpenPrivate
/-!
# P-384, IFMA-256 design, variable time: `Z = 0` only if a relation of the columns holds
-/
set_option exponentiation.threshold 400

namespace NistP.Models.Vartime.P384Ifma256
open NistP.Formulas NistP.Sched NistP.Models.P384Avx512f
open private first_exact middle_exact share_eq look_jac from NistP.Models.Vartime.P384Ifma256

section Levels
variable {A B : ℕ → P384.Point} {a b : ℕ → P384.F × P384.F} {F : P384.F}

private theorem first_ne (h : ∀ k < 12, Rep.jac (A k) (a k).1 (a k).2 F ∧ Rep.jac (B k) (b k).1 (b k).2 F)
    (ne : ∀ k < 12, A k ≠ B k ∧ A k ≠ -B k) : nth (firstSums a b) 24 ≠ 0 := by
  obtain ⟨X0, Y0, X1, Y1, X2, Y2, X3, Y3, X4, Y4, X5, Y5, X6, Y6, X7, Y7, X8, Y8, X9, Y9, X10, Y10, X11, Y11, D, ε⟩ := minus_twelve_sums.shape (𝔽 := P384.F)
    ((b 0).1 - (a 0).1) ((a 0).1 + (b 0).1) ((a 0).2 - (b 0).2) ((a 0).2 + (b 0).2)
    ((b 1).1 - (a 1).1) ((a 1).1 + (b 1).1) ((a 1).2 - (b 1).2) ((a 1).2 + (b 1).2)
    ((b 2).1 - (a 2).1) ((a 2).1 + (b 2).1) ((a 2).2 - (b 2).2) ((a 2).2 + (b 2).2)
    ((b 3).1 - (a 3).1) ((a 3).1 + (b 3).1) ((a 3).2 - (b 3).2) ((a 3).2 + (b 3).2)
    ((b 4).1 - (a 4).1) ((a 4).1 + (b 4).1) ((a 4).2 - (b 4).2) ((a 4).2 + (b 4).2)
    ((b 5).1 - (a 5).1) ((a 5).1 + (b 5).1) ((a 5).2 - (b 5).2) ((a 5).2 + (b 5).2)
    ((b 6).1 - (a 6).1) ((a 6).1 + (b 6).1) ((a 6).2 - (b 6).2) ((a 6).2 + (b 6).2)
    ((b 7).1 - (a 7).1) ((a 7).1 + (b 7).1) ((a 7).2 - (b 7).2) ((a 7).2 + (b 7).2)
    ((b 8).1 - (a 8).1) ((a 8).1 + (b 8).1) ((a 8).2 - (b 8).2) ((a 8).2 + (b 8).2)
    ((b 9).1 - (a 9).1) ((a 9).1 + (b 9).1) ((a 9).2 - (b 9).2) ((a 9).2 + (b 9).2)
    ((b 10).1 - (a 10).1) ((a 10).1 + (b 10).1) ((a 10).2 - (b 10).2) ((a 10).2 + (b 10).2)
    ((b 11).1 - (a 11).1) ((a 11).1 + (b 11).1) ((a 11).2 - (b 11).2) ((a 11).2 + (b 11).2)
  rw [show firstSums a b = _ from ε]
  exact right_ne_zero_of_mul (left_ne_zero_of_mul (minus_twelve_sums.correct two_ne384 three_ne384
    (h 0 (by omega)).1 (h 0 (by omega)).2 (h 1 (by omega)).1 (h 1 (by omega)).2 (h 2 (by omega)).1 (h 2 (by omega)).2 (h 3 (by omega)).1 (h 3 (by omega)).2 (h 4 (by omega)).1 (h 4 (by omega)).2 (h 5 (by omega)).1 (h 5 (by omega)).2 (h 6 (by omega)).1 (h 6 (by omega)).2 (h 7 (by omega)).1 (h 7 (by omega)).2 (h 8 (by omega)).1 (h 8 (by omega)).2 (h 9 (by omega)).1 (h 9 (by omega)).2 (h 10 (by omega)).1 (h 10 (by omega)).2 (h 11 (by omega)).1 (h 11 (by omega)).2
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ε
    (ne 0 (by omega)).1 (ne 0 (by omega)).2 (ne 1 (by omega)).1 (ne 1 (by omega)).2 (ne 2 (by omega)).1 (ne 2 (by omega)).2 (ne 3 (by omega)).1 (ne 3 (by omega)).2
    (ne 4 (by omega)).1 (ne 4 (by omega)).2 (ne 5 (by omega)).1 (ne 5 (by omega)).2 (ne 6 (by omega)).1 (ne 6 (by omega)).2 (ne 7 (by omega)).1 (ne 7 (by omega)).2
    (ne 8 (by omega)).1 (ne 8 (by omega)).2 (ne 9 (by omega)).1 (ne 9 (by omega)).2 (ne 10 (by omega)).1 (ne 10 (by omega)).2 (ne 11 (by omega)).1 (ne 11 (by omega)).2).1.over.2)

private theorem middle_ne {D Z : P384.F}
    (h : ∀ k < 6, Rep.jac (A k) (a k).1 (a k).2 (2 * D * Z) ∧ Rep.jac (B k) (b k).1 (b k).2 (2 * D * Z))
    (h' : ∀ k < 6, Rep.aff (A (k + 6)) (a (k + 6)).1 (a (k + 6)).2 ∧ Rep.aff (B (k + 6)) (b (k + 6)).1 (b (k + 6)).2)
    (ne : ∀ k < 12, A k ≠ B k ∧ A k ≠ -B k) : nth (middleSums a b D Z) 24 ≠ 0 := by
  obtain ⟨X0, Y0, X1, Y1, X2, Y2, X3, Y3, X4, Y4, X5, Y5, X6, Y6, X7, Y7, X8, Y8, X9, Y9, X10, Y10, X11, Y11, E, ε⟩ := minus_twelve_sums_six_affine.shape (𝔽 := P384.F)
    ((b 0).1 - (a 0).1) ((a 0).1 + (b 0).1) ((b 0).2 - (a 0).2) ((a 0).2 + (b 0).2)
    ((b 1).1 - (a 1).1) ((a 1).1 + (b 1).1) ((b 1).2 - (a 1).2) ((a 1).2 + (b 1).2)
    ((b 2).1 - (a 2).1) ((a 2).1 + (b 2).1) ((b 2).2 - (a 2).2) ((a 2).2 + (b 2).2)
    ((b 3).1 - (a 3).1) ((a 3).1 + (b 3).1) ((b 3).2 - (a 3).2) ((a 3).2 + (b 3).2)
    ((b 4).1 - (a 4).1) ((a 4).1 + (b 4).1) ((b 4).2 - (a 4).2) ((a 4).2 + (b 4).2)
    ((b 5).1 - (a 5).1) ((a 5).1 + (b 5).1) ((b 5).2 - (a 5).2) ((a 5).2 + (b 5).2)
    ((b 6).1 - (a 6).1) ((a 6).1 + (b 6).1) ((a 6).2 - (b 6).2) ((a 6).2 + (b 6).2)
    ((b 7).1 - (a 7).1) ((a 7).1 + (b 7).1) ((a 7).2 - (b 7).2) ((a 7).2 + (b 7).2)
    ((b 8).1 - (a 8).1) ((a 8).1 + (b 8).1) ((a 8).2 - (b 8).2) ((a 8).2 + (b 8).2)
    ((b 9).1 - (a 9).1) ((a 9).1 + (b 9).1) ((a 9).2 - (b 9).2) ((a 9).2 + (b 9).2)
    ((b 10).1 - (a 10).1) ((a 10).1 + (b 10).1) ((a 10).2 - (b 10).2) ((a 10).2 + (b 10).2)
    ((b 11).1 - (a 11).1) ((a 11).1 + (b 11).1) ((a 11).2 - (b 11).2) ((a 11).2 + (b 11).2) D Z
  rw [show middleSums a b D Z = _ from ε]
  exact right_ne_zero_of_mul (left_ne_zero_of_mul (minus_twelve_sums_six_affine.correct two_ne384 three_ne384
    (h 0 (by omega)).1 (h 0 (by omega)).2 (h 1 (by omega)).1 (h 1 (by omega)).2 (h 2 (by omega)).1 (h 2 (by omega)).2 (h 3 (by omega)).1 (h 3 (by omega)).2 (h 4 (by omega)).1 (h 4 (by omega)).2 (h 5 (by omega)).1 (h 5 (by omega)).2
    (h' 0 (by omega)).1 (h' 0 (by omega)).2 (h' 1 (by omega)).1 (h' 1 (by omega)).2 (h' 2 (by omega)).1 (h' 2 (by omega)).2 (h' 3 (by omega)).1 (h' 3 (by omega)).2 (h' 4 (by omega)).1 (h' 4 (by omega)).2 (h' 5 (by omega)).1 (h' 5 (by omega)).2
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ε
    (ne 0 (by omega)).1 (ne 0 (by omega)).2 (ne 1 (by omega)).1 (ne 1 (by omega)).2 (ne 2 (by omega)).1 (ne 2 (by omega)).2 (ne 3 (by omega)).1 (ne 3 (by omega)).2
    (ne 4 (by omega)).1 (ne 4 (by omega)).2 (ne 5 (by omega)).1 (ne 5 (by omega)).2 (ne 6 (by omega)).1 (ne 6 (by omega)).2 (ne 7 (by omega)).1 (ne 7 (by omega)).2
    (ne 8 (by omega)).1 (ne 8 (by omega)).2 (ne 9 (by omega)).1 (ne 9 (by omega)).2 (ne 10 (by omega)).1 (ne 10 (by omega)).2 (ne 11 (by omega)).1 (ne 11 (by omega)).2).1.over.2)

end Levels

variable {E G : ℕ → ℕ → P384.Point} {e g : ℕ → ℕ → P384.F × P384.F} {p q : P384.F}

theorem frame_ne (hE : ∀ c < 24, ∀ j < 4, Rep.jac (E c j) (e c j).1 (e c j).2 (p * q))
    (hG : ∀ c < 24, ∀ h < 2, Rep.aff (G c h) (g c h).1 (g c h).2)
    (ne : ∀ c < 24, Apart (E c 0) (E c 1) ∧ Apart (E c 2) (E c 3) ∧ Apart (G c 0) (G c 1) ∧ Apart (E c 0 + E c 1) (E c 2 + E c 3) ∧
      Apart (E c 0 + E c 1 + (E c 2 + E c 3)) (G c 0 + G c 1)) : frame p q (middle e g p q) ≠ 0 := by
  have nz : ∀ l < 4, share (middle e g p q l) ≠ 0 := fun l hl => by
    have h₁ : ∀ k < 12, _ := fun k hk => And.intro (hE (4 * (k % 6) + l) (by omega) (2 * (k / 6)) (by omega))
      (hE (4 * (k % 6) + l) (by omega) (2 * (k / 6) + 1) (by omega))
    have hD := first_ne h₁ fun k hk => by
      obtain z | z : k / 6 = 0 ∨ k / 6 = 1 := by omega
      · rw [z]; exact (ne (4 * (k % 6) + l) (by omega)).1
      · rw [z]; exact (ne (4 * (k % 6) + l) (by omega)).2.1
    have f := first_exact h₁ hD
    have h₂ : ∀ k < 6, Rep.jac (-E (4 * k + l) 0 - E (4 * k + l) 1) (pt (first e l) k).1 (pt (first e l) k).2
        (2 * nth (first e l) 24 * (p * q)) ∧ Rep.jac (-E (4 * k + l) 2 - E (4 * k + l) 3) (pt (first e l) (k + 6)).1
        (pt (first e l) (k + 6)).2 (2 * nth (first e l) 24 * (p * q)) := fun k hk => by
      have f₁ := f k (by omega)
      have f₂ := f (k + 6) (by omega)
      simp only [show k % 6 = k by omega, show k / 6 = 0 by omega, show (k + 6) % 6 = k by omega,
        show (k + 6) / 6 = 1 by omega] at f₁ f₂
      exact ⟨f₁, f₂⟩
    let A := fun k => if k < 6 then -E (4 * k + l) 0 - E (4 * k + l) 1 else G (4 * (k - 6) + l) 0
    let B := fun k => if k < 6 then -E (4 * k + l) 2 - E (4 * k + l) 3 else G (4 * (k - 6) + l) 1
    have k₁ : ∀ k < 6, Rep.jac (A k) (if k < 6 then pt (first e l) k else g (4 * (k - 6) + l) 0).1
        (if k < 6 then pt (first e l) k else g (4 * (k - 6) + l) 0).2 (2 * nth (first e l) 24 * (p * q)) ∧
        Rep.jac (B k) (if k < 6 then pt (first e l) (k + 6) else g (4 * (k - 6) + l) 1).1
        (if k < 6 then pt (first e l) (k + 6) else g (4 * (k - 6) + l) 1).2 (2 * nth (first e l) 24 * (p * q)) := fun k hk => by
      simp only [A, B, hk, ite_true]; exact h₂ k hk
    have k₂ : ∀ k < 6, Rep.aff (A (k + 6)) (if k + 6 < 6 then pt (first e l) (k + 6) else g (4 * (k + 6 - 6) + l) 0).1
        (if k + 6 < 6 then pt (first e l) (k + 6) else g (4 * (k + 6 - 6) + l) 0).2 ∧
        Rep.aff (B (k + 6)) (if k + 6 < 6 then pt (first e l) (k + 6 + 6) else g (4 * (k + 6 - 6) + l) 1).1
        (if k + 6 < 6 then pt (first e l) (k + 6 + 6) else g (4 * (k + 6 - 6) + l) 1).2 := fun k hk => by
      simp only [A, B, show ¬ k + 6 < 6 by omega, ite_false]
      exact ⟨hG _ (by omega) _ (by omega), hG _ (by omega) _ (by omega)⟩
    have hM : nth (middle e g p q l) 24 ≠ 0 := middle_ne (A := A) (B := B) k₁ k₂ fun k hk => by
      by_cases c : k < 6
      · simp only [A, B, c, ite_true, ← neg_add']
        simpa only [sgn, ite_true, neg_one_smul, Apart] using (ne (4 * k + l) (by omega)).2.2.2.1.signs true true
      · simp only [A, B, c, ite_false]
        exact (ne _ (by omega)).2.2.1
    have m : ∀ k < 12, Rep.jac (-A k - B k) (pt (middle e g p q l) k).1 (pt (middle e g p q l) k).2
      (2 * nth (middle e g p q l) 24 * (p * q)) := (middle_exact (A := A) (B := B) hM).2 k₁ k₂
    have gap : ∀ k < 6, (pt (middle e g p q l) (k + 6)).1 - (pt (middle e g p q l) k).1 ≠ 0 := fun k hk => by
      have := (ne (4 * k + l) (by omega)).2.2.2.2
      refine (Over.sub_ne_zero_iff (m k (by omega)).over.2 (m (k + 6) (by omega)).over.1 (m k (by omega)).over.1).2 ?_
      simp only [A, B, hk, show ¬ k + 6 < 6 by omega, ite_true, ite_false, Nat.add_sub_cancel]
      exact ⟨fun z => this.2 (by linear_combination (norm := abel) -z), fun z => this.1 (by linear_combination (norm := abel) z)⟩
    rw [share_eq]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (gap 0 (by omega)) (gap 1 (by omega)))
      (gap 2 (by omega))) (gap 3 (by omega))) (gap 4 (by omega))) (gap 5 (by omega))) hM
  have pq := (hE 0 (by omega) 0 (by omega)).over.2
  have four : ((4 : ℤ) : P384.F) ≠ 0 := by
    rw [show ((4 : ℤ) : P384.F) = 2 * 2 by norm_num]; exact mul_ne_zero two_ne384 two_ne384
  exact mul_ne_zero (mul_ne_zero four (mul_ne_zero (left_ne_zero_of_mul pq) (mul_ne_zero (nz 0 (by omega)) (nz 1 (by omega)))))
    (mul_ne_zero (right_ne_zero_of_mul pq) (mul_ne_zero (nz 2 (by omega)) (nz 3 (by omega))))

section Horner
variable {a b : P384.F}

private def Live (A : Pt a b) (s : List P384.F) : Prop :=
  ∃ X N Z f₁ f₂ f₃, s = [X, N, Z, f₁, f₂, f₃] ∧ Rep.jacLineP A X N Z f₁ f₂ f₃

private theorem Live.double {A : Pt a b} {s : List P384.F} (h : Live A s) (h2 : A ≠ 0 → (2 : ℤ) • A ≠ 0) :
    Live ((-2 : ℤ) • A) (double s) := by
  obtain ⟨X, N, Z, f₁, f₂, f₃, rfl, h⟩ := h
  obtain ⟨X', N', Z', D, l, ε⟩ := dbl_line_neg_5m3s.shape X N Z f₁ f₂ f₃
  exact ⟨X', N', Z', D, D, l, by rw [P384Ifma256.double, ε]; rfl,
    dbl_line_neg_5m3s.correct two_ne384 three_ne384 h ε (h2 h.choose_spec.choose_spec.1.ne_zero)⟩

private theorem Live.add {A T : Pt a b} {s : List P384.F} {x n : P384.F} (h : Live A s) (hT : Rep.affN T x n) (h1 : A ≠ T) (h2 : A ≠ -T) :
    Live (-(A + T)) (madd_line_neg_8m3s.prog.eval (s.take 3 ++ [x, n])) := by
  obtain ⟨X, N, Z, f₁, f₂, f₃, rfl, x₁, y₁, p₁, hZ, hX, hN, -⟩ := h
  obtain ⟨X', N', Z', E, D, r, ε⟩ := madd_line_neg_8m3s.shape X N Z x n
  obtain ⟨x', y', p', hZ', hX', hN', hL⟩ := madd_line_neg_8m3s.correct two_ne384 three_ne384 ⟨x₁, y₁, p₁, hZ, hX, hN⟩ hT ε h1 h2
  exact ⟨X', N', Z', E, D, r, ε, x', y', by rwa [neg_add'], hZ', hX', hN', by linear_combination hL⟩

end Horner

theorem result_ne {w : ℕ} (hw : w % 2 = 0) {col : ℕ → P384.F × P384.F} {Z : P384.F} {C S : ℕ → P384.Point} (hZ : Z ≠ 0)
    (hc : ∀ c < 24, Rep.jacN (sgn (c % 2 == 1) • C c) (col c).1 (col c).2 Z) (h0 : S 0 = C 23)
    (hS : ∀ i < 23, S (i + 1) = (2 : ℤ) ^ w • S i + C (22 - i)) (ne : ∀ i < 23, Apart ((2 : ℤ) ^ w • S i) (C (22 - i))) :
    (result w col Z).getD 2 0 ≠ 0 := by
  have two : ∀ A : P384.Point, frameHom hZ A ≠ 0 → (2 : ℤ) • frameHom hZ A ≠ 0 := fun A h => by
    rw [← map_zsmul, Ne, frameHom_eq_zero]
    exact P384.small_smul_ne (fun e => h (by rw [e, map_zero])) (by norm_num) (by norm_num)
  have dbl : ∀ (j : ℕ) (A : P384.Point) s, Live (frameHom hZ A) s → Live (frameHom hZ ((-2 : ℤ) ^ j • A)) (double^[j] s) := by
    intro j
    induction j with
    | zero => intro A s h; simpa using h
    | succ j ih =>
      intro A s h
      rw [Function.iterate_succ_apply, pow_succ (-2 : ℤ), mul_smul]
      exact ih _ _ (by rw [map_zsmul]; exact h.double (two A))
  have inj : ∀ {A B : P384.Point}, Apart A B → frameHom hZ A ≠ frameHom hZ B ∧ frameHom hZ A ≠ -frameHom hZ B := fun h =>
    ⟨fun e => h.1 (sub_eq_zero.1 ((frameHom_eq_zero hZ).1 (by rw [map_sub, e, sub_self]))),
      fun e => h.2 (eq_neg_of_add_eq_zero_left ((frameHom_eq_zero hZ).1 (by rw [map_add, e, neg_add_cancel])))⟩
  have all : ∀ i ≤ 23, Live (frameHom hZ (sgn (i % 2 == 1) • S i)) (state w col Z i) := by
    intro i
    induction i with
    | zero =>
      obtain ⟨x, y, p, hx, hn⟩ := affN_frameHom (hc 23 (by omega))
      refine fun _ => ⟨_, _, _, _, _, _, rfl, x, -y, ?_, by simp, by simp [hx], by simp [hn], ?_⟩
      · simpa [sgn, h0] using p.neg
      · push_cast; ring
    | succ i ih =>
      intro hi
      have a := inj ((ne i (by omega)).signs (i % 2 == 1) ((22 - i) % 2 == 1))
      rw [smul_comm, ← (Nat.even_iff.2 hw).neg_pow] at a
      have := (dbl w _ _ (ih (by omega))).add (affN_frameHom (hc (22 - i) (by omega))) a.1 a.2
      rw [← map_add, ← map_neg, (Nat.even_iff.2 hw).neg_pow] at this
      refine (congrArg (frameHom hZ) ?_ : _ = _) ▸ this
      rw [hS i (by omega)]
      rcases Nat.mod_two_eq_zero_or_one i with h | h
      · rw [show (i + 1) % 2 = 1 by omega, show (22 - i) % 2 = 0 by omega, h]; simp only [sgn]; simp
      · rw [show (i + 1) % 2 = 0 by omega, show (22 - i) % 2 = 1 by omega, h]; simp only [sgn]; simp; abel
  obtain ⟨X, N, Z₁, f₁, f₂, f₃, es, -, -, -, z, -⟩ := all 23 le_rfl
  simp only [result, es, nth, List.getD_cons_zero, List.getD_cons_succ, Int.cast_ofNat]
  exact mul_ne_zero two_ne384 (mul_ne_zero z hZ)

theorem sumColumns_ne {w : ℕ} (hw : w % 2 = 0) {P Q : P384.Point} {D : ℤ} {d u : ℕ → ℕ → ℤ} (cols : Columns 24 w D d u)
    (hD : D + D * 2 ^ 192 < P384.n) (h : NoRel P Q 24 d u)
    (hE : ∀ c < 24, ∀ j < 4, Rep.jac (E c j) (e c j).1 (e c j).2 (p * q)) (hG : ∀ c < 24, ∀ h < 2, Rep.aff (G c h) (g c h).1 (g c h).2)
    (ne : ∀ c < 24, Apart (E c 0) (E c 1) ∧ Apart (E c 2) (E c 3))
    (eq : ∀ c < 24, E c 0 + E c 1 = sgn (!(c % 2 == 1)) • d 0 c • P ∧ E c 2 + E c 3 = sgn (!(c % 2 == 1)) • d 1 c • Q ∧
      G c 0 = sgn (c % 2 == 1) • d 2 c • P384.G ∧ G c 1 = sgn (c % 2 == 1) • (d 3 c * 2 ^ 192) • P384.G) :
    (sumColumns e g p q w).getD 2 0 ≠ 0 := by
  have hZ : frame p q (middle e g p q) ≠ 0 := frame_ne hE hG fun c hc => by
    obtain ⟨e0, e1, e2, e3⟩ := eq c hc
    obtain ⟨k1, k2, k3, k4, -⟩ := h.at hc
    refine ⟨(ne c hc).1, (ne c hc).2, ?_, ?_, ?_⟩
    · rw [e2, e3]
      refine (apart_mul P384.G_ne_zero (cols.odd 2 (by omega) c hc) ?_ (lt_of_le_of_lt (add_le_add (cols.size 2 (by omega) c hc) ?_) hD)).signs _ _
      · rw [show (2 : ℤ) ^ 192 = 2 ^ 191 * 2 from pow_succ 2 191, ← mul_assoc]; omega
      · rw [abs_mul, abs_of_pos (by positivity : (0 : ℤ) < 2 ^ 192)]
        exact mul_le_mul_of_nonneg_right (cols.size 3 (by omega) c hc) (by positivity)
    · rw [e0, e1]; exact (Apart.of ⟨k1, k2⟩).signs _ _
    · rw [e0, e1, e2, e3, ← zsmul_add, ← zsmul_add, ← add_zsmul]; exact (Apart.of ⟨k3, k4⟩).signs _ _
  let C := fun c => d 0 c • P + d 1 c • Q + (d 2 c + d 3 c * 2 ^ 192) • P384.G
  let U := fun c => u 0 c • P + u 1 c • Q + (u 2 c + u 3 c * 2 ^ 192) • P384.G
  have st : ∀ c < 24, U c = (2 : ℤ) ^ w • U (c + 1) + C c := fun c hc => by
    simp only [U, C, cols.step 0 (by omega) c hc, cols.step 1 (by omega) c hc, cols.step 2 (by omega) c hc, cols.step 3 (by omega) c hc]
    generalize (2 : ℤ) ^ 192 = v
    module
  refine result_ne hw (C := C) (S := fun i => U (23 - i)) hZ (fun c hc => ?_) ?_ (fun i hi => ?_) fun i hi => ?_
  · obtain ⟨e0, e1, e2, e3⟩ := eq c hc
    have := columns_exact hE hG hZ hc
    rw [add_assoc (E c 0 + E c 1), e0, e1, e2, e3, sgn_not] at this
    convert this using 1
    simp only [C]
    generalize (2 : ℤ) ^ 192 = v
    module
  · rw [st 23 (by omega)]
    simp [U, cols.top]
  · rw [show 23 - (i + 1) = 22 - i by omega, st (22 - i) (by omega), show 22 - i + 1 = 23 - i by omega]
  · obtain ⟨-, -, -, -, k5, k6⟩ := h.at (c := 22 - i) (by omega)
    have := st (22 - i) (by omega)
    rw [show 22 - i + 1 = 23 - i by omega] at this
    exact .of ⟨this ▸ k5, fun z => k6 (by
      change U (22 - i) - (2 : ℤ) • C (22 - i) = 0
      rw [this]; linear_combination (norm := module) z)⟩

/-! ## Runs of signs -/

/-- The value of the `L` signs of `x` from place `m` on. -/
def piece (x m L : ℕ) : ℤ := 2 * (x / 2 ^ m % 2 ^ L : ℕ) + 1 - 2 ^ L

theorem piece_add (x m w L : ℕ) : piece x m (w + L) = 2 ^ w * piece x (m + w) L + piece x m w := by
  rw [piece, piece, piece, pow_add, Nat.mod_mul, pow_add 2 m, ← Nat.div_div_eq_div_mul, pow_add]
  push_cast; ring

theorem piece_le (x m L : ℕ) : |piece x m L| ≤ 2 ^ L - 1 := by
  have : ((x / 2 ^ m % 2 ^ L : ℕ) : ℤ) < 2 ^ L := by exact_mod_cast Nat.mod_lt _ (by positivity)
  rw [piece, abs_le]; omega

theorem piece_odd (x m L : ℕ) : piece x m (L + 1) % 2 = 1 := by rw [piece, pow_succ (2 : ℤ)]; omega

theorem val_run (x m e L : ℕ) : val x ((List.range L).map fun v => (m + v, e + v)) = 2 ^ e * piece x m L := by
  induction L with
  | zero => simp [val, piece, Nat.mod_one]
  | succ L ih =>
    rw [List.range_succ, List.map_append, val_append, ih, piece_add]
    simp only [val, sg, piece, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.testBit_eq_decide_div_mod_eq, pow_one]
    rcases Nat.mod_two_eq_zero_or_one (x / 2 ^ (m + L)) with h | h <;> simp [h] <;> ring

private theorem sgn_odd (s : Bool) {a D : ℤ} (h : a % 2 = 1 ∧ |a| ≤ D) : (sgn s * a) % 2 = 1 ∧ |sgn s * a| ≤ D := by
  cases s <;> simp only [sgn, ite_true, Bool.false_eq_true, ite_false, one_mul, neg_mul, abs_neg] <;> exact ⟨by omega, h.2⟩

variable {tab gt : ℕ → ℕ → P384.F × P384.F}

/-! ## `[a] G + [b] P` -/

/-- `L` signs of each of the two quarters of half `h` of the odd one of `k` and `n - k`, from column `c` on. -/
def quarters (k h c L : ℕ) : ℤ :=
  sgn (oddScalar k).2 * (piece (mulSigns k) (192 * h + 4 * c) L + 2 ^ 96 * piece (mulSigns k) (192 * h + 96 + 4 * c) L)

def mul2Col (a b t c : ℕ) : ℤ := quarters (if t < 2 then b else a) (t % 2) c 4

def mul2Up (a b t c : ℕ) : ℤ := quarters (if t < 2 then b else a) (t % 2) c (4 * (24 - c))

/-- The relations `α G + β P = 0` at which the sum for `a` and `b` may be inconclusive. -/
def mul2Rels (a b : ℕ) : List (ℤ × ℤ) := (columnRels 24 (mul2Col a b) (mul2Up a b)).map Four.two

theorem mul2_columns (a b : ℕ) : Columns 24 4 (15 + 2 ^ 96 * 15) (mul2Col a b) (mul2Up a b) :=
  have k : ∀ x m m', (piece x m 4 + 2 ^ 96 * piece x m' 4) % 2 = 1 ∧ |piece x m 4 + 2 ^ 96 * piece x m' 4| ≤ 15 + 2 ^ 96 * 15 :=
    fun x m m' => by
      have := piece_odd x m 3
      have := abs_le.1 (piece_le x m 4)
      have := abs_le.1 (piece_le x m' 4)
      simp only [abs_le, Int.reducePow, Nat.reduceAdd] at *
      omega
  { top := fun t _ => by simp [mul2Up, quarters, piece, Nat.mod_one]
    step := fun t _ c hc => by
      simp only [mul2Up, mul2Col, quarters, show 4 * (24 - c) = 4 + 4 * (24 - (c + 1)) by omega, piece_add, Nat.mul_add, add_assoc]
      ring
    odd := fun _ _ _ _ => (sgn_odd _ (k ..)).1
    size := fun _ _ _ _ => (sgn_odd _ (k ..)).2 }

/-- STATUS: P-384, IFMA-256 design, variable time: from right tables, the model for `[a] G + [b] P` gives `Z = 0` only if one of the
relations `mul2Rels a b` holds. -/
theorem coreMul2_exact {P : P384.Point} (hP : P ≠ 0) (hT : ∀ j < 4, Holds (partTeeth j 0) P (tab j) (p * q))
    (hG : ∀ h < 2, Holds (mul2Teeth h 0) P384.G (gt h) 1) {a b : ℕ} (z : (coreMul2 tab gt p q a b).getD 2 0 = 0) :
    ∃ r ∈ mul2Rels a b, r.1 • P384.G + r.2 • P = 0 := by
  by_contra k
  have vP : ∀ j c, val (mulSigns b) (all (partTeeth j c)) = 2 ^ (96 * j) * piece (mulSigns b) (96 * j + 4 * c) 4 :=
    fun j c => val_run _ _ _ 4
  have vG : ∀ h c, val (mulSigns a) (all (mul2Teeth h c)) = 2 ^ (192 * h) *
      (piece (mulSigns a) (192 * h + 4 * c) 4 + 2 ^ 96 * piece (mulSigns a) (192 * h + 96 + 4 * c) 4) := fun h c => by
    rw [mul_add, ← mul_assoc, ← pow_add, ← val_run, ← val_run, ← val_append]
    simp only [all, mul2Teeth, teethAt, List.range, List.range.loop, List.map, List.cons_append, List.nil_append, Nat.add_assoc,
      Nat.add_left_comm 96, Nat.reduceAdd, Nat.add_zero]
  have sz := fun m => abs_le.1 (piece_le (mulSigns b) m 4)
  have hn : params384.n = 0xffffffffffffffffffffffffffffffffffffffffffffffffc7634d81f4372ddf581a0db248b0a77aecec196accc52973 := by decide
  have hQ : (2 : ℤ) ^ 192 • P ≠ 0 := fun e => absurd ((P384.zsmul_eq_zero_iff hP _).1 e) (by decide +kernel)
  have two : ∀ {A : P384.Point}, A ≠ 0 → ∀ m m', Apart (piece (mulSigns b) m 4 • A) ((2 ^ 96 * piece (mulSigns b) m' 4) • A) :=
    fun hA m m' => apart_mul hA (piece_odd _ _ 3) (by simp only [Int.reducePow]; omega) (by
      have := piece_le (mulSigns b) m 4
      have := piece_le (mulSigns b) m' 4
      change _ < (params384.n : ℤ)
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℤ) < 2 ^ 96), hn]
      simp only [Int.reducePow] at *
      omega)
  refine sumColumns_ne (w := 4) rfl (P := P) (Q := (2 : ℤ) ^ 192 • P) (mul2_columns a b) (by decide +kernel)
    (fun r hr e => k ⟨_, List.mem_map_of_mem hr, ?_⟩)
    (fun c _ j hj => look_jac (t := partTeeth j c) (hT j hj) (mulSigns b) (!(oddScalar b).2) c)
    (fun c _ h hh => jac_one_aff.1 (look_jac (t := mul2Teeth h c) (hG h hh) (mulSigns a) (oddScalar a).2 c)) (fun c _ => ?_)
    (fun c _ => ?_) z
  · rw [← e, Four.point, Four.two]
    generalize (2 : ℤ) ^ 192 = w
    module
  · simp only [vP, Nat.reduceMul, pow_zero, one_mul, show (2 : ℤ) ^ 288 = 2 ^ 96 * 2 ^ 192 by norm_num]
    refine ⟨(two hP ..).signs _ _, ?_⟩
    rw [mul_comm (2 ^ 192), mul_right_comm, mul_smul, mul_smul _ (2 ^ 192)]
    exact (two hQ ..).signs _ _
  · simp only [vP, vG, mul2Col, quarters, Nat.reduceMul, Nat.reduceLT, Nat.reduceMod, Nat.reduceAdd, Nat.lt_irrefl, ite_true, ite_false,
      pow_zero, one_mul, show (2 : ℤ) ^ 288 = 2 ^ 96 * 2 ^ 192 by norm_num, sgn_xor, sgn_not]
    generalize (2 : ℤ) ^ 192 = w
    generalize (2 : ℤ) ^ 96 = v
    refine ⟨?_, ?_, ?_, ?_⟩ <;> module

/-- The odd `b < n` for which the last step of Horner's rule adds two equal multiples of the point:
`n - 30 * 2 ^ 288 - 30 * 2 ^ 192 - 6 * 2 ^ 96 - 6`. -/
def special : ℕ := 0xffffffffffffffffffffffe1ffffffffffffffffffffffe1c7634d81f4372ddf581a0dac48b0a77aecec196accc5296d

theorem mul2Rels_length (a b : ℕ) : (mul2Rels a b).length = 144 := by rw [mul2Rels, List.length_map, length_columnRels]

private theorem last_ne {y x : ℕ} (o : y % 2 = 1) (le : y < params384.n) (ne : y ≠ special) (ex : x = y / 2 + 2 ^ 383) {α β : ℤ}
    (eα : α = piece x 0 96 + 2 ^ 96 * piece x 96 96 + (piece x 192 96 + 2 ^ 96 * piece x 288 96) * 2 ^ 192)
    (eβ : β = α - 2 * (piece x 0 4 + 2 ^ 96 * piece x 96 4 + (piece x 192 4 + 2 ^ 96 * piece x 288 4) * 2 ^ 192)) :
    ∀ v ∈ [α, β], v % 2 = 1 ∧ |v| < 2 * params384.n ∧ v ≠ params384.n ∧ v ≠ -params384.n := by
  rw [show params384.n = 0xffffffffffffffffffffffffffffffffffffffffffffffffc7634d81f4372ddf581a0db248b0a77aecec196accc52973 by decide] at le ⊢
  simp only [special, piece, Nat.reducePow, Int.reducePow, abs_lt, Nat.div_one, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq] at *
  have : α = y := by omega
  omega

/-- STATUS: P-384, IFMA-256 design: for `b < n` other than three values, no relation of `mul2Rels a b` has a coefficient of the point that vanishes
modulo `n`. -/
theorem mul2Rels_ne (a : ℕ) {b : ℕ} (hb : b < P384.n) (h : b ∉ [0, special, params384.n - special]) :
    ∀ r ∈ mul2Rels a b, ¬ (P384.n : ℤ) ∣ r.2 := by
  intro _ hq
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hq
  have hn : params384.n = 0xffffffffffffffffffffffffffffffffffffffffffffffffc7634d81f4372ddf581a0db248b0a77aecec196accc52973 := by decide
  obtain ⟨y, s, e, o, le, ne⟩ : ∃ y s, oddScalar b = (y, s) ∧ y % 2 = 1 ∧ y < params384.n ∧ y ≠ special := by
    change b < params384.n at hb
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or, special] at h
    unfold oddScalar makeOdd special
    split
    · exact ⟨_, _, rfl, ‹_›, hb, h.2.1⟩
    · exact ⟨_, _, rfl, by omega, by omega, by omega⟩
  have l := fun v hv => let ⟨a, b, c, d⟩ := last_ne o le ne (x := mulSigns b) (by
    rw [mulSigns, e, Nat.shiftRight_eq_div_pow]; simp only [Nat.reducePow]; omega) rfl rfl v hv; not_dvd_signed s a b c d
  refine (mul2_columns a b).two_ne (B := 2 ^ 189) (by omega) (by decide +kernel) (by decide +kernel) ?_ ?_ hr <;>
    simp only [mul2Up, mul2Col, quarters, e, Nat.reduceLT, Nat.reduceMod, Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub, ite_true]
  · rw [mul_assoc, ← mul_add]
    exact l _ (List.mem_cons_self ..)
  · rw [show ∀ a b c e w : ℤ, sgn s * a - 2 * (sgn s * b) + (sgn s * c - 2 * (sgn s * e)) * w = sgn s * (a + c * w - 2 * (b + e * w))
      by intros; ring]
    exact l _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))

/-! ## Numbers of half the length -/

/-- `L` signs of number `t` from column `c` on; numbers 2 and 3 are the halves of the odd one of `w` and `n - w`. -/
def bytes (k : ℕ → ℕ) (minus : ℕ → Bool) (w t c L : ℕ) : ℤ :=
  if t < 2 then sgn (minus t) * piece ((k t + 2 ^ 192) >>> 1) (8 * c) L
  else sgn (oddScalar w).2 * piece (mulSigns w) (192 * (t - 2) + 8 * c) L

def halfCol (k : ℕ → ℕ) (minus : ℕ → Bool) (w t c : ℕ) : ℤ := bytes k minus w t c 8

def halfUp (k : ℕ → ℕ) (minus : ℕ → Bool) (w t c : ℕ) : ℤ := bytes k minus w t c (8 * (24 - c))

/-- The relations `α P + β Q + γ G = 0` at which the sum may be inconclusive. -/
def halfRels (k : ℕ → ℕ) (minus : ℕ → Bool) (w : ℕ) : List (ℤ × ℤ × ℤ) :=
  (columnRels 24 (halfCol k minus w) (halfUp k minus w)).map Four.three

theorem half_columns (k minus w) : Columns 24 8 255 (halfCol k minus w) (halfUp k minus w) :=
  have b : ∀ t c, bytes k minus w t c 8 % 2 = 1 ∧ |bytes k minus w t c 8| ≤ 255 := fun t c => by
    unfold bytes
    split <;> exact sgn_odd _ ⟨piece_odd _ _ 7, piece_le _ _ 8⟩
  { top := fun t _ => by simp [halfUp, bytes, piece, Nat.mod_one]
    step := fun t _ c hc => by
      simp only [halfUp, halfCol, bytes, show 8 * (24 - c) = 8 + 8 * (24 - (c + 1)) by omega, piece_add, Nat.mul_add, add_assoc]
      split <;> ring
    odd := fun _ _ _ _ => (b ..).1
    size := fun _ _ _ _ => (b ..).2 }

/-- STATUS: P-384, IFMA-256 design, scalars of half the length: from right tables, the part of the model behind the tests gives `Z = 0` only if one of the relations
`halfRels k minus w` holds. -/
theorem coreHalf_exact {P : ℕ → P384.Point} (hP : ∀ t < 2, P t ≠ 0)
    (hT : ∀ j < 4, Holds (halfTeeth (j % 2) 0) (P (j / 2)) (tab j) (p * q)) (hG : ∀ h < 2, Holds (byteTeeth h 0) P384.G (gt h) 1)
    {k : ℕ → ℕ} {minus : ℕ → Bool} {w : ℕ} (z : (coreHalf tab gt p q k minus w).getD 2 0 = 0) :
    ∃ r ∈ halfRels k minus w, r.1 • P 0 + r.2.1 • P 1 + r.2.2 • P384.G = 0 := by
  by_contra n
  have vP : ∀ x h c, val x (all (halfTeeth h c)) = 2 ^ (4 * h) * piece x (8 * c + 4 * h) 4 := fun x h c => val_run _ _ _ 4
  have vG : ∀ h c, val (mulSigns w) (all (byteTeeth h c)) = 2 ^ (192 * h) * piece (mulSigns w) (192 * h + 8 * c) 8 :=
    fun h c => val_run _ _ _ 8
  have two : ∀ t < 2, ∀ x m m', Apart (piece x m 4 • P t) ((2 ^ 4 * piece x m' 4) • P t) :=
    fun t ht x m m' => apart_mul (hP t ht) (piece_odd _ _ 3) (by omega) (by
      have := piece_le x m 4
      have := piece_le x m' 4
      have : (1000 : ℤ) < P384.n := by decide +kernel
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℤ) < 2 ^ 4)]
      omega)
  refine sumColumns_ne (w := 8) rfl (P := P 0) (Q := P 1) (half_columns k minus w) (by decide +kernel)
    (fun r hr e => n ⟨_, List.mem_map_of_mem hr, e⟩)
    (fun c _ j hj => look_jac (t := halfTeeth (j % 2) c) (hT j hj) ((k (j / 2) + 2 ^ 192) >>> 1) (!minus (j / 2)) c)
    (fun c _ h hh => jac_one_aff.1 (look_jac (t := byteTeeth h c) (hG h hh) (mulSigns w) (oddScalar w).2 c)) (fun c _ => ?_)
    (fun c _ => ?_) z
  · simp only [vP, Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod, pow_zero, one_mul]
    exact ⟨(two 0 (by omega) ..).signs _ _, (two 1 (by omega) ..).signs _ _⟩
  · simp only [vP, vG, halfCol, bytes, Nat.reduceMul, Nat.reduceLT, Nat.reduceMod, Nat.reduceDiv, Nat.reduceSub, Nat.lt_irrefl, ite_true,
      ite_false, pow_zero, one_mul, sgn_xor, sgn_not, piece_add _ _ 4 4, Nat.add_zero, Nat.zero_add]
    generalize (2 : ℤ) ^ 192 = v
    refine ⟨?_, ?_, ?_, ?_⟩ <;> module

theorem halfRels_length (k minus w) : (halfRels k minus w).length = 144 := by rw [halfRels, List.length_map, length_columnRels]

/-- STATUS: P-384, IFMA-256 design: no relation of `halfRels` has a coefficient of the first point that vanishes modulo `n`. -/
theorem halfRels_ne (k minus w) : ∀ r ∈ halfRels k minus w, ¬ (P384.n : ℤ) ∣ r.1 := fun _ hq => by
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hq
  exact (half_columns k minus w).three_ne (by omega) (by norm_num) (by decide +kernel) hr

end NistP.Models.Vartime.P384Ifma256
