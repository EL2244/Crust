import NistP.Routines.Doubles.Times.Model
import NistP.Models.P384Avx2.Mul
/-!
# P-384 in doubles: the model of [k]P is right

The certified schedule `p384_avx2_mul` shows that no addition is exceptional.  It takes n − k for even k and negates the result.  The code complements all signs
instead, which is the schedule on −P.
-/
namespace NistP.Routines.Doubles.Times
open NistP.Formulas NistP.Sched NistP.Models.P384Avx2

private abbrev S := p384_avx2_mul

private def topM (j c : ℕ) : Sel := .bit (96 * j + 48 + 2 * c + 1)
private def lowM (j c : ℕ) : List Sel :=
  [.bit (96 * j + 2 * c), .bit (96 * j + 2 * c + 1), .bit (96 * j + 48 + 2 * c)]

private theorem steps_look : ∀ c < 24, ∀ j < 4, S.steps[7 * c + j]? = some (.look j (topM j c) (lowM j c)) := by
  decide +kernel

private theorem steps_add : ∀ c < 24, ∀ j < 3,
    S.steps[7 * c + (4 + j)]? = some (.add (7 * c + 2 * j) (7 * c + (2 * j + 1))) := by decide +kernel

private theorem steps_window : ∀ i < 23, S.steps[168 + 2 * i]? = some (.dbl (167 + 2 * i)) ∧
    S.steps[168 + 2 * i + 1]? = some (.dblAdd (168 + 2 * i) (7 * (22 - i) + 6)) := by decide +kernel

private theorem digit_spec (s j c : ℕ) : (8 ≤ digit s j c ↔ (topM j c).eval s = true) ∧
    place (digit s j c) = index s ((topM j c).eval s) (lowM j c) := by
  have m : ∀ u : ℕ, u % 4 = (u.testBit 0).toNat + 2 * (u.testBit 1).toNat := fun u => by
    simp only [Nat.toNat_testBit]; omega
  cases h0 : s.testBit (96 * j + 2 * c) <;> cases h1 : s.testBit (96 * j + 2 * c + 1) <;>
    cases h2 : s.testBit (96 * j + 48 + 2 * c) <;> cases h3 : s.testBit (96 * j + 48 + 2 * c + 1) <;>
    simp only [topM, lowM, index, Sel.eval, digit, m, Nat.testBit_shiftRight, Nat.add_zero, h0, h1, h2, h3] <;> decide

variable {x y : P384.F} {P : P384.Point}

private abbrev pts (P : P384.Point) (tab i : ℕ) : P384.Point := (S.tables.getD tab default).entry i • P

private theorem pick_spec {T : List P384.F} (hT : TablesOk P T) (s : ℕ) {c j : ℕ} (hc : c < 24) (hj : j < 4) :
    ∃ u v, pick T j (digit s j c) = [u, v] ∧ Rep.jac (S.reg (pts P) s (7 * c + j)) u v (T.getD 64 0) := by
  obtain ⟨d1, d2⟩ := digit_spec s j c
  have := jac_signed (hT j hj _ (index_lt s ((topM j c).eval s) (lowM j c))) (!(topM j c).eval s)
  refine ⟨_, _, rfl, ?_⟩
  rw [Schedule.reg_look (steps_look c hc j hj), Schedule.looked, d2]
  simp only [d1]
  revert this
  cases (topM j c).eval s <;> simp [sgn, pts]

private theorem column_spec {T : List P384.F} (hT : TablesOk P T) {s : ℕ} (safe : S.Safe (pts P) s) {c : ℕ}
    (hc : c < 24) : ∃ u n h t, lanes_column_sum.prog.eval (picked T s c) = [u, n, h, t] ∧
      Rep.jacN (S.reg (pts P) s (7 * c + 6)) u n (t * h * (2 * T.getD 64 0)) := by
  obtain ⟨x0, y0, e0, r0⟩ := pick_spec hT s hc (j := 0) (by decide)
  obtain ⟨x1, y1, e1, r1⟩ := pick_spec hT s hc (j := 1) (by decide)
  obtain ⟨x2, y2, e2, r2⟩ := pick_spec hT s hc (j := 2) (by decide)
  obtain ⟨x3, y3, e3, r3⟩ := pick_spec hT s hc (j := 3) (by decide)
  have add := fun j hj => Schedule.reg_add safe (steps_add c hc j hj) (by omega) (by omega)
  obtain ⟨a0, o0⟩ := add 0 (by decide)
  obtain ⟨a1, o1⟩ := add 1 (by decide)
  obtain ⟨a2, o2⟩ := add 2 (by decide)
  simp only [Nat.reduceMul, Nat.reduceAdd] at a0 a1 a2 o0 o1 o2
  rw [a0, a1] at a2 o2
  obtain ⟨_, _, _, _, e⟩ := lanes_column_sum.shape x0 y0 x1 y1 x2 y2 x3 y3
  refine ⟨_, _, _, _, by rw [picked, e0, e1, e2, e3]; exact e, ?_⟩
  rw [a2, ← add_assoc]
  exact lanes_column_sum.correct h₂ h₃ r0 r1 r2 r3 e o0.ne o0.ne_neg o1.ne o1.ne_neg o2.ne (ne_by o2.ne_neg)

private theorem chain_spec (hP : P ≠ 0) {k : ℕ} (h0 : 0 < k) (hk : k < P384.n) {T : List P384.F} (hT : TablesOk P T)
    (C : ℕ → List P384.F) (hC : ∀ c < 24, C c = columnSum (picked T (signs k) c)) (St : ℕ → List P384.F)
    (hS : St 0 = chainStart (C 23) (2 * T.getD 64 0)) (hW : ∀ i < 23, St (i + 1) = chainStep (St i) (C (22 - i))) :
    ∃ X Y Z, chainEnd (St 23) (2 * T.getD 64 0) = [X, Y, Z] ∧ ∃ R, Rep.jac R X Y Z ∧ sgn (negated k) • R = k • P := by
  obtain ⟨res, safe⟩ := p384_avx2_mul.certified.sound (P384.addOrderOf_eq hP) (one_smul _ P) (T := pts P) (fun _ _ _ _ => rfl) h0 hk
  replace safe := safe List.not_mem_nil
  rw [show p384_avx2_mul.recoding = .odd 384 from rfl, signs_eq] at res safe
  obtain ⟨X, Y, Z, e, r⟩ := chain_rel h₂ h₃ (c := 2 * T.getD 64 0) (C := C) (St := St) (top := 23) (B := fun c => S.reg (pts P) (signs k) (7 * c + 6)) (R := fun i => S.reg (pts P) (signs k) (167 + 2 * i))
    (fun c hc => by
      obtain ⟨u, n, h, t, e, r⟩ := column_spec hT safe (c := c) (by omega)
      refine ⟨u, n, t * h, ?_, r⟩
      rw [hC c (by omega), columnSum, e]
      simp only [List.getD_cons_succ, List.getD_cons_zero, ← pow_succ]) (congrArg (S.reg (pts P) (signs k)) (by decide))
    (fun i hi => by
      obtain ⟨w, o⟩ := window_ok safe (steps_window i hi).1 (steps_window i hi).2 (by omega) (by omega)
      rw [show 23 - 1 - i = 22 - i from rfl, show 167 + 2 * (i + 1) = 168 + 2 * i + 1 by omega]
      exact ⟨w, o⟩) hS hW
  have out : S.result (pts P) (signs k) = S.reg (pts P) (signs k) (167 + 2 * 23) := by rw [Schedule.result, show S.out = 167 + 2 * 23 by decide +kernel]; rfl
  exact ⟨X, Y, Z, e, _, r, out ▸ res⟩

/-- The tables of −P. -/
private def flip (T : List P384.F) : List P384.F := (List.range 65).map fun i => if i % 2 = 1 then -T.getD i 0 else T.getD i 0

private theorem flip_at (T : List P384.F) {i} (h : i < 65) : (flip T).getD i 0 = if i % 2 = 1 then -T.getD i 0 else T.getD i 0 := by
  simp [flip, List.getD_eq_getElem?_getD, h]

private theorem flip_ok {T} (h : TablesOk P T) : TablesOk (-P) (flip T) := fun j hj i hi => by
  have := jac_signed (h j hj i hi) true
  rw [flip_at _ (by omega), flip_at _ (by omega), flip_at _ (by omega), if_neg (by omega), if_pos (by omega), if_neg (by decide), show ∀ u : ℤ, u • -P = sgn true • u • P from fun u => by simp only [sgn, if_true]; module]
  exact this

private theorem digit_flip {s j c : ℕ} (hs : s < 2 ^ 384) (hj : j < 4) (hc : c < 24) : digit (2 ^ 384 - (s + 1)) j c = 15 - digit s j c := by
  have m : ∀ u : ℕ, u % 4 = (u.testBit 0).toNat + 2 * (u.testBit 1).toNat := fun u => by
    simp only [Nat.toNat_testBit]; omega
  have b (i) (hi : i < 384) : (2 ^ 384 - (s + 1)).testBit i = !s.testBit i := by rw [Nat.testBit_two_pow_sub_succ hs]; simp [hi]
  simp only [digit, m, Nat.testBit_shiftRight, Nat.add_zero]
  rw [b _ (by omega), b _ (by omega), b _ (by omega), b _ (by omega)]
  cases s.testBit (96 * j + 2 * c) <;> cases s.testBit (96 * j + 2 * c + 1) <;> cases s.testBit (96 * j + 48 + 2 * c) <;> cases s.testBit (96 * j + 48 + 2 * c + 1) <;> rfl

private theorem pick_flip (T : List P384.F) {j d : ℕ} (hj : j < 4) (hd : d < 16) : pick T j (15 - d) = pick (flip T) j d := by
  have p : place (15 - d) = place d ∧ place d < 8 := by unfold place; split <;> split <;> omega
  simp only [pick, p.1]
  rw [flip_at _ (by omega), flip_at _ (by omega), if_neg (show ¬ (16 * j + 2 * place d) % 2 = 1 by omega), if_pos (show (16 * j + 2 * place d + 1) % 2 = 1 by omega)]
  by_cases h : 8 ≤ d
  · rw [if_pos h, if_neg (by omega)]
  · rw [if_neg h, if_pos (by omega), neg_neg]

/-- STATUS: P-384 in doubles, [k]P as a relation: if `D` are the states of 336 doublings on the slope plane, `T` the tables, `C` the columns and `St` the states of
the chain, its end gives Jacobian coordinates of k P, for every point P = (x, y) and 1 ≤ k < n. -/
theorem times_rel (hP : IsAff P x y) {k : ℕ} (h0 : 0 < k) (hk : k < P384.n) (D : ℕ → List P384.F)
    (hE : D 0 = lanes_slope_enter.prog.eval [x, y]) (hD : ∀ i < 336, D (i + 1) = lanes_slope_double.prog.eval (D i))
    {T : List P384.F} (hT : T = tables D) {c : P384.F} (hc : c = 2 * T.getD 64 0)
    (C : ℕ → List P384.F) (hC : ∀ i < 24, C i = columnSum (picked T (bits k) i)) (St : ℕ → List P384.F)
    (hS : St 0 = chainStart (C 23) c) (hW : ∀ i < 23, St (i + 1) = chainStep (St i) (C (22 - i))) :
    ∃ X Y Z, chainEnd (St 23) c = [X, Y, Z] ∧ Rep.jac (k • P) X Y Z := by
  have ok : TablesOk P T := hT ▸ tables_spec hP.ne_zero (plane_spec hP hE hD)
  have n : params384.n % 2 = 1 ∧ params384.n < 2 ^ 384 := by decide +kernel
  replace hk' : k < params384.n := hk
  subst hc
  by_cases odd : k % 2 = 1
  · have e : bits k = signs k := by simp only [bits, signs, makeOdd, if_pos odd]; omega
    obtain ⟨X, Y, Z, e, R, r, q⟩ := chain_spec hP.ne_zero h0 hk ok C (e ▸ hC) St hS hW
    exact ⟨X, Y, Z, e, by rwa [← q, negated, makeOdd, if_pos odd, sgn, if_neg (by simp), one_smul]⟩
  · have e : bits k = 2 ^ 384 - (signs k + 1) ∧ signs k < 2 ^ 384 := by simp only [bits, signs, makeOdd, if_neg odd]; omega
    have d (j c) : digit (signs k) j c < 16 := by unfold digit; omega
    have z : (flip T).getD 64 0 = T.getD 64 0 := flip_at T (by decide)
    obtain ⟨X, Y, Z, e, R, r, q⟩ := chain_spec (neg_ne_zero.2 hP.ne_zero) h0 hk (flip_ok ok) C (fun i hi => by
      rw [hC i hi, e.1, picked, picked]
      simp only [digit_flip e.2 _ hi, Nat.reduceLT]
      rw [pick_flip T (by decide) (d ..), pick_flip T (by decide) (d ..), pick_flip T (by decide) (d ..), pick_flip T (by decide) (d ..)]) St (z ▸ hS) hW
    rw [negated, makeOdd, if_neg odd, sgn, if_pos rfl] at q
    obtain rfl : R = k • P := by linear_combination (norm := module) (-1 : ℤ) • q
    exact ⟨X, Y, Z, z ▸ e, r⟩

/-- STATUS: P-384 in doubles: the model of [k]P gives Jacobian coordinates of k P with Z ≠ 0, for every point P = (x, y) and 1 ≤ k < n. -/
theorem times_correct (hP : IsAff P x y) {k : ℕ} (h0 : 0 < k) (hk : k < P384.n) : ∃ X Y Z, times k x y = [X, Y, Z] ∧ Rep.jac (k • P) X Y Z :=
  times_rel hP h0 hk (plane x y) rfl (fun _ _ => Function.iterate_succ_apply' _ _ _) rfl rfl _ (fun _ _ => rfl) (chain _ _) rfl fun _ _ => rfl

end NistP.Routines.Doubles.Times
