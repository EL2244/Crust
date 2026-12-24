import NistP.Models.P384Avx2.Common
import NistP.Models.P384Avx2.Tables
import NistP.Scalar.CombData.P384Avx2Mul

/-!
# P-384 on four lanes of double-precision floating point: the model of `[k]P` is right

The certified schedule `p384_avx2_mul` shows that no addition of the columns and windows is exceptional.
-/
namespace NistP.Models.P384Avx2
open NistP.Formulas NistP.Sched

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

private theorem entry_eq : ∀ j < 4, ∀ i < 8, (S.tables.getD j default).entry i =
    pairEntry (2 ^ (96 * j)) (2 ^ (96 * j + 48)) i := by decide +kernel

private theorem pairEntry_smul {G : Type*} [AddCommGroup G] (P : G) (u v : ℤ) {i : ℕ} (hi : i < 8) :
    pairEntry u v i • P = pairEntry (u • P) (v • P) i := by
  interval_cases i <;> simp only [pairEntry, List.getD_cons_succ, List.getD_cons_zero, smul_eq_mul] <;> module

private theorem pairs_ok : ∀ j < 4, ∀ u ∈ [(1 : ℤ), 3], ∀ v ∈ [(1 : ℤ), 3],
    ¬ (P384.n : ℤ) ∣ u * 2 ^ (96 * j + 48) ∧ ¬ (P384.n : ℤ) ∣ v * 2 ^ (96 * j) ∧
    ¬ (P384.n : ℤ) ∣ u * 2 ^ (96 * j + 48) - v * 2 ^ (96 * j) ∧
    ¬ (P384.n : ℤ) ∣ u * 2 ^ (96 * j + 48) + v * 2 ^ (96 * j) := by decide +kernel

variable {x y : P384.F} {P : P384.Point}

private theorem small_ne {Q : P384.Point} (h : Q ≠ 0) {m : ℤ} (hm : ¬ (P384.n : ℤ) ∣ m) : m • Q ≠ 0 :=
  fun e => hm ((P384.zsmul_eq_zero_iff h m).1 e)

theorem plane_spec (hP : IsAff P x y) {D : ℕ → List P384.F} (h0 : D 0 = lanes_slope_enter.prog.eval [x, y])
    {m : ℕ} (hs : ∀ i < m, D (i + 1) = lanes_slope_double.prog.eval (D i)) :
    ∀ i ≤ m, Plane ((-2 : ℤ) ^ i • P) (D i) := by
  intro i hi
  induction i with
  | zero =>
    rw [h0, pow_zero, one_smul]
    exact Plane.enter h₂ h₃ hP (small_ne hP.ne_zero (by decide +kernel)) (small_ne hP.ne_zero (by decide +kernel))
      (small_ne hP.ne_zero (by decide +kernel))
  | succ i ih =>
    have := ih (by omega)
    have nz : (-2 : ℤ) ^ i • P ≠ 0 := by obtain ⟨_, _, _, _, _, -, _, _, r, -⟩ := this; exact r.ne_zero
    rw [hs i (by omega), pow_succ', mul_smul]
    exact this.double h₂ h₃ (small_ne nz (by decide +kernel)) (small_ne nz (by decide +kernel))

/-- `T` holds the tables of the schedule over its last element. -/
def TablesOk (P : P384.Point) (T : List P384.F) : Prop :=
  ∀ j < 4, ∀ i < 8, Rep.jac ((p384_avx2_mul.tables.getD j default).entry i • P) (T.getD (16 * j + 2 * i) 0)
    (T.getD (16 * j + 2 * i + 1) 0) (T.getD 64 0)

theorem tables_spec (hP : P ≠ 0) {D : ℕ → List P384.F} (hD : ∀ i ≤ 336, Plane ((-2 : ℤ) ^ i • P) (D i)) :
    TablesOk P (tables D) := by
  have ev : ∀ m, 2 * m ≤ 336 → Plane ((2 : ℤ) ^ (2 * m) • P) (D (2 * m)) := fun m hm => by
    have := hD _ hm
    rwa [Even.neg_pow (even_two_mul m)] at this
  intro j hj i hi
  rw [entry_eq j hj i hi, pairEntry_smul P _ _ hi]
  refine pair_tables_correct h₂ h₃ (A := fun j => (2 : ℤ) ^ (96 * j) • P) (B := fun j => (2 : ℤ) ^ (96 * j + 48) • P)
    (a := fun j => D (96 * j)) (c := fun j => D (96 * j + 48)) (fun j hj => ?_) (fun j hj => ?_) (fun j hj => ?_)
    rfl j hj i hi
  · have := ev (48 * j) (by omega)
    rwa [show 2 * (48 * j) = 96 * j by omega] at this
  · have := ev (48 * j + 24) (by omega)
    rwa [show 2 * (48 * j + 24) = 96 * j + 48 by omega] at this
  · have key : ∀ u ∈ [(1 : ℤ), 3], ∀ v ∈ [(1 : ℤ), 3],
        AddOk (u • (2 : ℤ) ^ (96 * j + 48) • P) (v • (2 : ℤ) ^ (96 * j) • P) := fun u hu v hv => by
      rw [← mul_smul, ← mul_smul]
      exact (addOkZ_iff (P384.addOrderOf_eq hP) _ _).1 (pairs_ok j hj u hu v hv)
    have a := key 1 (by simp) 1 (by simp)
    have b := key 1 (by simp) 3 (by simp)
    have c := key 3 (by simp) 1 (by simp)
    rw [one_smul] at a a b c
    exact ⟨a, b, c, key 3 (by simp) 3 (by simp)⟩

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
    (hc : c < 24) : ∃ u n h t, column T s c = [u, n, h, t] ∧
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
  refine ⟨_, _, _, _, by rw [column, e0, e1, e2, e3]; exact e, ?_⟩
  rw [a2, ← add_assoc]
  exact lanes_column_sum.correct h₂ h₃ r0 r1 r2 r3 e o0.ne o0.ne_neg o1.ne o1.ne_neg o2.ne (ne_by o2.ne_neg)

/-- STATUS: P-384, AVX2, `[k]P` from its tables, as a relation: if `C` are the columns and the states `St` follow
the windows (the last one may read any four elements as its next column), the end gives Jacobian coordinates
of `k P`, for all `1 ≤ k < n`. -/
theorem horner_rel (hP : P ≠ 0) {k : ℕ} (h0 : 0 < k) (hk : k < P384.n) {T : List P384.F} (hT : TablesOk P T)
    (C : ℕ → List P384.F) (hC : ∀ c < 24, C c = column T (signs k) c) (St : ℕ → List P384.F)
    (hS : St 0 = lanes_horner_start.prog.eval (C 23 ++ C 22 ++ [2 * T.getD 64 0]))
    (hW : ∀ i < 22, St (i + 1) = lanes_horner_step.prog.eval (St i ++ C (22 - i) ++ C (21 - i)))
    {u₀ u₁ u₂ u₃ : P384.F} (hL : St 23 = lanes_horner_step.prog.eval (St 22 ++ C 0 ++ [u₀, u₁, u₂, u₃])) :
    ∃ X Y Z, finish (negated k) (St 23) (2 * T.getD 64 0) = [X, Y, Z] ∧ Rep.jac (k • P) X Y Z := by
  obtain ⟨res, safe⟩ := p384_avx2_mul.certified.sound (P384.addOrderOf_eq hP) (one_smul _ P) (T := pts P)
    (fun _ _ _ _ => rfl) h0 hk
  replace safe := safe List.not_mem_nil
  rw [show p384_avx2_mul.recoding = .odd 384 from rfl, signs_eq] at res safe
  have col := fun c hc => column_spec hT safe (c := c) hc
  generalize 2 * T.getD 64 0 = f at *
  have step : ∀ i < 23, ∀ {a1 a2 p K X Z v₀ v₁ v₂ v₃ : P384.F},
      Rep.jacL (S.reg (pts P) (signs k) (167 + 2 * i)) X (a1 - a2) (Z * f) ((a1 - a2) * K + p) →
      ∀ d, d = (C (22 - i)).getD 3 0 * (C (22 - i)).getD 2 0 →
      ∃ a1' a2' p' K' X' Z', lanes_horner_step.prog.eval ([a1, a2, p, K, X, Z, d, d ^ 2] ++ C (22 - i) ++ [v₀, v₁, v₂, v₃]) =
        [a1', a2', p', K', X', Z', v₃ * v₂, (v₃ * v₂) ^ 2] ∧
        Rep.jacL (S.reg (pts P) (signs k) (167 + 2 * (i + 1))) X' (a1' - a2') (Z' * f) ((a1' - a2') * K' + p') := by
    intro i hi a1 a2 p K X Z v₀ v₁ v₂ v₃ r d hd
    obtain ⟨u, n, h, t, e, rc⟩ := col (22 - i) (by omega)
    rw [hC _ (by omega), e] at hd ⊢
    obtain rfl : d = t * h := hd
    obtain ⟨w, o1, o2, o3, o4⟩ := window_ok safe (steps_window i hi).1 (steps_window i hi).2 (by omega) (by omega)
    obtain ⟨_, _, _, _, _, _, _, _, e'⟩ := lanes_horner_step.shape a1 a2 p K X Z (t * h) ((t * h) ^ 2) u n h t v₀ v₁ v₂ v₃
    obtain ⟨r', rfl, rfl⟩ := lanes_horner_step.correct h₂ h₃ r rc rfl e' o1 o2 o3 o4
    exact ⟨_, _, _, _, _, _, e', by rw [show 167 + 2 * (i + 1) = 168 + 2 * i + 1 by omega, w]; exact r'⟩
  have inv : ∀ i ≤ 22, ∃ a1 a2 p K X Z d, St i = [a1, a2, p, K, X, Z, d, d ^ 2] ∧
      d = (C (22 - i)).getD 3 0 * (C (22 - i)).getD 2 0 ∧
      Rep.jacL (S.reg (pts P) (signs k) (167 + 2 * i)) X (a1 - a2) (Z * f) ((a1 - a2) * K + p) := by
    intro i hi
    induction i with
    | zero =>
      obtain ⟨u, n, h, t, e, r⟩ := col 23 (by decide)
      obtain ⟨u', n', h', t', e', -⟩ := col 22 (by decide)
      obtain ⟨_, _, _, _, _, _, _, _, e''⟩ := lanes_horner_start.shape u n h t u' n' h' t' f
      obtain ⟨r', rfl, rfl⟩ := lanes_horner_start.correct h₂ h₃ r e''
      rw [hS, hC 23 (by decide), hC 22 (by decide), e, e']
      exact ⟨_, _, _, _, _, _, _, e'', rfl, r'⟩
    | succ i ih =>
      obtain ⟨a1, a2, p, K, X, Z, d, e, hd, r⟩ := ih (by omega)
      obtain ⟨u', n', h', t', e', -⟩ := col (21 - i) (by omega)
      obtain ⟨_, _, _, _, _, _, e'', r'⟩ := step i (by omega) (v₀ := u') (v₁ := n') (v₂ := h') (v₃ := t') r d hd
      rw [hW i (by omega), show 22 - (i + 1) = 21 - i by omega, hC (21 - i) (by omega), e, e']
      exact ⟨_, _, _, _, _, _, _, e'', rfl, r'⟩
  obtain ⟨a1, a2, p, K, X, Z, d, e, hd, r⟩ := inv 22 le_rfl
  obtain ⟨a1, a2, p, K, X, Z, e', r'⟩ := step 22 (by decide) (v₀ := u₀) (v₁ := u₁) (v₂ := u₂) (v₃ := u₃) r d hd
  obtain ⟨X', N', Z', e''⟩ := lanes_horner_end.shape a1 a2 p K X Z (u₃ * u₂) ((u₃ * u₂) ^ 2) f
  obtain ⟨x, y, q, hZ, e1, e2⟩ := lanes_horner_end.correct h₂ h₃ r' e''
  have e3 : lanes_horner_end.prog.eval (St 23 ++ [f]) = [X', N', Z'] := by rw [hL, e, e']; exact e''
  rw [finish, e3, ← res]
  refine ⟨_, _, _, rfl, jac_signed ⟨x, y, q, mul_ne_zero h₂ hZ, ?_, ?_⟩ _⟩
  · show 4 * X' = x * (2 * Z') ^ 2
    rw [e1]; ring
  · show 4 * N' = y * (2 * Z') ^ 3
    rw [e2]; ring

/-- STATUS: P-384, AVX2, `[k]P`, as a relation: if `D` are the states of 336 doublings on the slope plane, `T` the
tables, `C` the columns and `St` the states of the windows, the end gives Jacobian coordinates of `k P`, for every
point `P = (x, y)` and `1 ≤ k < n`. -/
theorem mul_rel (hP : IsAff P x y) {k : ℕ} (h0 : 0 < k) (hk : k < P384.n) (D : ℕ → List P384.F)
    (hE : D 0 = lanes_slope_enter.prog.eval [x, y])
    (hD : ∀ i < 336, D (i + 1) = lanes_slope_double.prog.eval (D i)) {T : List P384.F} (hT : T = tables D)
    (C : ℕ → List P384.F) (hC : ∀ c < 24, C c = column T (signs k) c) (St : ℕ → List P384.F)
    (hS : St 0 = lanes_horner_start.prog.eval (C 23 ++ C 22 ++ [2 * T.getD 64 0]))
    (hW : ∀ i < 22, St (i + 1) = lanes_horner_step.prog.eval (St i ++ C (22 - i) ++ C (21 - i)))
    {u₀ u₁ u₂ u₃ : P384.F} (hL : St 23 = lanes_horner_step.prog.eval (St 22 ++ C 0 ++ [u₀, u₁, u₂, u₃])) :
    ∃ X Y Z, finish (negated k) (St 23) (2 * T.getD 64 0) = [X, Y, Z] ∧ Rep.jac (k • P) X Y Z :=
  horner_rel hP.ne_zero h0 hk (hT ▸ tables_spec hP.ne_zero (plane_spec hP hE hD)) C hC St hS hW hL

/-- STATUS: P-384, AVX2: the model of the routine `[k]P` gives Jacobian coordinates of `k P` with `Z ≠ 0`, for every
point `P = (x, y)` and `1 ≤ k < n`. -/
theorem coreMul_correct (hP : IsAff P x y) {k : ℕ} (h0 : 0 < k) (hk : k < P384.n) :
    ∃ X Y Z, coreMul k x y = [X, Y, Z] ∧ Rep.jac (k • P) X Y Z := by
  have : ∀ a b c d : List P384.F, ∀ T s, ∃ u₀ u₁ u₂ u₃ : P384.F, column T s 0 = [u₀, u₁, u₂, u₃] :=
    fun _ _ _ _ _ _ => lanes_column_sum.shape _ _ _ _ _ _ _ _
  obtain ⟨u₀, u₁, u₂, u₃, e⟩ := this [] [] [] [] (tables (plane x y)) (signs k)
  exact mul_rel hP h0 hk (plane x y) rfl (fun i _ => Function.iterate_succ_apply' _ _ _) rfl _ (fun _ _ => rfl)
    (horner _ _) rfl (fun _ _ => rfl) (by rw [← e]; rfl)

end NistP.Models.P384Avx2
