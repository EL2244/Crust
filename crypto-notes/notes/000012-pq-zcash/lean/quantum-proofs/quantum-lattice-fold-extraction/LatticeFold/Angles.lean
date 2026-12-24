import Mathlib
/-! The angles of fixed-point amplification: the walk in a block, which polynomials it reaches, and the Chebyshev choice. -/
open Polynomial
open scoped ComplexConjugate
noncomputable section
namespace LatticeFold

/-- exp(iθ). -/
def rot (θ : ℝ) : ℂ := Complex.exp (θ * Complex.I)
theorem rot_norm (θ : ℝ) : ‖rot θ‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
theorem rot_neg (θ : ℝ) : rot θ * rot (-θ) = 1 := by rw [rot, rot, ← Complex.exp_add]; simp
theorem rot_conj (θ : ℝ) : conj (rot θ) = rot (-θ) := by rw [rot, rot, ← Complex.exp_conj]; simp
theorem rot_add (θ η : ℝ) : rot (θ + η) = rot θ * rot η := by rw [rot, rot, rot, ← Complex.exp_add]; push_cast; ring_nf
theorem exists_rot {a b : ℂ} (h : a * conj a = b * conj b) : ∃ θ, rot θ * a = b := by
  rw [Complex.mul_conj', Complex.mul_conj'] at h
  have n : ‖a‖ = ‖b‖ := (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 (by exact_mod_cast h)
  refine ⟨b.arg + -a.arg, ?_⟩
  nth_rw 2 [← Complex.norm_mul_exp_arg_mul_I a, ← Complex.norm_mul_exp_arg_mul_I b]
  rw [rot_add, n]
  show _ * (_ * rot a.arg) = _ * rot b.arg
  linear_combination (‖b‖ * rot b.arg) * rot_neg a.arg

/-- One pair of gates on the components along (1 − S)s and Ss, for the eigenvalue x. -/
def turn (x : ℝ) (a : ℝ × ℝ) (p : ℂ × ℂ) : ℂ × ℂ :=
  (p.1 + (rot a.2 - 1) * (p.1 * (1 - x) + rot a.1 * p.2 * x), rot a.1 * p.2 + (rot a.2 - 1) * (p.1 * (1 - x) + rot a.1 * p.2 * x))
def walk (x : ℝ) : List (ℝ × ℝ) → ℂ × ℂ → ℂ × ℂ
  | [], p => p
  | a :: l, p => walk x l (turn x a p)
theorem walk_snoc (x : ℝ) (a : ℝ × ℝ) : ∀ l p, walk x (l ++ [a]) p = turn x a (walk x l p)
  | [], _ => rfl
  | _ :: l, _ => walk_snoc x a l _

/-- The polynomial with conjugate coefficients. -/
abbrev cbar (P : ℂ[X]) : ℂ[X] := P.map (starRingEnd ℂ)
theorem top {P : ℂ[X]} {n : ℕ} (h : P.natDegree ≤ n) : (P * cbar P).coeff (n + n) = P.coeff n * conj (P.coeff n) := by
  rw [coeff_mul_add_eq_of_natDegree_le h (natDegree_map_le.trans h), coeff_map]
theorem above {P : ℂ[X]} {n k : ℕ} (h : P.natDegree ≤ n) (hk : n + n < k) : (P * cbar P).coeff k = 0 :=
  coeff_eq_zero_of_natDegree_lt ((natDegree_mul_le.trans (add_le_add h (natDegree_map_le.trans h))).trans_lt hk)
theorem drop {P : ℂ[X]} {n : ℕ} (h : P.natDegree ≤ n + 1) (z : P.coeff (n + 1) = 0) : P.natDegree ≤ n :=
  natDegree_le_pred h z

theorem reach : ∀ (n : ℕ) (A B : ℂ[X]), A.natDegree ≤ n → B.natDegree ≤ n → (1 - X) * (A * cbar A) + X * (B * cbar B) = 1 →
    ∃ (l : List (ℝ × ℝ)) (u v : ℝ), l.length = n ∧ ∀ x : ℝ, walk x l (1, 1) = (rot u * A.eval ↑x, rot v * B.eval ↑x)
  | 0, A, B, hA, hB, h => by
    rw [eq_C_of_natDegree_le_zero hA, eq_C_of_natDegree_le_zero hB] at h ⊢
    have a := congrArg (eval 0) h
    have b := congrArg (eval 1) h
    simp at a b
    obtain ⟨u, hu⟩ := exists_rot (a := A.coeff 0) (b := 1) (by simpa using a)
    obtain ⟨v, hv⟩ := exists_rot (a := B.coeff 0) (b := 1) (by simpa using b)
    exact ⟨[], u, v, rfl, fun x => by simp [walk, hu, hv]⟩
  | n + 1, A, B, hA, hB, h => by
    have a := congrArg (coeff · (n + 1 + (n + 1) + 1)) h
    simp only [sub_mul, one_mul, coeff_add, coeff_sub, coeff_X_mul, top hA, top hB, above hA (Nat.lt_succ_self _),
      coeff_one, Nat.succ_ne_zero, if_false] at a
    obtain ⟨θ, hθ⟩ := exists_rot (a := B.coeff (n + 1)) (b := A.coeff (n + 1)) (by linear_combination a)
    have w := congrArg (C : ℂ → ℂ[X]) (rot_neg θ)
    rw [C_mul, C_1] at w
    obtain ⟨G, hG⟩ : ∃ G, G = A - C (rot θ) * B := ⟨_, rfl⟩
    have dG : G.natDegree ≤ n := drop (hG ▸ (natDegree_sub_le _ _).trans (max_le hA ((natDegree_C_mul_le _ _).trans hB)))
      (by simp [hG, hθ])
    obtain ⟨M, hM⟩ : ∃ M, M = A - X * G := ⟨_, rfl⟩
    have dX : (X * G).natDegree ≤ n + 1 := natDegree_mul_le.trans (by rw [natDegree_X]; omega)
    have dM : M.natDegree ≤ n + 1 := hM ▸ (natDegree_sub_le _ _).trans (max_le hA dX)
    have id : M * cbar M + (X * (G * cbar G) - X * (X * (G * cbar G))) = 1 := by
      simp only [hM, hG, cbar, Polynomial.map_sub, Polynomial.map_mul, map_X, map_C, rot_conj] at h ⊢
      linear_combination h + (X * B * Polynomial.map (starRingEnd ℂ) B) * w
    have b := congrArg (coeff · (n + n + 1 + 1)) id
    simp only [coeff_add, coeff_sub, coeff_X_mul, top dG, above dG (Nat.lt_succ_self _), coeff_one, Nat.succ_ne_zero,
      if_false] at b
    rw [show n + n + 1 + 1 = n + 1 + (n + 1) by ring, top dM] at b
    obtain ⟨η, hη⟩ := exists_rot (a := M.coeff (n + 1)) (b := -G.coeff n) (by rw [map_neg]; linear_combination b)
    have w' := congrArg (C : ℂ → ℂ[X]) (rot_neg η)
    rw [C_mul, C_1] at w'
    have dA : (C (rot η) * M + X * G).natDegree ≤ n :=
      drop ((natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans dM) dX)) (by simp [coeff_X_mul, hη])
    obtain ⟨l, u, v, e, k⟩ := reach n (C (rot η) * M + X * G) (C (rot η) * M + X * G - G) dA
      ((natDegree_sub_le _ _).trans (max_le dA dG)) (by
        simp only [cbar, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, map_X, map_C, rot_conj] at id ⊢
        linear_combination id + (M * Polynomial.map (starRingEnd ℂ) M) * w')
    refine ⟨l ++ [(u + -v, -η)], u, u + θ, by simp [e], fun x => ?_⟩
    have eA : A.eval ↑x = M.eval ↑x + x * G.eval ↑x := by simp [hM]
    have eB : rot θ * B.eval ↑x = A.eval ↑x - G.eval ↑x := by simp [hG]
    rw [walk_snoc, k, turn]
    simp only [eval_add, eval_sub, eval_mul, eval_C, eval_X, rot_add, mul_assoc (rot u) (rot θ), eB, eA]
    generalize M.eval ↑x = m; generalize G.eval ↑x = g
    have z : rot u * rot (-v) * (rot v * (rot η * m + x * g - g)) = rot u * (rot η * m + x * g - g) := by
      linear_combination (rot u * (rot η * m + x * g - g)) * rot_neg v
    rw [z]
    ext <;> simp only <;> linear_combination (rot u * m) * rot_neg η

theorem nonneg_of_ne {f : ℝ → ℝ} (c : Continuous f) (z : ℝ) (h : ∀ x, x ≠ z → 0 ≤ f x) (x : ℝ) : 0 ≤ f x :=
  (dense_compl_singleton z).induction (P := fun x => 0 ≤ f x) h (isClosed_le continuous_const c) x

/-- A real polynomial that is nonnegative on the line is |r|². -/
theorem square : ∀ (n : ℕ) (B : ℝ[X]), B.natDegree ≤ 2 * n → (∀ x, 0 ≤ B.eval x) →
    ∃ r : ℂ[X], r.natDegree ≤ n ∧ B.map (algebraMap ℝ ℂ) = r * cbar r := by
  have base : ∀ B : ℝ[X], B.natDegree = 0 → (∀ x, 0 ≤ B.eval x) →
      ∃ r : ℂ[X], r.natDegree ≤ 0 ∧ B.map (algebraMap ℝ ℂ) = r * cbar r := fun B d h => by
    rw [eq_C_of_natDegree_eq_zero d] at h ⊢
    refine ⟨C (√(B.coeff 0) : ℝ), by simp, ?_⟩
    rw [cbar, map_C, map_C, Complex.conj_ofReal, ← C_mul, ← Complex.ofReal_mul, Real.mul_self_sqrt (by simpa using h 0)]; rfl
  intro n
  induction n with
  | zero => exact fun B d => base B (Nat.le_zero.1 d)
  | succ n ih =>
    intro B d h
    by_cases d0 : B.natDegree = 0
    · obtain ⟨r, a, b⟩ := base B d0 h; exact ⟨r, a.trans (Nat.zero_le _), b⟩
    have B0 : B ≠ 0 := fun e => d0 (by simp [e])
    obtain ⟨z, hz⟩ := Complex.exists_root (f := B.map (algebraMap ℝ ℂ))
      (by rw [degree_map]; exact natDegree_pos_iff_degree_pos.1 (Nat.pos_of_ne_zero d0))
    have hz' : aeval z B = 0 := by rwa [IsRoot, eval_map_algebraMap] at hz
    have nz : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have dv : X ^ 2 - C (2 * z.re) * X + C (‖z‖ ^ 2) ∣ B := by
      by_cases i : z.im = 0; swap
      · exact B.quadratic_dvd_of_aeval_eq_zero_im_ne_zero hz' i
      have e : z = algebraMap ℝ ℂ z.re := Complex.ext rfl (by simp [i])
      rw [e, aeval_algebraMap_apply, coe_aeval_eq_eval, map_eq_zero] at hz'
      obtain ⟨B1, h1⟩ := dvd_iff_isRoot.2 hz'
      have s : ∀ x, 0 ≤ (x - z.re) * B1.eval x := fun x => by simpa [h1] using h x
      have p := nonneg_of_ne (f := fun t => B1.eval (z.re + t ^ 2)) (by fun_prop) 0 (fun t t0 =>
        nonneg_of_mul_nonneg_right (s _) (by simpa using pow_pos (abs_pos.2 t0) 2)) 0
      have q := nonneg_of_ne (f := fun t => -B1.eval (z.re - t ^ 2)) (by fun_prop) 0 (fun t t0 => by
        have := s (z.re - t ^ 2)
        exact nonneg_of_mul_nonneg_right (a := t ^ 2) (by linarith) (by simpa using pow_pos (abs_pos.2 t0) 2)) 0
      obtain ⟨B2, h2⟩ := dvd_iff_isRoot.2 (show B1.IsRoot z.re from le_antisymm (by simpa using q) (by simpa using p))
      refine ⟨B2, ?_⟩
      rw [h1, h2, nz, i]; simp only [C_mul, C_add, C_pow, C_0, map_ofNat]; ring
    obtain ⟨B', e⟩ := dv
    have B'0 : B' ≠ 0 := fun k => B0 (by simp [e, k])
    have dq : (X ^ 2 - C (2 * z.re) * X + C (‖z‖ ^ 2) : ℝ[X]).natDegree = 2 := by compute_degree!
    have d' : B'.natDegree ≤ 2 * n := by
      rw [e, natDegree_mul (fun k => by rw [k, natDegree_zero] at dq; omega) B'0, dq] at d; omega
    obtain ⟨r, a, b⟩ := ih B' d' (nonneg_of_ne B'.continuous z.re fun x ne => by
      have := h x
      rw [e] at this
      simp only [eval_mul, eval_add, eval_sub, eval_pow, eval_X, eval_C, nz] at this
      exact nonneg_of_mul_nonneg_right this (by nlinarith [pow_pos (abs_pos.2 (sub_ne_zero.2 ne)) 2, sq_abs (x - z.re)]))
    refine ⟨(X - C z) * r, natDegree_mul_le.trans (by rw [natDegree_X_sub_C]; omega), ?_⟩
    have c1 : (C ((2 * z.re : ℝ) : ℂ) : ℂ[X]) = C z + C (conj z) := by rw [← C_add, Complex.add_conj]
    have c2 : (C ((‖z‖ ^ 2 : ℝ) : ℂ) : ℂ[X]) = C z * C (conj z) := by rw [← C_mul, Complex.mul_conj']; push_cast; rfl
    rw [e, Polynomial.map_mul, b]
    simp only [cbar, Polynomial.map_mul, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow, map_X, map_C,
      Complex.coe_algebraMap, c1, c2]
    ring

/-- T_(2n+1)(y) = y · odd n (y²). -/
def odd : ℕ → ℝ[X]
  | 0 => 1
  | 1 => C 4 * X - C 3
  | n + 2 => (C 4 * X - C 2) * odd (n + 1) - odd n
theorem odd_deg : ∀ n, (odd n).natDegree ≤ n
  | 0 => by simp [odd]
  | 1 => by rw [odd]; compute_degree
  | n + 2 => (natDegree_sub_le _ _).trans (max_le (natDegree_mul_le.trans (by
      have : (C 4 * X - C 2 : ℝ[X]).natDegree ≤ 1 := by compute_degree
      have := odd_deg (n + 1); omega)) ((odd_deg n).trans (by omega)))
theorem odd_cos (θ : ℝ) : ∀ n : ℕ, Real.cos θ * (odd n).eval (Real.cos θ ^ 2) = Real.cos ((2 * n + 1) * θ)
  | 0 => by simp [odd]
  | 1 => by rw [show (2 * (1 : ℕ) + 1) * θ = 3 * θ by push_cast; ring, Real.cos_three_mul]; simp [odd]; ring
  | n + 2 => by
    have a := odd_cos θ n
    have b := odd_cos θ (n + 1)
    rw [show (2 * n + 1) * θ = (2 * (n + 1 : ℕ) + 1) * θ - 2 * θ by push_cast; ring, Real.cos_sub, Real.cos_two_mul] at a
    rw [show (2 * (n + 2 : ℕ) + 1) * θ = (2 * (n + 1 : ℕ) + 1) * θ + 2 * θ by push_cast; ring, Real.cos_add, Real.cos_two_mul]
    simp only [odd, eval_sub, eval_mul, eval_C, eval_X]
    linear_combination (4 * Real.cos θ ^ 2 - 2) * b - a
theorem odd_cosh (θ : ℝ) : ∀ n : ℕ, Real.cosh θ * (odd n).eval (Real.cosh θ ^ 2) = Real.cosh ((2 * n + 1) * θ)
  | 0 => by simp [odd]
  | 1 => by rw [show (2 * (1 : ℕ) + 1) * θ = 3 * θ by push_cast; ring, Real.cosh_three_mul]; simp [odd]; ring
  | n + 2 => by
    have a := odd_cosh θ n
    have b := odd_cosh θ (n + 1)
    have c : Real.cosh (2 * θ) = 2 * Real.cosh θ ^ 2 - 1 := by rw [Real.cosh_two_mul, Real.sinh_sq]; ring
    rw [show (2 * n + 1) * θ = (2 * (n + 1 : ℕ) + 1) * θ - 2 * θ by push_cast; ring, Real.cosh_sub, c] at a
    rw [show (2 * (n + 2 : ℕ) + 1) * θ = (2 * (n + 1 : ℕ) + 1) * θ + 2 * θ by push_cast; ring, Real.cosh_add, c]
    simp only [odd, eval_sub, eval_mul, eval_C, eval_X]
    linear_combination (4 * Real.cosh θ ^ 2 - 2) * b - a
theorem odd_low (n : ℕ) {z : ℝ} (h : z ≤ 1) : z * (odd n).eval z ^ 2 ≤ 1 := by
  rcases le_total z 0 with z0 | z0
  · exact (mul_nonpos_of_nonpos_of_nonneg z0 (sq_nonneg _)).trans zero_le_one
  have := odd_cos (Real.arccos √z) n
  rw [Real.cos_arccos (by linarith [Real.sqrt_nonneg z]) (Real.sqrt_le_one.2 h), Real.sq_sqrt z0] at this
  have e := congrArg (· ^ 2) this
  simp only [mul_pow, Real.sq_sqrt z0] at e
  exact e ▸ Real.cos_sq_le_one _
theorem odd_high (n : ℕ) {z : ℝ} (h : 1 ≤ z) : ∃ θ, 0 ≤ θ ∧ Real.cosh θ ^ 2 = z ∧
    z * (odd n).eval z ^ 2 = Real.cosh ((2 * n + 1) * θ) ^ 2 := by
  have s : 1 ≤ √z := Real.one_le_sqrt.2 h
  have e : Real.cosh (Real.arcosh √z) ^ 2 = z := by rw [Real.cosh_arcosh s, Real.sq_sqrt (by linarith)]
  exact ⟨_, Real.arcosh_nonneg s, e, by rw [← odd_cosh, mul_pow, e]⟩
theorem cosh_sq_le {a b : ℝ} (a0 : 0 ≤ a) (b0 : 0 ≤ b) : Real.cosh a ^ 2 ≤ Real.cosh b ^ 2 ↔ a ≤ b := by
  rw [pow_le_pow_iff_left₀ (Real.cosh_pos _).le (Real.cosh_pos _).le two_ne_zero, Real.cosh_le_cosh, abs_of_nonneg a0,
    abs_of_nonneg b0]

/-- The vector with the components p. -/
def emb (x : ℝ) (p : ℂ × ℂ) : WithLp 2 (ℂ × ℂ) := WithLp.toLp 2 ((√(1 - x) : ℝ) * p.1, (√x : ℝ) * p.2)
theorem emb_norm {x : ℝ} (x0 : 0 ≤ x) (x1 : x ≤ 1) (p) : ‖emb x p‖ ^ 2 = (1 - x) * ‖p.1‖ ^ 2 + x * ‖p.2‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2]
  simp [emb, mul_pow, Real.sq_sqrt x0, Real.sq_sqrt (sub_nonneg.2 x1)]
theorem emb_add (x : ℝ) (p q) : emb x (p + q) = emb x p + emb x q := by
  simp only [emb, ← WithLp.toLp_add, Prod.mk_add_mk, Prod.fst_add, Prod.snd_add, mul_add]
theorem turn_sq (x : ℝ) (a p) : (1 - x) * ‖(turn x a p).1‖ ^ 2 + x * ‖(turn x a p).2‖ ^ 2 = (1 - x) * ‖p.1‖ ^ 2 + x * ‖p.2‖ ^ 2 := by
  have : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * conj z := fun z => by rw [Complex.mul_conj']; push_cast; rfl
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_add, Complex.ofReal_mul, this, turn, map_add, map_mul, map_sub, map_one, rot_conj,
    Complex.conj_ofReal, Complex.ofReal_sub, Complex.ofReal_one]
  linear_combination (x * p.2 * conj p.2) * rot_neg a.1
    + ((p.1 * (1 - x) + rot a.1 * p.2 * x) * (conj p.1 * (1 - x) + rot (-a.1) * conj p.2 * x)) * rot_neg a.2
theorem walk_sq (x : ℝ) : ∀ l p, (1 - x) * ‖(walk x l p).1‖ ^ 2 + x * ‖(walk x l p).2‖ ^ 2 = (1 - x) * ‖p.1‖ ^ 2 + x * ‖p.2‖ ^ 2
  | [], _ => rfl
  | a :: l, p => (walk_sq x l _).trans (turn_sq x a p)
theorem walk_near {x : ℝ} (x0 : 0 ≤ x) (x1 : x ≤ 1) : ∀ (l : List (ℝ × ℝ)) (p q : ℂ × ℂ) (u : ℝ), p = q + (rot u, rot u) →
    ∃ q' u', walk x l p = q' + (rot u', rot u') ∧ ‖emb x q'‖ ≤ ‖emb x q‖ + 2 * l.length * √x
  | [], p, q, u, h => ⟨q, u, h, by simp⟩
  | a :: l, p, q, u, h => by
    obtain ⟨q', u', e, k⟩ := walk_near x0 x1 l (turn x a p) (turn x (0, a.2) (turn x (a.1, 0) q + (0, rot u * (rot a.1 - 1))))
      (u + a.2) (by rw [h]; ext <;> simp [turn, rot_add, show rot 0 = 1 by simp [rot]] <;> ring)
    refine ⟨q', u', e, k.trans ?_⟩
    have n : ∀ a p, ‖emb x (turn x a p)‖ = ‖emb x p‖ := fun a p =>
      (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 (by rw [emb_norm x0 x1, emb_norm x0 x1, turn_sq])
    have m : ‖emb x (0, rot u * (rot a.1 - 1))‖ ≤ 2 * √x := by
      refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
      have := (norm_sub_le (rot a.1) 1).trans_eq (by rw [rot_norm, norm_one])
      rw [emb_norm x0 x1, mul_pow, Real.sq_sqrt x0, norm_mul, rot_norm, one_mul, norm_zero]
      nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) this 2) x0]
    have := norm_add_le (emb x (turn x (a.1, 0) q)) (emb x (0, rot u * (rot a.1 - 1)))
    rw [n, emb_add, List.length_cons]; rw [n] at this; push_cast; linarith
theorem walk_le {x : ℝ} (x0 : 0 ≤ x) (x1 : x ≤ 1) (l : List (ℝ × ℝ)) :
    x * ‖(walk x l (1, 1)).2‖ ^ 2 ≤ (2 * l.length + 1) ^ 2 * x := by
  obtain ⟨q, u, e, k⟩ := walk_near x0 x1 l (1, 1) 0 0 (by simp [rot])
  rw [show emb x 0 = 0 by simp [emb], norm_zero, zero_add] at k
  have a := pow_le_pow_left₀ (norm_nonneg _) k 2
  rw [emb_norm x0 x1, mul_pow, Real.sq_sqrt x0] at a
  rcases x0.eq_or_lt with rfl | p
  · simp
  have b : ‖q.2‖ ≤ 2 * l.length := (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1
    (le_of_mul_le_mul_left (by nlinarith [mul_nonneg (sub_nonneg.2 x1) (sq_nonneg ‖q.1‖)]) p)
  rw [mul_comm, e]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
    ((norm_add_le _ _).trans (add_le_add b (rot_norm u).le)) 2) x0

theorem scalar_angles {τ β : ℝ} (τ0 : 0 < τ) (β0 : 0 < β) (β1 : β < 1) {n : ℕ} (hn : Real.log (2 / √β) / √τ ≤ 2 * n + 1) :
    ∃ l : List (ℝ × ℝ), l.length = n ∧ ∀ x, 0 ≤ x → x ≤ 1 → 0 ≤ x * ‖(walk x l (1, 1)).2‖ ^ 2 ∧
      x * ‖(walk x l (1, 1)).2‖ ^ 2 ≤ 1 ∧ (τ ≤ x → 1 - β ≤ x * ‖(walk x l (1, 1)).2‖ ^ 2) ∧
      x * ‖(walk x l (1, 1)).2‖ ^ 2 ≤ (2 * n + 1) ^ 2 * x := by
  have δ0 := Real.sqrt_pos.2 β0
  have δ1 : 1 ≤ 1 / √β := by rw [le_div_iff₀ δ0]; linarith [Real.sqrt_le_one.2 β1.le]
  have L0 : (0 : ℝ) < 2 * n + 1 := by positivity
  obtain ⟨t, ht⟩ : ∃ t, t = Real.arcosh (1 / √β) / (2 * n + 1) := ⟨_, rfl⟩
  have t0 : 0 ≤ t := ht ▸ div_nonneg (Real.arcosh_nonneg δ1) L0.le
  have tL : β * Real.cosh ((2 * n + 1) * t) ^ 2 = 1 := by
    rw [ht, mul_div_cancel₀ _ L0.ne', Real.cosh_arcosh δ1, div_pow, Real.sq_sqrt β0.le]; field_simp
  have tτ : t ^ 2 ≤ τ := by
    refine (pow_le_pow_left₀ t0 (b := √τ) ?_ 2).trans_eq (Real.sq_sqrt τ0.le)
    rw [div_le_iff₀ (Real.sqrt_pos.2 τ0)] at hn
    rw [ht, div_le_iff₀ L0, mul_comm]
    refine (Real.log_le_log (by positivity) ?_).trans hn
    have : √((1 / √β) ^ 2 - 1) ≤ 1 / √β := Real.sqrt_le_iff.2 ⟨by positivity, by linarith⟩
    linear_combination this
  obtain ⟨c, hc⟩ : ∃ c, c = Real.cosh t := ⟨_, rfl⟩
  have c1 : 1 ≤ c := hc ▸ Real.one_le_cosh t
  obtain ⟨A, hA⟩ : ∃ A : ℝ[X], A = C (√β * c) * (odd n).comp (C (c ^ 2) * (1 - X)) := ⟨_, rfl⟩
  have dA : A.natDegree ≤ n := hA ▸ (natDegree_C_mul_le _ _).trans (natDegree_comp_le.trans (by
    have : (C (c ^ 2) * (1 - X) : ℝ[X]).natDegree ≤ 1 := by compute_degree
    exact (Nat.mul_le_mul (odd_deg n) this).trans_eq (mul_one _)))
  have f : ∀ x, (1 - x) * A.eval x ^ 2 = β * (c ^ 2 * (1 - x) * (odd n).eval (c ^ 2 * (1 - x)) ^ 2) := fun x => by
    simp only [hA, eval_mul, eval_C, eval_comp, eval_sub, eval_one, eval_X, mul_pow, Real.sq_sqrt β0.le]; ring
  have lo : ∀ x, 0 ≤ x → (1 - x) * A.eval x ^ 2 ≤ 1 := fun x x0 => by
    rw [f]
    rcases le_total (c ^ 2 * (1 - x)) 1 with h | h
    · nlinarith [odd_low n h]
    obtain ⟨θ, θ0, e, k⟩ := odd_high n h
    rw [k]
    refine (mul_le_mul_of_nonneg_left ((cosh_sq_le (by positivity) (by positivity)).2 (mul_le_mul_of_nonneg_left
      ((cosh_sq_le θ0 t0).1 ?_) L0.le)) β0.le).trans_eq tL
    rw [e, ← hc]; nlinarith [mul_nonneg (sq_nonneg c) x0]
  have hi : ∀ x, x ≤ 0 → 1 ≤ (1 - x) * A.eval x ^ 2 := fun x x0 => by
    have g : c ^ 2 ≤ c ^ 2 * (1 - x) := by nlinarith [mul_nonneg (sq_nonneg c) (neg_nonneg.2 x0)]
    obtain ⟨θ, θ0, e, k⟩ := odd_high n ((one_le_pow₀ c1).trans g)
    rw [f, k]
    refine tL.symm.trans_le (mul_le_mul_of_nonneg_left ((cosh_sq_le (by positivity) (by positivity)).2
      (mul_le_mul_of_nonneg_left ((cosh_sq_le t0 θ0).1 ?_) L0.le)) β0.le)
    rwa [e, ← hc]
  obtain ⟨B, hB⟩ : X ∣ 1 - (1 - X) * A ^ 2 := X_dvd_iff.2 (by
    have := le_antisymm (lo 0 le_rfl) (hi 0 le_rfl)
    rw [coeff_zero_eq_eval_zero]; simp only [eval_sub, eval_mul, eval_pow, eval_one, eval_X]; linarith)
  have eB : ∀ x, 1 - (1 - x) * A.eval x ^ 2 = x * B.eval x := fun x => by simpa using congrArg (eval x) hB
  have dB : B.natDegree ≤ 2 * n := by
    by_cases z : B = 0
    · simp [z]
    have : (1 - (1 - X) * A ^ 2).natDegree ≤ 1 + 2 * n := (natDegree_sub_le _ _).trans (max_le (by simp)
      (natDegree_mul_le.trans (add_le_add (by compute_degree) (natDegree_pow_le.trans (by omega)))))
    rw [hB, natDegree_X_mul z] at this; omega
  obtain ⟨r, dr, hr⟩ := square n B dB (nonneg_of_ne B.continuous 0 fun x ne => by
    rcases lt_or_gt_of_ne ne with h | h
    · exact nonneg_of_mul_nonneg_right (a := -x) (by linarith [eB x, hi x h.le]) (by linarith)
    · exact nonneg_of_mul_nonneg_right (a := x) (by linarith [eB x, lo x h.le]) h)
  obtain ⟨l, u, v, e, k⟩ := reach n (A.map (algebraMap ℝ ℂ)) r (natDegree_map_le.trans dA) dr (by
    have := congrArg (Polynomial.map (algebraMap ℝ ℂ)) hB
    simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, map_X, hr] at this
    rw [show cbar (A.map (algebraMap ℝ ℂ)) = A.map (algebraMap ℝ ℂ) by ext; simp]
    linear_combination -this)
  refine ⟨l, e, fun x x0 x1 => ?_⟩
  have s := walk_sq x l (1, 1)
  have a : ‖(walk x l (1, 1)).1‖ ^ 2 = A.eval x ^ 2 := by
    rw [k, norm_mul, rot_norm, one_mul, show (x : ℂ) = algebraMap ℝ ℂ x from rfl, eval_map_apply]; simp
  rw [a, norm_one] at s
  refine ⟨by positivity, by nlinarith [mul_nonneg (sub_nonneg.2 x1) (sq_nonneg (A.eval x))], fun h => ?_, e ▸ walk_le x0 x1 l⟩
  have g : c ^ 2 * (1 - x) ≤ 1 := by
    have p : c ^ 2 ≤ Real.exp (t ^ 2) := by
      rw [show t ^ 2 = (2 : ℕ) * (t ^ 2 / 2) by push_cast; ring, Real.exp_nat_mul, hc]
      exact pow_le_pow_left₀ (Real.cosh_pos _).le (Real.cosh_le_exp_half_sq t) 2
    have q := Real.add_one_le_exp (-t ^ 2)
    refine (mul_le_mul p (show 1 - x ≤ Real.exp (-t ^ 2) by linarith) (by linarith) (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add]; simp
  have := mul_le_mul_of_nonneg_left (odd_low n g) β0.le
  rw [← f] at this; linarith
end LatticeFold
