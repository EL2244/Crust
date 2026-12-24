import NistP.Formulas.PlaneDivision
import NistP.Formulas.Doubling.DblTangent4m3s
import NistP.Formulas.Doubling.DblTangent4m4s
import NistP.Formulas.Doubling.PlaneDbl4m4s
import NistP.Formulas.Doubling.PlaneMultiples4p7m1s
import NistP.Formulas.Doubling.PlaneOddMultiples15

/-!
# Chains of consecutive doublings

The theorems of the single formulas are for one step from a finite point. Here: doubling in
tangent coordinates has no exceptional case at all, so neither has a chain of them; the points that have a
state of the slope plane; and chains on the slope plane.
-/
namespace NistP.Formulas

variable {F : Type*} [Field F] [DecidableEq F] {a b : F}

/-- A step that multiplies by `c` wherever `ok` holds multiplies by `c ^ n` in `n` turns. -/
theorem iterate_rep {A σ : Type*} [AddCommGroup A] {R : A → σ → Prop} {f : σ → σ} {c : ℤ}
    {ok : A → Prop} (h : ∀ P s, R P s → ok P → R (c • P) (f s)) (n : ℕ) {P : A} {s : σ}
    (hR : R P s) (hok : ∀ i < n, ok (c ^ i • P)) : R (c ^ n • P) (f^[n] s) := by
  induction n with
  | zero => simpa using hR
  | succ n ih =>
    rw [Function.iterate_succ_apply', pow_succ', mul_smul]
    exact h _ _ (ih fun i hi => hok i (by omega)) (hok n (by omega))

/-! ## Tangent coordinates -/

/-- Tangent coordinates `[X, N, Z, L]` for all points: the point at infinity is
`(s², 2 s³, 0, 3 s⁴)`, `s ≠ 0`. -/
def Tangent (P : Pt a b) (v : List F) : Prop :=
  ∃ X N Z L, v = [X, N, Z, L] ∧
    ((P = 0 ∧ X ≠ 0 ∧ Z = 0 ∧ N ^ 2 = 4 * X ^ 3 ∧ L = 3 * X ^ 2) ∨ Rep.jacL P X N Z L)

/-- STATUS: In characteristic not 2 or 3 the seven-product doubling gives `-2 P` for every point `P` of
every curve, the point at infinity and points of order two included. -/
theorem Tangent.double (h₂ : (2 : F) ≠ 0) (h₃ : (3 : F) ≠ 0) {P : Pt a b} {v : List F}
    (h : Tangent P v) : Tangent ((-2 : ℤ) • P) (dbl_tangent_4m3s.prog.eval v) := by
  obtain ⟨X, N, Z, L, rfl, h⟩ := h
  obtain ⟨X', N', Z', L', e⟩ := dbl_tangent_4m3s.shape X N Z L
  refine ⟨X', N', Z', L', e, ?_⟩
  rcases h with ⟨rfl, hX, hZ, hN, rfl⟩ | h
  · obtain ⟨eX, eN, eL⟩ := dbl_tangent_4m3s.case4 (a := a) (b := b) h₂ h₃ e
    have eX' : X' = X ^ 4 := by rw [eX, hN]; ring
    have eN' : N' = -2 * X ^ 6 := by
      rw [eN, show N ^ 4 = (N ^ 2) ^ 2 by ring, hN]; ring
    refine .inl ⟨smul_zero _, eX' ▸ pow_ne_zero 4 hX,
      dbl_tangent_4m3s.case2 (a := a) (b := b) h₂ h₃ e hZ, ?_, ?_⟩
    · rw [eX', eN']; ring
    · rw [eL, eN', eX', hN]; ring
  · by_cases h0 : (2 : ℤ) • P = 0
    · obtain ⟨hO, hZ, hL⟩ := dbl_tangent_4m3s.case1 h₂ h₃ h e h0
      rcases hO with ⟨-, hX, -, hN⟩ | ⟨x, y, hP, -⟩
      · exact .inl ⟨by rw [neg_smul, h0, neg_zero], hX, hZ, hN, hL⟩
      · exact absurd rfl hP.ne_zero
    · exact .inr (dbl_tangent_4m3s.correct h₂ h₃ h e h0)

/-- STATUS: `n` seven-product doublings multiply any point by `(-2) ^ n`. -/
theorem Tangent.run (h₂ : (2 : F) ≠ 0) (h₃ : (3 : F) ≠ 0) {P : Pt a b} {v : List F}
    (h : Tangent P v) (n : ℕ) :
    Tangent ((-2 : ℤ) ^ n • P) (dbl_tangent_4m3s.prog.eval^[n] v) :=
  iterate_rep (ok := fun _ => True) (fun _ _ h _ => h.double h₂ h₃) n h fun _ _ => trivial

/-- STATUS: The programs of seven and of eight multiplications have the same results on any four inputs, over
any commutative ring. -/
theorem tangent_4m4s_eq_4m3s {R : Type*} [CommRing R] (X N Z L : R) :
    dbl_tangent_4m4s.prog.eval [X, N, Z, L] = dbl_tangent_4m3s.prog.eval [X, N, Z, L] := by
  obtain ⟨X₁, N₁, Z₁, L₁, e₁⟩ := dbl_tangent_4m4s.shape X N Z L
  obtain ⟨X₂, N₂, Z₂, L₂, e₂⟩ := dbl_tangent_4m3s.shape X N Z L
  rw [e₁, e₂]
  refine dbl_tangent_4m4s.lines e₁ fun _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8 => ?_
  refine dbl_tangent_4m3s.lines e₂ fun _ _ _ _ _ k1 k2 k3 k4 k5 k6 k7 k8 k9 => ?_
  subst_vars
  simp only [List.cons.injEq, and_true, true_and]
  constructor <;> ring

/-! ## The slope plane -/

/-- STATUS: A point that has a state of the slope plane has no order 1, 2, 3 or 4. -/
theorem plane_orders (h₂ : (2 : F) ≠ 0) (h₃ : (3 : F) ≠ 0) {P : Pt a b} {e t s k : F}
    (h : Rep.plane P e t s k) :
    P ≠ 0 ∧ (2 : ℤ) • P ≠ 0 ∧ (3 : ℤ) • P ≠ 0 ∧ (4 : ℤ) • P ≠ 0 := by
  obtain ⟨_, _, _, _, _, _, _, _, ε⟩ := plane_multiples_4p_7m1s.shape (e + t) t s
  obtain ⟨⟨_, _, h1, -⟩, ⟨_, _, h2, -⟩, ⟨_, _, h3, -⟩, ⟨_, _, h4, -⟩⟩ :=
    plane_multiples_4p_7m1s.correct h₂ h₃ h rfl ε rfl
  exact ⟨h1.ne_zero, h2.ne_zero, h3.ne_zero, h4.ne_zero⟩

/-- Two states of one point differ by the ratio of their scales. -/
theorem plane_scale (h₂ : (2 : F) ≠ 0) (h₃ : (3 : F) ≠ 0) {P : Pt a b} {e t s k e' t' s' k' : F}
    (h : Rep.plane P e t s k) (h' : Rep.plane P e' t' s' k') :
    e * k' = e' * k ∧ t * k' = t' * k ∧ s * k' = s' * k := by
  have h2P := (plane_orders h₂ h₃ h).2.1
  obtain ⟨x, y, p, hk, r1, r2, r3⟩ := h
  obtain ⟨x', y', p', hk', q1, q2, q3⟩ := h'
  obtain ⟨rfl, rfl⟩ := p.unique p'
  have hy : 2 * y ≠ 0 := by rwa [two_zsmul, Ne, p.add_self_eq_zero_iff] at h2P
  have hst : s * t * (s + e + t) ≠ 0 := r2 ▸ mul_ne_zero hy (pow_ne_zero _ hk)
  have h4 : (4 : F) ≠ 0 := by rw [show (4 : F) = 2 * 2 by norm_num]; exact mul_ne_zero h₂ h₂
  have l : (s + e + 2 * t) * k' = (s' + e' + 2 * t') * k := by
    apply mul_left_cancel₀ (mul_ne_zero hy (mul_ne_zero (pow_ne_zero 3 hk) (pow_ne_zero 3 hk')))
    linear_combination k' ^ 4 * (s + e + 2 * t) * r2 - k' ^ 4 * r3 - k ^ 4 * (s' + e' + 2 * t') * q2 + k ^ 4 * q3
  have d : s * t * k' ^ 2 = s' * t' * k ^ 2 := by
    apply mul_left_cancel₀ h4
    linear_combination k ^ 2 * q1 - k' ^ 2 * r1 - ((s + e + 2 * t) * k' + (s' + e' + 2 * t') * k) * l
  have w : (s + e + t) * k' = (s' + e' + t') * k := by
    apply mul_left_cancel₀ (mul_ne_zero (left_ne_zero_of_mul hst) (pow_ne_zero 2 hk'))
    linear_combination k ^ 3 * q2 - k' ^ 3 * r2 - (s' + e' + t') * k * d
  have ht : t * k' = t' * k := by linear_combination l - w
  have hs : s * k' = s' * k := by
    apply mul_left_cancel₀ (mul_ne_zero (right_ne_zero_of_mul (left_ne_zero_of_mul hst)) hk')
    linear_combination d - s' * k * ht
  exact ⟨by linear_combination w - ht - hs, ht, hs⟩

open WeierstrassCurve in
/-- STATUS: Every state of `P = (x, y)`, at any place of a chain, is that of `plane_entry_division` up to one factor `c`,
and the step from it gives the values of `plane_step_division` up to `c⁴`, for `F` up to `c²`. -/
theorem plane_each_step (h₂ : (2 : F) ≠ 0) (h₃ : (3 : F) ≠ 0) {P : Pt a b} {x y e t s eta k e' t' s' eta' f : F}
    (hP : IsAff P x y) (h : Rep.plane P e t s k) (ε : plane_dbl_4m4s.prog.eval [e, t, s, eta] = [e', t', s', eta', f]) :
    let ψ : ℕ → F := fun n => ((short a b).preΨ' n).eval x
    ∃ c, c ≠ 0 ∧ s = c * ψ 3 ^ 3 ∧ t = c * ψ 4 ^ 2 ∧ e + t = c * ψ 5 ∧
      s' = c ^ 4 * ψ 6 ^ 3 ∧ t' = f ^ 2 ∧ ψ 4 * f = c ^ 2 * ψ 8 ∧ e' + t' = c ^ 4 * ψ 10 := by
  intro ψ
  obtain ⟨-, o2, o3, o4⟩ := plane_orders h₂ h₃ h
  obtain ⟨e0, t0, s0, η0, D, ε0⟩ := plane_entry_6m5s.shape x (2 * y) 1 (3 * x ^ 2 + a)
  obtain ⟨e1, t1, s1, η1, f1, ε1⟩ := plane_dbl_4m4s.shape e0 t0 s0 η0
  obtain ⟨x', y', p, hk0, r1, r2, r3, -⟩ := plane_entry_6m5s.correct h₂ h₃
    ⟨x, y, hP, one_ne_zero, by ring, by ring, by ring⟩ ε0 rfl o2 o3 o4
  obtain ⟨ue, ut, us⟩ := plane_scale h₂ h₃ h ⟨x', y', p, hk0, r1, r2, r3⟩
  obtain ⟨-, a1, a2, -, a3, -⟩ := plane_entry_division hP.eqn ε0
  obtain ⟨b1, -, b2, b3, -⟩ := plane_step_division hP.eqn ε0 ε1
  change s0 = ψ 3 ^ 3 at a1; change t0 = ψ 4 ^ 2 at a2; change e0 + t0 = ψ 5 at a3
  change s1 = ψ 6 ^ 3 at b1; change ψ 4 * f1 = ψ 8 at b2; change e1 + t1 = ψ 10 at b3
  clear_value ψ
  obtain ⟨_, _, -, hk, -⟩ := h
  obtain ⟨c, hc⟩ : ∃ c, k = c * (η0 * D) := ⟨k / (η0 * D), (div_mul_cancel₀ k hk0).symm⟩
  obtain rfl : e = c * e0 := mul_right_cancel₀ hk0 (by rw [ue, hc]; ring)
  obtain rfl : t = c * t0 := mul_right_cancel₀ hk0 (by rw [ut, hc]; ring)
  obtain rfl : s = c * s0 := mul_right_cancel₀ hk0 (by rw [us, hc]; ring)
  refine plane_dbl_4m4s.lines ε fun G u tt ee H g1 g2 g3 g4 g5 g6 g7 g8 _ g9 =>
    plane_dbl_4m4s.lines ε1 fun G' u' tt' ee' H' j1 j2 j3 j4 j5 j6 j7 j8 _ j9 => ?_
  refine ⟨c, fun h0 => hk (by rw [hc, h0, zero_mul]), by rw [a1], by rw [a2], by rw [← a3]; ring, ?_, g6, ?_, ?_⟩
  · rw [← b1]; subst g1 g4 j1 j4; rw [g8, j8]; ring
  · rw [← b2]; subst g1 g2 j1 j2; rw [g5, j5]; ring
  · rw [← b3]; subst g1 g2 g3 g4 j1 j2 j3 j4; rw [g9, j9, g7, j7, g8, j8, g5, j5]; ring

/-- The state `[e, t, s, eta]` of the slope plane; the scale `k` exists and is not computed. -/
def Plane (P : Pt a b) (v : List F) : Prop :=
  ∃ e t s eta k, v = [e, t, s, eta] ∧ Rep.planeEta P e t s eta k

/-- One step on the slope plane. -/
def planeStep (v : List F) : List F := (plane_dbl_4m4s.prog.eval v).take 4

/-- STATUS: `n` steps on the slope plane multiply by `2 ^ n` unless a point of order 6 or 8 is
met on the way. -/
theorem Plane.run (h₂ : (2 : F) ≠ 0) (h₃ : (3 : F) ≠ 0) {P : Pt a b} {v : List F} (h : Plane P v)
    (n : ℕ) (hn : ∀ i < n, (6 : ℤ) • (2 : ℤ) ^ i • P ≠ 0 ∧ (8 : ℤ) • (2 : ℤ) ^ i • P ≠ 0) :
    Plane ((2 : ℤ) ^ n • P) (planeStep^[n] v) := by
  refine iterate_rep (ok := fun Q => (6 : ℤ) • Q ≠ 0 ∧ (8 : ℤ) • Q ≠ 0) ?_ n h hn
  rintro Q _ ⟨e, t, s, eta, k, rfl, hQ⟩ ⟨h6, h8⟩
  obtain ⟨e', t', s', eta', f, ε⟩ := plane_dbl_4m4s.shape e t s eta
  exact ⟨e', t', s', eta', _, by rw [planeStep, ε]; rfl,
    plane_dbl_4m4s.correct h₂ h₃ hQ ε rfl h6 h8⟩

/-- STATUS: For a point whose order is a prime above 3 no run on the slope plane is exceptional. -/
theorem Plane.run_of_prime (h₂ : (2 : F) ≠ 0) (h₃ : (3 : F) ≠ 0) {P : Pt a b} {v : List F}
    (h : Plane P v) (hp : (addOrderOf P).Prime) (h3 : 3 < addOrderOf P) (n : ℕ) :
    Plane ((2 : ℤ) ^ n • P) (planeStep^[n] v) := by
  have key : ∀ i j : ℕ, ((2 ^ i * 3 ^ j : ℕ) : ℤ) • P ≠ 0 := fun i j h0 => by
    rw [natCast_zsmul, ← addOrderOf_dvd_iff_nsmul_eq_zero] at h0
    rcases (Nat.Prime.dvd_mul hp).1 h0 with h | h
    · exact absurd (Nat.le_of_dvd two_pos (hp.dvd_of_dvd_pow h)) (by omega)
    · exact absurd (Nat.le_of_dvd three_pos (hp.dvd_of_dvd_pow h)) (by omega)
  refine h.run h₂ h₃ n fun i _ => ⟨?_, ?_⟩
  · convert key (i + 1) 1 using 1
    rw [smul_smul]; push_cast; ring_nf
  · convert key (i + 3) 0 using 1
    rw [smul_smul]; push_cast; ring_nf

/-- STATUS: From three successive states of a run on the slope plane, for `a = -3`, the table
program gives `P, 3 P, .., 15 P` over one denominator if no multiple of `P` up to 16 is zero. The
input `g` is any non-zero number, which becomes a factor of that denominator. -/
theorem plane_table_15 (h₂ : (2 : F) ≠ 0) (h₃ : (3 : F) ≠ 0) {P : Pt (-3 : F) b}
    {e₀ t₀ s₀ η₀ k e₁ t₁ s₁ η₁ f₀ e₂ t₂ s₂ η₂ f₁ g : F}
    {x1 y1 x3 y3 x5 y5 x7 y7 x9 y9 x11 y11 x13 y13 x15 y15 z : F}
    (h : Rep.planeEta P e₀ t₀ s₀ η₀ k)
    (ε₁ : plane_dbl_4m4s.prog.eval [e₀, t₀, s₀, η₀] = [e₁, t₁, s₁, η₁, f₀])
    (ε₂ : plane_dbl_4m4s.prog.eval [e₁, t₁, s₁, η₁] = [e₂, t₂, s₂, η₂, f₁]) (hg : g ≠ 0)
    (ε : plane_odd_multiples_15.prog.eval [e₀, t₀, s₀, e₁, t₁, s₁, e₂, t₂, s₂, η₂, g] =
      [x1, y1, x3, y3, x5, y5, x7, y7, x9, y9, x11, y11, x13, y13, x15, y15, z])
    (hP : ∀ m : ℤ, 0 < m → m ≤ 16 → m • P ≠ 0) :
    Rep.jac P x1 y1 z ∧ Rep.jac ((3 : ℤ) • P) x3 y3 z ∧ Rep.jac ((5 : ℤ) • P) x5 y5 z ∧
      Rep.jac ((7 : ℤ) • P) x7 y7 z ∧ Rep.jac ((9 : ℤ) • P) x9 y9 z ∧
      Rep.jac ((11 : ℤ) • P) x11 y11 z ∧ Rep.jac ((13 : ℤ) • P) x13 y13 z ∧
      Rep.jac ((15 : ℤ) • P) x15 y15 z := by
  have ne : ∀ (m : ℤ) {A B : Pt (-3 : F) b}, A - B = m • P → 0 < m → m ≤ 16 → A ≠ B :=
    fun m A B e h0 h1 hAB => hP m h0 h1 (by rw [← e, hAB, sub_self])
  have h1 := plane_dbl_4m4s.correct h₂ h₃ h ε₁ rfl (hP 6 (by omega) (by omega))
    (hP 8 (by omega) (by omega))
  have h2 := plane_dbl_4m4s.correct h₂ h₃ h1 ε₂ rfl
    (ne 12 (by module) (by omega) (by omega)) (ne 16 (by module) (by omega) (by omega))
  have hf₀ : f₀ = s₀ * e₀ - (e₀ + t₀) ^ 2 :=
    plane_dbl_4m4s.lines ε₁ fun _ _ _ _ _ c1 c2 _ _ c5 _ _ _ _ _ => by rw [c5, c1, c2]
  have hf₁ : f₁ = s₁ * e₁ - (e₁ + t₁) ^ 2 :=
    plane_dbl_4m4s.lines ε₂ fun _ _ _ _ _ c1 c2 _ _ c5 _ _ _ _ _ => by rw [c5, c1, c2]
  obtain ⟨x, y, hxy, hk, c1, c2, c3, -⟩ := h
  obtain ⟨r1, r3, r5, r7, r9, r11, r13, r15⟩ := plane_odd_multiples_15.correct h₂ h₃
    ⟨x, y, hxy, hk, c1, c2, c3⟩ h2 hg (by rw [hf₀, hf₁]) ε
    (ne 3 (by module) (by omega) (by omega)) (ne 5 (by module) (by omega) (by omega))
    (ne 1 (by module) (by omega) (by omega)) (ne 7 (by module) (by omega) (by omega))
    (ne 11 (by module) (by omega) (by omega)) (ne 13 (by module) (by omega) (by omega))
    (ne 9 (by module) (by omega) (by omega)) (ne 15 (by module) (by omega) (by omega))
  refine ⟨r1, r3, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · convert r5 using 1; module
  · convert r7 using 1; module
  · convert r9 using 1; module
  · convert r11 using 1; module
  · convert r13 using 1; module
  · convert r15 using 1; module

/-- The hypotheses can be met: on `y² = x³ - 4107 x + 106630` over `ℚ` the point `(191, 2508)` has
the state `(e, t, s) = 33² · (1, 4, 33)` with scale `33²` and `eta = 33`. -/
example : ∃ P : Pt (-4107 : ℚ) 106630, Plane P [33 ^ 2, 4 * 33 ^ 2, 33 ^ 3, 33] := by
  have h : (short (-4107 : ℚ) 106630).Nonsingular 191 2508 := by
    rw [WeierstrassCurve.Affine.nonsingular_iff, short_equation_iff]
    refine ⟨by norm_num, .inr ?_⟩
    simp only [short]; norm_num
  exact ⟨_, _, _, _, _, 33 ^ 2, rfl, 191, 2508, ⟨h, rfl⟩, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num⟩

end NistP.Formulas
