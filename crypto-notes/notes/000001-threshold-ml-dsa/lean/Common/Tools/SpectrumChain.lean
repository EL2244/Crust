import Common.Tools.SpectrumGrid
/-! # The chance that no short integer element lies above the root of the energies

A list of targets, each flatter than the one before. The first serves unless one of its coefficients is long, then the second, and so
on. A certificate bounds the chance that the first fails, that one has a long coefficient and the next fails, and that the last has a
long coefficient. -/
namespace Common.Spectrum
open Finset Real Function
open scoped ENNReal
set_option linter.constructorNameAsVariable false

/-- The weights of the statistic, the terms of the generating function, the unit `U`, the bound `b₀` on the element, the level `q`
for the energies themselves, and the floor of the element. -/
structure Job where (w A a b μ U b₀ q floor : ℚ)
/-- A target and the tilt, centre, deviation, weight of the slope and level of its exponent. -/
structure Shape where (s t c d β level : ℚ)
/-- A target with the certificate for the event that the one before has a long coefficient and this one fails. -/
structure Link where (S : Shape) (K : Cut)

/-- The integer element `z` is short and lies above `U √g` and the floor, and the statistic of its square is at most `b₀²`. -/
def Job.Covers (J : Job) (g : Fin 128 → ℝ) (z : Fin 128 → ℤ) : Prop := (∀ t, t ≠ 0 → |z t| ≤ 364) ∧
  (∀ j, J.U * √(g j) ≤ vals (fun t => z t) j ∧ J.floor ≤ vals (fun t => z t) j) ∧
  stat J.w J.A (fun j => vals (fun t => z t) j ^ 2) ≤ J.b₀ ^ 2
/-- `z` rounds the lifted target of `S`. -/
def Shape.Rounds (S : Shape) (J : Job) (g : Fin 128 → ℝ) (z : Fin 128 → ℤ) : Prop :=
  Spectrum.Rounds S.β J.U (fun j => target S.s (g j) + 25.3 / J.U) (fun j => slope (J.w : ℝ) J.A S.c S.d (target S.s (g j) + 25.3 / J.U)) z
/-- A coefficient of the target is long. -/
def Job.Long (J : Job) (σ : ℚ) (g : Fin 128 → ℝ) : Prop := ∃ t, t ≠ 0 ∧ 364 < |J.U * coef (fun j => target σ (g j)) t|

namespace Shape
variable (S : Shape) (J : Job)
noncomputable def expo (g : ℝ) : ℝ := S.t * (quart (J.w : ℝ) J.A S.c S.d (target S.s g + 25.3 / J.U) +
  S.β * slope (J.w : ℝ) J.A S.c S.d (target S.s g + 25.3 / J.U) ^ 2 - S.level)
def line : Line := fun r₀ r₁ =>
  forceQ (J.A / (2 * S.d)) fun k => forceQ (if r₁ ≤ S.s then S.s else max S.s ((r₀ + r₁) / 2)) fun s' =>
  forceQ (tangent s' (r₀ ^ 2) + 25.3 / J.U) fun l => forceQ (tangent s' (r₁ ^ 2) + 25.3 / J.U) fun r =>
  forceQ (if r₁ ≤ S.s then l else r₀ + 25.3 / J.U) fun lo =>
  forceQ ((r - l) ^ 2 / 4 * max 0 (k * (2 * S.c - 6 * l ^ 2) - J.w) +
    S.β * (r ^ 2 * max ((2 * J.w + 4 * k * (lo ^ 2 - S.c)) ^ 2) ((2 * J.w + 4 * k * (r ^ 2 - S.c)) ^ 2)) - S.level) fun e =>
  (decide (r₁ ≤ S.s ∨ 0 ≤ J.w + 2 * k * (lo ^ 2 - S.c)), S.t * (quart J.w J.A S.c S.d l + e), S.t * (quart J.w J.A S.c S.d r + e))
def bend (R : ℚ) : ℚ := J.w + J.A / (2 * S.d) * (6 * (R + 25.3 / J.U + 255 / J.U) ^ 2 - 2 * S.c)
def ok (R : ℚ) : Bool := decide (0 < S.s ∧ 0 < S.t ∧ 0 < S.d ∧ 0 < S.β ∧ S.s ≤ R ∧ J.floor ≤ J.U * S.s / 2 ∧ 0 ≤ S.bend J R ∧
  J.U ^ 2 * (S.level + 1.87 / (4 * S.β * J.U ^ 2) + 255 * S.bend J R / J.U ^ 2) ≤ J.b₀ ^ 2)

variable {S J}
theorem quart_cast (w A c d y : ℚ) : ((quart w A c d y : ℚ) : ℝ) = quart (w : ℝ) A c d y := by simp [quart]

theorem chord {w k c l r lo y x u : ℝ} (k0 : 0 ≤ k) (l0 : 0 ≤ l) (lr : l ≤ r) (u0 : 0 ≤ u) (u1 : u ≤ 1) (hx : x = (1 - u) * l + u * r)
    (lo0 : 0 ≤ lo) (hy : lo ≤ y) (yx : y ≤ x) (mono : y = x ∨ 0 ≤ w + 2 * k * (lo ^ 2 - c)) :
    w * y ^ 2 + k * (y ^ 2 - c) ^ 2 ≤ (1 - u) * (w * l ^ 2 + k * (l ^ 2 - c) ^ 2) + u * (w * r ^ 2 + k * (r ^ 2 - c) ^ 2) +
      (r - l) ^ 2 / 4 * max 0 (k * (2 * c - 6 * l ^ 2) - w) ∧
    (y * (2 * w + 4 * k * (y ^ 2 - c))) ^ 2 ≤ r ^ 2 * max ((2 * w + 4 * k * (lo ^ 2 - c)) ^ 2) ((2 * w + 4 * k * (r ^ 2 - c)) ^ 2) := by
  have lx : l ≤ x := by nlinarith
  have xr : x ≤ r := by nlinarith
  have y0 : 0 ≤ y := lo0.trans hy
  constructor
  · have h1 : w * y ^ 2 + k * (y ^ 2 - c) ^ 2 ≤ w * x ^ 2 + k * (x ^ 2 - c) ^ 2 := by
      rcases mono with rfl | m
      · exact le_rfl
      · have a1 : y ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ y0 yx 2
        have a2 : lo ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ lo0 hy 2
        have a3 : 0 ≤ w + k * (x ^ 2 + y ^ 2 - 2 * c) := by nlinarith [mul_le_mul_of_nonneg_left (add_le_add (a2.trans a1) a2) k0]
        nlinarith [mul_nonneg (sub_nonneg.2 a1) a3]
    have e : (1 - u) * (w * l ^ 2 + k * (l ^ 2 - c) ^ 2) + u * (w * r ^ 2 + k * (r ^ 2 - c) ^ 2) - (w * x ^ 2 + k * (x ^ 2 - c) ^ 2) =
        u * (1 - u) * (r - l) ^ 2 * (w + k * (l ^ 2 + x ^ 2 + r ^ 2 + l * x + x * r + l * r - 2 * c)) := by rw [hx]; ring
    have a4 : 6 * l ^ 2 ≤ l ^ 2 + x ^ 2 + r ^ 2 + l * x + x * r + l * r := by nlinarith [mul_le_mul lx lr l0 (l0.trans lx)]
    have a5 : -max 0 (k * (2 * c - 6 * l ^ 2) - w) ≤ w + k * (l ^ 2 + x ^ 2 + r ^ 2 + l * x + x * r + l * r - 2 * c) := by
      nlinarith [le_max_right 0 (k * (2 * c - 6 * l ^ 2) - w), mul_le_mul_of_nonneg_left a4 k0]
    have a6 : 0 ≤ u * (1 - u) * (r - l) ^ 2 := mul_nonneg (mul_nonneg u0 (by linarith)) (sq_nonneg _)
    have a7 : u * (1 - u) * (r - l) ^ 2 ≤ (r - l) ^ 2 / 4 := by nlinarith [mul_nonneg (sq_nonneg (u - 1 / 2)) (sq_nonneg (r - l))]
    have a8 := mul_le_mul_of_nonneg_left a5 a6
    have a9 := mul_le_mul_of_nonneg_right a7 (le_max_left 0 (k * (2 * c - 6 * l ^ 2) - w))
    linarith
  · have a1 : y ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ y0 (yx.trans xr) 2
    have a2 : lo ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ lo0 hy 2
    rw [mul_pow]
    refine mul_le_mul a1 ?_ (sq_nonneg _) (sq_nonneg _)
    have b1 : 2 * w + 4 * k * (lo ^ 2 - c) ≤ 2 * w + 4 * k * (y ^ 2 - c) := by nlinarith [mul_le_mul_of_nonneg_left a2 k0]
    have b2 : 2 * w + 4 * k * (y ^ 2 - c) ≤ 2 * w + 4 * k * (r ^ 2 - c) := by nlinarith [mul_le_mul_of_nonneg_left a1 k0]
    rcases le_total 0 (2 * w + 4 * k * (y ^ 2 - c)) with h | h
    · exact le_max_of_le_right (pow_le_pow_left₀ h b2 2)
    · exact le_max_of_le_left (by nlinarith)

theorem line_above {R : ℚ} (hA : 0 ≤ J.A) (hU : 0 < J.U) (h : S.ok J R = true) : (S.line J).Above (S.expo J) := by
  obtain ⟨s0, t0, d0, β0, -⟩ := of_decide_eq_true h
  intro r₀ r₁ h0 h1 k u u0 u1
  simp only [line, forceQ_eq, decide_eq_true_eq] at k ⊢
  set s' : ℚ := if r₁ ≤ S.s then S.s else max S.s ((r₀ + r₁) / 2) with hs'
  have ss : S.s ≤ s' := by rw [hs']; split_ifs; exacts [le_rfl, le_max_left _ _]
  have s0' : (0 : ℝ) < S.s := by exact_mod_cast s0
  have ss' : (S.s : ℝ) ≤ s' := by exact_mod_cast ss
  have a0 : (0 : ℝ) ≤ r₀ := by exact_mod_cast h0
  have a1 : (r₀ : ℝ) ≤ r₁ := by exact_mod_cast h1
  have sq : (r₀ : ℝ) ^ 2 ≤ r₁ ^ 2 := pow_le_pow_left₀ a0 a1 2
  have L0 : (0 : ℝ) ≤ 25.3 / J.U := div_nonneg (by norm_num) (by exact_mod_cast hU.le)
  have p' : (0 : ℝ) < s' := s0'.trans_le ss'
  set g : ℝ := (1 - u) * r₀ ^ 2 + u * r₁ ^ 2 with hg
  have g0 : (r₀ : ℝ) ^ 2 ≤ g := by nlinarith
  have g1 : g ≤ (r₁ : ℝ) ^ 2 := by nlinarith
  have gp : 0 ≤ g := (sq_nonneg _).trans g0
  have tm : ∀ {x y : ℝ}, x ≤ y → tangent (s' : ℝ) x ≤ tangent (s' : ℝ) y := fun h => by unfold tangent; gcongr
  have l0 : 0 ≤ tangent (s' : ℝ) (r₀ ^ 2) + 25.3 / J.U := by unfold tangent; positivity
  have key := @chord J.w (J.A / (2 * S.d)) S.c (tangent (s' : ℝ) (r₀ ^ 2) + 25.3 / J.U) (tangent (s' : ℝ) (r₁ ^ 2) + 25.3 / J.U)
    ((if r₁ ≤ S.s then tangent s' (r₀ ^ 2) + 25.3 / J.U else r₀ + 25.3 / J.U : ℚ) : ℝ) (target S.s g + 25.3 / J.U)
    (tangent (s' : ℝ) g + 25.3 / J.U) u (by have : (0 : ℝ) ≤ J.A := by exact_mod_cast hA
                                            have : (0 : ℝ) < S.d := by exact_mod_cast d0
                                            positivity) l0 (by linarith [tm sq]) u0 u1 (by rw [hg, tangent_mean]; ring)
    (by split_ifs <;> push_cast [tangent_cast] <;> norm_num at l0 L0 ⊢ <;> linarith)
    (by
      split_ifs with e
      · have e' : (r₁ : ℝ) ≤ S.s := by exact_mod_cast e
        rw [target_of_le s0' (g1.trans (pow_le_pow_left₀ (a0.trans a1) e' 2))]
        have : s' = S.s := by rw [hs', if_pos e]
        push_cast [tangent_cast]
        rw [← this]; norm_num; exact tm g0
      · push_cast; norm_num
        exact (le_sqrt_of_sq_le g0).trans (sqrt_le_target s0' gp))
    (by linarith [target_le_tangent s0' ss' gp])
    (by
      by_cases e : r₁ ≤ S.s
      · have e' : (r₁ : ℝ) ≤ S.s := by exact_mod_cast e
        left
        rw [target_of_le s0' (g1.trans (pow_le_pow_left₀ (a0.trans a1) e' 2)), hs', if_pos e]
      · right; exact_mod_cast k.resolve_left e)
  have t0' : (0 : ℝ) ≤ S.t := by exact_mod_cast t0.le
  have b := mul_le_mul_of_nonneg_left key.2 (show (0 : ℝ) ≤ S.β by exact_mod_cast β0.le)
  have c253 : ((25.3 : ℚ) : ℝ) = 25.3 := by norm_num
  simp only [Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_div, Rat.cast_pow, Rat.cast_max, Rat.cast_ofNat, Rat.cast_zero,
    quart_cast, tangent_cast, c253]
  rw [mul_left_comm, mul_left_comm u, ← mul_add, expo]
  refine mul_le_mul_of_nonneg_left ?_ t0'
  unfold quart slope
  linarith [key.1]

theorem covered {R : ℚ} (hA : 0 ≤ J.A) (hU : 0 < J.U) (h : S.ok J R = true) {g : Fin 128 → ℝ} (g0 : ∀ j, 0 ≤ g j)
    (g1 : ∀ j, g j ≤ (R : ℝ) ^ 2) (low : ∑ j, S.expo J (g j) ≤ 0) (short : ¬ J.Long S.s g) {z : Fin 128 → ℤ} (hz : S.Rounds J g z) :
    J.Covers g z := by
  obtain ⟨s0, t0, d0, β0, sR, fl, M0, fin⟩ := of_decide_eq_true h
  have s0' : (0 : ℝ) < S.s := by exact_mod_cast s0
  have sR' : (S.s : ℝ) ≤ R := by exact_mod_cast sR
  have U0 : (0 : ℝ) < J.U := by exact_mod_cast hU
  have c253 : ((25.3 : ℚ) : ℝ) = 25.3 := by norm_num
  have c187 : ((1.87 : ℚ) : ℝ) = 1.87 := by norm_num
  obtain ⟨z1, z2, z3⟩ := Rounds.above (w := J.w) (A := J.A) (c := S.c) (d := S.d) (β := S.β) (U := J.U) (Y := R + 25.3 / J.U)
    (M := S.bend J R) (by exact_mod_cast hA) (by exact_mod_cast d0) (by exact_mod_cast β0) U0 (fun j => target S.s (g j))
    (fun j => (sqrt_nonneg _).trans (sqrt_le_target s0' (g0 j)))
    (fun j => add_le_add ((target_le_tangent s0' sR' (g0 j)).trans (by
      have p : (0 : ℝ) < R := s0'.trans_le sR'
      have : g j / R ≤ R := by rw [div_le_iff₀ p, ← sq]; exact g1 j
      unfold tangent; linarith)) le_rfl) (by exact_mod_cast M0) (le_of_eq (by simp [bend, c253]))
    (fun t ht => not_lt.1 fun e => short ⟨t, ht, e⟩) hz
  refine ⟨z1, fun j => ⟨(mul_le_mul_of_nonneg_left (sqrt_le_target s0' (g0 j)) U0.le).trans (z2 j), le_trans ?_ (z2 j)⟩, z3.trans ?_⟩
  · have : (J.floor : ℝ) ≤ J.U * S.s / 2 := by exact_mod_cast fl
    nlinarith [mul_le_mul_of_nonneg_left (half_le_target s0' (g0 j)) U0.le]
  · have fin' : (J.U : ℝ) ^ 2 * (S.level + 1.87 / (4 * S.β * J.U ^ 2) + 255 * S.bend J R / J.U ^ 2) ≤ J.b₀ ^ 2 := by
      rw [← c187]; exact_mod_cast fin
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)) fin'
    simp only [expo, ← mul_sum, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at low
    have := nonpos_of_mul_nonpos_right low (show (0 : ℝ) < S.t by exact_mod_cast t0)
    push_cast at this
    linarith
end Shape

/-- The quadratic exponent for the energies themselves. -/
def Job.own {R : Type} [Field R] (J : Job) (t c d : ℚ) (g : R) : R := t * (J.w * g + J.A / (2 * d) * ((g - c) ^ 2 + d ^ 2) - J.q)
def Job.ownLine (J : Job) (t c d : ℚ) : Line := fun r₀ r₁ => (true, J.own t c d (r₀ ^ 2), J.own t c d (r₁ ^ 2))
theorem Job.ownLine_above {J : Job} {t c d : ℚ} (hA : 0 ≤ J.A) (t0 : 0 ≤ t) (d0 : 0 < d) : (J.ownLine t c d).Above (J.own t c d) := by
  intro r₀ r₁ _ _ _ u u0 u1
  have : (0 : ℝ) ≤ t * (J.A / (2 * d) * (u * (1 - u) * (r₀ ^ 2 - r₁ ^ 2) ^ 2)) := by
    have : (0 : ℝ) ≤ J.A := by exact_mod_cast hA
    have : (0 : ℝ) < d := by exact_mod_cast d0
    have : (0 : ℝ) ≤ t := by exact_mod_cast t0
    have : 0 ≤ 1 - u := by linarith
    positivity
  simp only [ownLine, own]; push_cast
  linarith

/-- The whole certificate: the grid for the first target and a coarser one for the rest, the first target with the quadratic for the
energies and their mixture, the links, the last cut, and one exponential past the grid. -/
structure Chain where (δ : ℚ) (n : ℕ) (δ' : ℚ) (n' : ℕ) (S : Shape) (t c d : ℚ) (h : Mix) (M : ℚ) (links : List Link) (last : Cut) (cap : ℚ × ℚ)

namespace Job
variable (J : Job)
def link (δ : ℚ) (n : ℕ) (σ : ℚ) (l : Link) : Bool := decide (σ ≤ l.K.σ) && l.S.ok J (n * δ) && l.K.check J.a J.b J.μ (128 * 364 / J.U) &&
  grid l.K.h₀ (l.S.line J) δ n && grid l.K.h₁ ((l.S.line J).add (gapLine σ l.K.σ l.K.η)) δ n
def close (δ : ℚ) (n : ℕ) (last : Cut) (σ : ℚ) : Bool := decide (σ ≤ last.σ ∧ last.h₀ = [(1, 0)]) &&
  last.check J.a J.b J.μ (128 * 364 / J.U) && grid last.h₁ (gapLine σ last.σ last.η) δ n
def Later (δ : ℚ) (n : ℕ) (last : Cut) : ℚ → List Link → Prop
  | σ, [] => J.close δ n last σ = true
  | σ, l :: ls => J.link δ n σ l = true ∧ Later δ n last l.S.s ls
def base (H : Chain) (f : Line) : Bool := decide (0 ≤ J.A ∧ 0 < J.U ∧ 0 ≤ J.w ∧ 0 < H.δ ∧ 0 < H.n ∧ 0 < H.δ' ∧ 0 < H.n' ∧ H.n' * H.δ' = H.n * H.δ ∧
    0 ≤ H.t ∧ 0 < H.d ∧ H.h.mass J.a J.b ≤ H.M ∧ 0 ≤ H.cap.2 ∧ 0 ≤ J.μ) && H.h.fits J.a J.b J.μ &&
  Mix.fits [H.cap] J.a J.b J.μ && cell [H.cap] ((H.n * H.δ) ^ 2) 0 ((H.n * H.δ) ^ 2) 0 &&
  grid H.h (f.sup (J.ownLine H.t H.c H.d)) H.δ H.n
def first (H : Chain) : Bool := H.S.ok J (H.n * H.δ) && J.base H (H.S.line J)
def total (H : Chain) : ℚ := H.M ^ 128 + 128 * Mix.mass [H.cap] J.a J.b * 1 ^ 127 + 254 * ((H.links.map fun l => l.K.ε).sum + H.last.ε)

variable {J} {X : Type} {P : PMF X} {s : X → Fin 128 → ℝ} {C : ℝ≥0∞} (h : Mgf P s J.a J.b J.μ C) (pos : ∀ x ∈ P.support, ∀ j, 0 ≤ s x j)
  (hA : 0 ≤ J.A) (hU : 0 < J.U)
include h pos hU in
theorem long_le {K : Cut} (hc : K.check J.a J.b J.μ (128 * 364 / J.U) = true) {hi : ℝ} {τ G : ℝ → ℝ}
    (hτ : ∀ g, 0 ≤ g → τ g ≤ tangent (K.σ : ℝ) g)
    (h0 : ∀ g, 0 ≤ g → g ≤ hi → exp (G g) ≤ K.h₀.at g)
    (h1 : ∀ g, 0 ≤ g → g ≤ hi → exp (G g + K.η * (tangent (K.σ : ℝ) g - τ g)) ≤ K.h₁.at g) :
    mean P (fun x => ind ((∀ j, s x j ≤ hi) ∧ 0 ≤ ∑ j, G (s x j) ∧
      ∃ t, t ≠ 0 ∧ 364 < |J.U * coef (fun j => τ (s x j)) t|)) ≤ C * (254 * .ofReal K.ε) := by
  have U0 : (0 : ℝ) < J.U := by exact_mod_cast hU
  have one := fun w a b c d e => Cut.sound h hc hτ pos h0 h1 w a b c d e
  let E : Fin 128 × Bool → X → Prop := fun i x => (∀ j, s x j ≤ hi) ∧ 0 ≤ ∑ j, G (s x j) ∧
    ((128 * 364 / J.U : ℚ) : ℝ) ≤ ∑ j, (if i.2 then cs i.1 j else -cs i.1 j) * τ (s x j)
  refine (mean_ind_mono P (E' := fun x => ∃ i ∈ (univ.erase 0) ×ˢ univ, E i x) ?_).trans ((mean_ind_exists_le _ P E).trans ?_)
  · rintro x - ⟨a, b, t, ht, e⟩
    have key : ∀ y : ℝ, 364 < J.U * (y / 128) → ((128 * 364 / J.U : ℚ) : ℝ) ≤ y := fun y hy => by
      push_cast; rw [div_le_iff₀ U0]; linarith
    rcases lt_abs.1 e with e | e
    · exact ⟨(t, true), by simp [ht], a, b, key _ (by simpa only [coef, mul_comm (τ _), if_true] using e)⟩
    · refine ⟨(t, false), by simp [ht], a, b, key _ ?_⟩
      simp only [coef, mul_comm (τ _)] at e
      simp only [Bool.false_eq_true, if_false, neg_mul, sum_neg_distrib]
      linarith
  · refine (sum_le_card_nsmul _ _ (C * .ofReal K.ε) ?_).trans (le_of_eq ?_)
    · intro i hi
      rw [mem_product, mem_erase] at hi
      have ht : i.1 ≠ 0 := hi.1.1
      clear hi
      obtain ⟨t, b⟩ := i
      cases b
      · exact one (fun j => -cs t j) (by rw [sum_neg_distrib, (sum_cs ht).1, neg_zero]) (by simp only [neg_sq, (sum_cs ht).2])
          (by simp only [Odd.neg_pow (by decide : Odd 3), sum_neg_distrib, (sum_cs_pow ht).1, neg_zero])
          (by simpa only [Even.neg_pow (by decide : Even 4)] using (sum_cs_pow ht).2) fun j => by rw [abs_neg]; exact abs_cs_le t j
      · exact one (cs t) (sum_cs ht).1 (sum_cs ht).2 (sum_cs_pow ht).1 (sum_cs_pow ht).2 (abs_cs_le t)
    · rw [card_product, card_erase_of_mem (mem_univ _), card_univ, card_univ, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul,
        mul_left_comm]
      norm_num

include h pos hA hU in
theorem later_sound {δ : ℚ} {n : ℕ} (hδ : 0 < δ) (hn : 0 < n) (last : Cut) {E : X → Prop} : ∀ (ls : List Link) (σ : ℚ), 0 < σ →
    J.Later δ n last σ ls → (∀ l ∈ ls, ∀ x, (∀ z, l.S.Rounds J (s x) z → J.Covers (s x) z) → E x) →
    mean P (fun x => ind ((∀ j, s x j ≤ (n * δ : ℚ) ^ 2) ∧ J.Long σ (s x) ∧ ¬ E x)) ≤
      C * (254 * .ofReal ((ls.map fun l => l.K.ε).sum + last.ε : ℚ)) ∧ 0 ≤ (ls.map fun l => l.K.ε).sum + last.ε
  | [], σ, s0, hc, _ => by
    simp only [Later, close, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨hσ, e⟩, k⟩, g⟩ := hc
    have ε0 : 0 < last.ε := (of_decide_eq_true (Bool.and_eq_true_iff.1 k).1).2.2.2.1
    refine ⟨le_trans (mean_ind_mono P fun x _ e => ⟨e.1, by simp, e.2.1⟩) ((long_le h pos hU k (G := fun _ => 0)
      (fun _ => target_le_tangent (by exact_mod_cast s0) (by exact_mod_cast hσ))
      (fun g _ _ => by simp [e, Mix.at]) fun y a b => ?_).trans_eq (by simp)), by simpa using ε0.le⟩
    simpa using grid_sound (gapLine_above σ last.σ last.η) hδ hn g a b
  | l :: ls, σ, s0, hc, hE => by
    simp only [Later, link, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨⟨⟨hσ, ok⟩, k⟩, g0⟩, g1⟩, rest⟩ := hc
    obtain ⟨ih, b0⟩ := later_sound hδ hn last ls l.S.s (of_decide_eq_true ok).1 rest fun l hl => hE l (List.mem_cons_of_mem _ hl)
    have ε0 : 0 < l.K.ε := (of_decide_eq_true (Bool.and_eq_true_iff.1 k).1).2.2.2.1
    have ab := Shape.line_above hA hU ok
    have one := long_le h pos hU k (fun _ => target_le_tangent (s := σ) (by exact_mod_cast s0) (by exact_mod_cast hσ)) (fun y a b => grid_sound ab hδ hn g0 a b)
      fun y a b => grid_sound (ab.add (gapLine_above σ l.K.σ l.K.η)) hδ hn g1 a b
    rw [List.map_cons, List.sum_cons, add_assoc]
    refine ⟨?_, by positivity⟩
    rw [Rat.cast_add, ENNReal.ofReal_add (by exact_mod_cast ε0.le) (by exact_mod_cast b0), mul_add, mul_add]
    refine le_trans ((mean_ind_mono P ?_).trans (mean_ind_or_le P _ _)) (add_le_add one ih)
    rintro x hx ⟨a, b, c⟩
    by_cases e : 0 ≤ ∑ j, l.S.expo J (s x j)
    · exact .inl ⟨a, e, b⟩
    · exact .inr ⟨a, by_contra fun e' => c (hE l List.mem_cons_self x fun z =>
        Shape.covered hA hU ok (pos x hx) a (not_le.1 e).le e'), c⟩

include h pos in
theorem base_sound {H : Chain} {f : Line} {F : ℝ → ℝ} (ab : f.Above F) (h1 : J.base H f = true) {L E : X → Prop}
    (k3 : mean P (fun x => ind ((∀ j, s x j ≤ (H.n * H.δ : ℚ) ^ 2) ∧ L x ∧ ¬ E x)) ≤
      C * (254 * .ofReal ((H.links.map fun l => l.K.ε).sum + H.last.ε : ℚ))) (b0 : 0 ≤ (H.links.map fun l => l.K.ε).sum + H.last.ε)
    (hE : ∀ x ∈ P.support, (∀ j, s x j ≤ (H.n * H.δ : ℚ) ^ 2) → ∑ j, F (s x j) ≤ 0 → ¬ L x → E x) :
    mean P (fun x => ind ¬ (stat J.w J.A (s x) ≤ J.q ∧ E x)) ≤ C * .ofReal (J.total H) := by
  simp only [base, Bool.and_eq_true, decide_eq_true_eq] at h1
  obtain ⟨⟨⟨⟨⟨hA, -, -, δ0, n0, -, -, -, t0, d0, hM, l0, μ0⟩, fit⟩, fit'⟩, c⟩, g⟩ := h1
  have m0 := Mix.mass_nonneg fit
  have m0' : (0 : ℚ) ≤ Mix.mass [H.cap] J.a J.b := by exact_mod_cast Mix.mass_nonneg fit'
  have hM : (H.h.mass J.a J.b : ℝ) ≤ H.M := by exact_mod_cast hM
  have k1 := (h.mixes (fun _ => H.h) fun _ => fit).trans (mul_le_mul_right (ENNReal.ofReal_le_ofReal
    (show _ ≤ (H.M : ℝ) ^ 128 by rw [prod_const, card_univ, Fintype.card_fin]; exact pow_le_pow_left₀ m0 hM _)) C)
  have k2 := h.one_apart (all := [(1, 0)]) (top := [H.cap]) (M := 1) (by simp [Mix.fits, μ0]) fit' (by simp [Mix.mass]) le_rfl
    (E := fun x => ∃ i, ((H.n * H.δ : ℚ) : ℝ) ^ 2 ≤ s x i) (by
      rintro x - ⟨i, hi⟩
      refine ⟨i, ?_⟩
      have c := cell_sound c le_rfl zero_le_one
      have c0 := (Mix.fits_at fit' ⟨0, Nat.one_pos⟩).1
      simp only [apply_update (fun j (m : Mix) => m.at (s x j))]
      rw [prod_update_of_mem (mem_univ i), prod_eq_one (by simp [Mix.at]), mul_one]
      simp [Mix.at] at c c0 hi ⊢
      have c0 : (0 : ℝ) ≤ H.cap.1 := by exact_mod_cast c0
      have l0 : (0 : ℝ) ≤ H.cap.2 := by exact_mod_cast l0
      exact c.trans (by gcongr))
  have under := fun y a b => grid_sound (ab.sup (ownLine_above hA t0 d0)) δ0 n0 g (g := y) a b
  rw [total, Rat.cast_add, Rat.cast_add, Rat.cast_pow, Rat.cast_mul 254, ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by norm_num), mul_add, mul_add,
    show ENNReal.ofReal ((254 : ℚ) : ℝ) = 254 by simp]
  refine le_trans ?_ (add_le_add (add_le_add k1 k2) k3)
  rw [← mean_add, ← mean_add]
  refine mean_mono _ fun x hx => ?_
  by_cases bad : stat J.w J.A (s x) ≤ J.q ∧ E x
  · rw [ind_neg (not_not.2 bad)]; exact zero_le
  rw [ind_pos bad]
  by_cases below : ∀ j, s x j ≤ ((H.n * H.δ : ℚ) : ℝ) ^ 2
  swap
  · obtain ⟨j, hj⟩ := not_forall.1 below
    exact le_add_right (le_add_left (ind_pos ⟨j, (not_le.1 hj).le⟩).ge)
  have big : ∀ G : ℝ → ℝ, (∀ y, G y ≤ max (F y) (J.own H.t H.c H.d y)) → 0 ≤ ∑ j, G (s x j) →
      1 ≤ ENNReal.ofReal (∏ j, H.h.at (s x j)) := fun G hG e => ENNReal.one_le_ofReal.2
    (((one_le_exp e).trans_eq (exp_sum _ _)).trans (prod_le_prod₀ (fun _ _ => (exp_pos _).le) fun j _ =>
      (exp_le_exp.2 (hG _)).trans (under _ (pos x hx j) (below j))))
  by_cases e : stat J.w J.A (s x) ≤ J.q
  · by_cases e1 : 0 ≤ ∑ j, F (s x j)
    · exact le_add_right (le_add_right (big _ (fun _ => le_max_left _ _) e1))
    · have c' : ¬ E x := fun c' => bad ⟨e, c'⟩
      exact le_add_left (ind_pos ⟨below, by_contra fun e' => c' (hE x hx below (not_le.1 e1).le e'), c'⟩).ge
  · refine le_add_right (le_add_right (big _ (fun _ => le_max_right _ _) ?_))
    have := (not_le.1 e).trans_le (stat_le (c := H.c) (d := H.d) (by exact_mod_cast hA) (by exact_mod_cast d0) _)
    simp only [own, ← mul_sum, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_nonneg (by exact_mod_cast t0) (by push_cast; linarith)

include h pos in
/-- **The bound.** Let `E` hold if all roundings of one listed target cover the energies. A certificate that checks bounds the chance that
the energies pass their level or `E` fails. -/
theorem chain_sound {H : Chain} (h1 : J.first H = true) (h2 : J.Later H.δ' H.n' H.last H.S.s H.links) {E : X → Prop}
    (hE : ∀ S ∈ H.S :: H.links.map (·.S), ∀ x, (∀ z, S.Rounds J (s x) z → J.Covers (s x) z) → E x) :
    mean P (fun x => ind ¬ (stat J.w J.A (s x) ≤ J.q ∧ E x)) ≤ C * .ofReal (J.total H) := by
  obtain ⟨ok, h1⟩ := Bool.and_eq_true_iff.1 h1
  have h1' := h1
  simp only [base, Bool.and_eq_true, decide_eq_true_eq] at h1'
  obtain ⟨hA, hU, -, -, -, δ0', n0', same, -⟩ := h1'.1.1.1.1
  obtain ⟨k3, b0⟩ := later_sound h pos hA hU δ0' n0' H.last H.links H.S.s (of_decide_eq_true ok).1 h2
    fun l hl => hE _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hl))
  rw [same] at k3
  exact base_sound h pos (Shape.line_above hA hU ok) h1 k3 b0 fun x hx below low e =>
    hE _ List.mem_cons_self x fun z => Shape.covered hA hU ok (pos x hx) below low e
end Job
end Common.Spectrum
