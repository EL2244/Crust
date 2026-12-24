import NistP.Formulas.LowerBound.FourSquares
import NistP.Formulas.LowerBound.Sums

/-!
# The doubling of the slope plane needs six multiplications

The state `(e, t, s)` of the slope plane goes to `(t² F - F² - e³ s, F², e³ s)` with `F = s e - (e + t)²`
(`plane-dbl-4m4s` without its scale `eta`). In the model of `NistP.Formulas.LowerBound.Programs`, from free `e, t, s`, this
takes at least six multiplications in characteristic not 2. Seven are enough, and needed
(`PlaneProducts.isLeast_seven_plane`).

**The proof.** Look at the parts of degree at most four. A product that adds only a form of degree four (a *dead* one) is
of no use in a later factor, so the other products can go first, and the three targets need three dead ones. After two
products `q = l₁ l₂` and `w + q m + κ q²` (`w` a quadratic form, `m` a linear one) a dead one gives a multiple of `q` plus a multiple of `w²`. On the line `l₁ = 0`
the targets are then proportional, which happens for `e = 0` only, and `F² + t² F` is not a multiple of `e²`.

**Not covered.** Other scales, the value `eta`, one curve, programs that are only right at points, further inputs, sums of
products under one reduction, several doublings at once, division.
-/
namespace NistP.LowerBound

open MvPolynomial

variable {K : Type*} [Field K]

open FourSquares (planeF)

namespace PlaneSix

/-- The part of degree `d`. -/
noncomputable def part (d : ℕ) : A K →ₗ[K] A K where
  toFun f := (gr f).coeff d
  map_add' f g := by simp
  map_smul' c f := by simp [gr_smul, smul_eq_C_mul]

theorem part_apply (d : ℕ) (f : A K) : part d f = (gr f).coeff d := rfl

/-- The polynomials without parts of degree below four. -/
noncomputable def fromFour (K : Type*) [Field K] : Submodule K (A K) :=
  ⨅ d : Fin 4, LinearMap.ker (part d)

theorem mem_fromFour {f : A K} : f ∈ fromFour K ↔ ∀ d < 4, (gr f).coeff d = 0 := by
  simp only [fromFour, Submodule.mem_iInf, LinearMap.mem_ker]
  exact ⟨fun h d hd => h ⟨d, hd⟩, fun h d => h d d.2⟩

theorem mul_fromFour (u : A K) {y : A K} (hy : y ∈ fromFour K) :
    u * y ∈ fromFour K ∧ ∃ c : K, part 4 (u * y) = c • part 4 y := by
  obtain ⟨⟨c, hc⟩, -⟩ := gr_low u
  have z := mem_fromFour.1 hy
  refine ⟨mem_fromFour.2 fun d hd => ?_, c, ?_⟩
  · rw [map_mul, Polynomial.coeff_mul]
    exact Finset.sum_eq_zero fun p hp => by
      rw [z p.2 (by have := Finset.mem_antidiagonal.1 hp; omega), mul_zero]
  · change (gr (u * y)).coeff 4 = c • (gr y).coeff 4
    rw [map_mul, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp [Finset.sum_range_succ, z 0, z 1, z 2, z 3, hc, smul_eq_C_mul]

/-- The parts of degree four of the products of two members of `U`. -/
noncomputable def quartics (U : Submodule K (A K)) : Submodule K (A K) := (U * U).map (part 4)

/-- The dead products can go last. -/
theorem live_dead {V₀ W : Submodule K (A K)} (h1 : (1 : A K) ∈ V₀) (h₀ : ∀ u ∈ V₀, part 4 u = 0) {k : ℕ}
    (h : Reach V₀ k W) : ∃ (r d : ℕ) (U D : Submodule K (A K)), r + d = k ∧ Reach V₀ r U ∧ D.FG ∧
      Module.finrank K D ≤ d ∧ D ≤ quartics U ∧ (∀ u ∈ U, u ∈ fromFour K → part 4 u = 0) ∧
      ∀ y ∈ W, ∃ u ∈ U, y - u ∈ fromFour K ∧ part 4 (y - u) ∈ D := by
  induction h with
  | base => exact ⟨0, 0, V₀, ⊥, rfl, .base, Submodule.fg_bot, by simp, bot_le, fun u hu _ => h₀ u hu,
      fun y hy => ⟨y, hy, by simp, by simp⟩⟩
  | @step k V f g _ hf hg ih =>
    obtain ⟨r, d, U, D, rfl, hU, fg, hd, le, live, all⟩ := ih
    obtain ⟨u, hu, mu, du⟩ := all f hf
    obtain ⟨v, hv, mv, dv⟩ := all g hg
    obtain ⟨m₁, c₁, e₁⟩ := mul_fromFour g mu
    obtain ⟨m₂, c₂, e₂⟩ := mul_fromFour u mv
    have e : f * g - u * v = g * (f - u) + u * (g - v) := by ring
    have m : f * g - u * v ∈ fromFour K := e ▸ add_mem m₁ m₂
    have md : part 4 (f * g - u * v) ∈ D := by
      rw [e, map_add, e₁, e₂]; exact add_mem (D.smul_mem _ du) (D.smul_mem _ dv)
    by_cases dead : ∃ w ∈ U, u * v - w ∈ fromFour K
    · obtain ⟨w, hw, mw⟩ := dead
      have := Module.Finite.iff_fg.2 fg
      refine ⟨r, d + 1, U, D ⊔ Submodule.span K {part 4 (u * v - w)}, rfl, hU,
        fg.sup (Submodule.fg_span_singleton _), ?_, sup_le le ((Submodule.span_singleton_le_iff_mem _ _).2
          ⟨_, sub_mem (Submodule.mul_mem_mul hu hv) (by simpa using Submodule.mul_mem_mul hw (hU.base_le h1)), rfl⟩),
        live, fun y hy => ?_⟩
      · exact (Submodule.finrank_add_le_finrank_add_finrank _ _).trans
          (add_le_add hd ((finrank_span_le_card _).trans (by simp)))
      · obtain ⟨c, z, hz, rfl⟩ := mem_step.1 hy
        obtain ⟨z', hz', mz, dz⟩ := all z hz
        have e' : c • (f * g) + z - (c • w + z') = c • (f * g - u * v) + c • (u * v - w) + (z - z') := by
          simp only [smul_sub]; abel
        refine ⟨c • w + z', add_mem (U.smul_mem c hw) hz', ?_, ?_⟩ <;> rw [e']
        · exact add_mem (add_mem ((fromFour K).smul_mem c m) ((fromFour K).smul_mem c mw)) mz
        · rw [map_add, map_add, map_smul, map_smul]
          exact add_mem (add_mem (Submodule.smul_mem _ c (Submodule.mem_sup_left md))
            (Submodule.smul_mem _ c (new_mem _ _))) (Submodule.mem_sup_left dz)
    · refine ⟨r + 1, d, _, D, by omega, hU.step hu hv, fg, hd,
        le.trans (Submodule.map_mono (mul_le_mul' le_sup_left le_sup_left)), fun y hy my => ?_, fun y hy => ?_⟩
      · obtain ⟨c, z, hz, rfl⟩ := mem_step.1 hy
        by_cases hc : c = 0
        · rw [hc, zero_smul, zero_add] at my ⊢; exact live z hz my
        · refine absurd ⟨-(c⁻¹ • z), neg_mem (U.smul_mem _ hz), ?_⟩ dead
          have := (fromFour K).smul_mem c⁻¹ my
          rwa [smul_add, inv_smul_smul₀ hc, ← sub_neg_eq_add] at this
      · obtain ⟨c, z, hz, rfl⟩ := mem_step.1 hy
        obtain ⟨z', hz', mz, dz⟩ := all z hz
        have e' : c • (f * g) + z - (c • (u * v) + z') = c • (f * g - u * v) + (z - z') := by
          simp only [smul_sub]; abel
        refine ⟨c • (u * v) + z', mem_step.2 ⟨c, z', hz', rfl⟩, ?_, ?_⟩ <;> rw [e']
        · exact add_mem ((fromFour K).smul_mem c m) mz
        · rw [map_add, map_smul]; exact add_mem (D.smul_mem c md) dz

/-- For three independent forms of degree four: `k - 3` products after which they are parts of sums of products. -/
theorem quartics_of_three {W : Submodule K (A K)} {k : ℕ} (h : Reach (inputs K (Fin 3)) k W) {G : Fin 3 → A K}
    (hG : ∀ i, gr (G i) = Polynomial.C (G i) * Polynomial.X ^ 4) (hi : LinearIndependent K G) (hm : ∀ i, G i ∈ W) :
    ∃ r U, r + 3 ≤ k ∧ Reach (inputs K (Fin 3)) r U ∧ ∀ i, G i ∈ quartics U := by
  obtain ⟨r, d, U, D, rfl, hU, fg, hd, le, live, all⟩ := live_dead one_mem_inputs (h := h) fun u hu => by
    obtain ⟨c, l, -, e⟩ := gr_inputs hu
    rw [part_apply, e]
    simp [Polynomial.coeff_C, Polynomial.coeff_X]
  have mD : ∀ i, G i ∈ D := fun i => by
    obtain ⟨u, hu, m, md⟩ := all _ (hm i)
    have mG : G i ∈ fromFour K := mem_fromFour.2 fun d hd => by
      rw [hG, Polynomial.coeff_C_mul_X_pow, if_neg (by omega)]
    have e : part 4 (G i) = G i := by rw [part_apply, hG, Polynomial.coeff_C_mul_X_pow, if_pos rfl]
    rwa [map_sub, live u hu (by simpa using sub_mem mG m), sub_zero, e] at md
  have := Module.Finite.iff_fg.2 fg
  have hi' : LinearIndependent K fun i => (⟨G i, mD i⟩ : D) := LinearIndependent.of_comp D.subtype hi
  have := hi'.fintype_card_le_finrank
  rw [Fintype.card_fin] at this
  exact ⟨r, U, by omega, hU, fun i => le (mD i)⟩

theorem quartics_two {U : Submodule K (A K)} (h : Reach (inputs K (Fin 3)) 2 U) : ∃ l₁ l₂ w : A K, IsLin l₁ ∧ IsLin l₂ ∧
    ∀ G ∈ quartics U, ∃ (y : A K) (c : K), G = l₁ * l₂ * y + C c * w ^ 2 := by
  obtain ⟨S, hS⟩ := exists_shape h
  refine ⟨S.l₁, S.l₂, S.w, S.h₁, S.h₂, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  refine Submodule.mul_induction_on hp (fun f hf g hg => ?_) fun f g ⟨y, c, e⟩ ⟨y', c', e'⟩ =>
    ⟨y + y', c + c', by rw [map_add, e, e', map_add]; ring⟩
  obtain ⟨a, na, ea⟩ := hS f hf
  obtain ⟨b, nb, eb⟩ := hS g hg
  refine ⟨C a.c * C b.μ * C S.κ * S.q + a.a₁ * C b.μ * S.s + (C a.la * C b.la * S.q + (C a.la * C b.μ + C a.μ * C b.la) * S.w)
    + C a.μ * S.s * b.a₁ + C a.μ * C S.κ * S.q * C b.c, a.μ * b.μ, ?_⟩
  change (gr (f * g)).coeff 4 = _
  rw [map_mul, ea, eb, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [El.poly, Finset.sum_range_succ, Finset.sum_range_zero, Polynomial.coeff_add, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow, Polynomial.coeff_C, Polynomial.coeff_X]
  simp only [El.a₀, El.a₂, El.a₃, El.a₄, na, nb, Shape.q, map_zero, map_mul]
  norm_num
  ring

local notation "e" => (X 2 : A _)
local notation "t" => (X 1 : A _)
local notation "s" => (X 0 : A _)

theorem ev_planeF (a b c : K) : ev c b a (planeF s t e) = c * a - (a + b) ^ 2 := by
  simp only [planeF, map_sub, map_mul, map_pow, map_add, ev_x, ev_n, ev_l]

/-- The only line on which the targets are proportional is `e = 0`. -/
theorem line_of_plane (h2 : (2 : K) ≠ 0) {l h : A K} (hl : IsLin l)
    (H : ∀ G ∈ [planeF s t e ^ 2, t ^ 2 * planeF s t e, e ^ 3 * s], ∃ (y : A K) (c : K), G = l * y + C c * h) :
    ∃ α : K, l = C α * e := by
  obtain ⟨y₁, c₁, e₁⟩ := H (planeF s t e ^ 2) (by simp)
  obtain ⟨y₂, c₂, e₂⟩ := H (t ^ 2 * planeF s t e) (by simp)
  obtain ⟨y₃, c₃, e₃⟩ := H (e ^ 3 * s) (by simp)
  obtain ⟨γ, β, α, rfl⟩ := hl
  have v : ∀ a b c : K, α * a + β * b + γ * c = 0 → (c * a - (a + b) ^ 2) ^ 2 = c₁ * ev c b a h ∧
      b ^ 2 * (c * a - (a + b) ^ 2) = c₂ * ev c b a h ∧ a ^ 3 * c = c₃ * ev c b a h := fun a b c z => by
    replace z : γ * c + β * b + α * a = 0 := by linear_combination z
    have p₁ := congrArg (ev c b a) e₁
    have p₂ := congrArg (ev c b a) e₂
    have p₃ := congrArg (ev c b a) e₃
    simp only [map_add, map_mul, map_pow, ev_planeF, ev_C, ev_x, ev_n, ev_l, z, zero_mul, zero_add] at p₁ p₂ p₃
    exact ⟨p₁, p₂, p₃⟩
  by_cases hγ : γ = 0
  · by_cases hβ : β = 0
    · exact ⟨α, by simp [hβ, hγ]⟩
    obtain ⟨a₀, -, b₀⟩ := v β (-α) 0 (by ring_nf)
    obtain ⟨a₁, -, b₁⟩ := v β (-α) 1 (by rw [hγ]; ring)
    obtain ⟨a₂, -, b₂⟩ := v β (-α) 2 (by rw [hγ]; ring)
    have w : (β - α) ^ 4 * β ^ 3 = 0 := by
      linear_combination β ^ 3 * a₀ + c₁ * ev 0 (-α) β h * b₁ - c₁ * ev 1 (-α) β h * b₀
    have w' : α = β := (sub_eq_zero.1 (pow_eq_zero_iff (by norm_num) |>.1
      ((mul_eq_zero.1 w).resolve_right (pow_ne_zero _ hβ)))).symm
    subst w'
    refine absurd ?_ (mul_ne_zero h2 (pow_ne_zero 5 hβ))
    linear_combination α ^ 3 * a₂ - 2 * α ^ 3 * a₁ + c₁ * ev 2 (-α) α h * b₁ - c₁ * ev 1 (-α) α h * b₂
  obtain ⟨a₀, d₀, b₀⟩ := v 0 γ (-β) (by ring)
  obtain ⟨a₁, d₁, b₁⟩ := v γ 0 (-α) (by ring)
  have c₃0 : c₃ = 0 := mul_left_cancel₀ (pow_ne_zero 4 hγ) (by linear_combination c₃ * a₀ - c₁ * b₀)
  have α0 : α = 0 := mul_left_cancel₀ (pow_ne_zero 3 hγ) (by rw [c₃0] at b₁; linear_combination -b₁)
  refine absurd ?_ (pow_ne_zero 8 hγ)
  subst α0
  linear_combination γ ^ 4 * a₁ - c₁ * ev (-0) 0 γ h * d₀ + c₁ * ev (-β) γ 0 h * d₁

theorem gr_plane : gr (planeF s t e : A K) = Polynomial.C (planeF s t e) * Polynomial.X ^ 2 := by
  simp only [planeF, map_sub, map_mul, map_pow, map_add, gr_X]; ring

theorem plane_independent :
    LinearIndependent K ![(planeF s t e ^ 2 : A K), t ^ 2 * planeF s t e, e ^ 3 * s] := by
  refine Fintype.linearIndependent_iff.2 fun c hc => ?_
  have v := fun a b d : K => congrArg (ev d b a) hc
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, smul_eq_C_mul, map_add,
    map_mul, map_pow, ev_planeF, ev_C, ev_x, ev_n, ev_l, map_zero] at v
  have c0 : c 0 = 0 := by linear_combination v 1 0 0
  have c1 : c 1 = 0 := by linear_combination c0 - v 0 1 0
  have c2 : c 2 = 0 := by linear_combination v 1 0 1
  intro i; fin_cases i <;> assumption

/-- The targets are not all multiples of `l₁ l₂` up to multiples of one square. -/
theorem not_shape (h2 : (2 : K) ≠ 0) {l₁ l₂ w : A K} (h₁ : IsLin l₁) (h₂ : IsLin l₂)
    (H' : ∀ G ∈ [planeF s t e ^ 2, t ^ 2 * planeF s t e, e ^ 3 * s], ∃ (y : A K) (c : K), G = l₁ * l₂ * y + C c * w ^ 2) :
    False := by
  obtain ⟨α, rfl⟩ := line_of_plane h2 (h := w ^ 2) h₁ fun G hG => by
    obtain ⟨y, c, e'⟩ := H' G hG; exact ⟨l₂ * y, c, by rw [e', mul_assoc]⟩
  obtain ⟨β, rfl⟩ := line_of_plane h2 (h := w ^ 2) h₂ fun G hG => by
    obtain ⟨y, c, e'⟩ := H' G hG; exact ⟨C α * e * y, c, by rw [e']; ring⟩
  obtain ⟨y₁, c₁, e₁⟩ := H' (planeF s t e ^ 2) (by simp)
  obtain ⟨y₂, c₂, e₂⟩ := H' (t ^ 2 * planeF s t e) (by simp)
  have key : e * (planeF s t e * (s - e - 2 * t)) = e * e * (C α * C β * (y₁ + y₂)) + C (c₁ + c₂) * w ^ 2 := by
    rw [map_add]; unfold planeF at *; linear_combination e₁ + e₂
  have pe : Prime (e : A K) := X_prime
  have dvd : e * e ∣ C (c₁ + c₂) * w ^ 2 := by
    have d : (e : A K) ∣ C (c₁ + c₂) * w ^ 2 :=
      ⟨planeF s t e * (s - e - 2 * t) - e * (C α * C β * (y₁ + y₂)), by linear_combination -key⟩
    by_cases hc : c₁ + c₂ = 0
    · simp [hc]
    · have := pe.dvd_of_dvd_pow ((pe.dvd_or_dvd d).resolve_left fun h =>
        pe.not_unit (isUnit_of_dvd_unit h ((Ne.isUnit hc).map C)))
      rw [pow_two]
      exact (mul_dvd_mul this this).mul_left _
  obtain ⟨z, hz⟩ := dvd
  have e₃ : planeF s t e * (s - e - 2 * t) = e * (C α * C β * (y₁ + y₂) + z) :=
    mul_left_cancel₀ pe.ne_zero (by linear_combination key + hz)
  have := congrArg (ev 0 1 0) e₃
  simp only [map_mul, map_sub, map_ofNat, ev_planeF, ev_x, ev_n, ev_l, zero_mul] at this
  exact h2 (by linear_combination this)

end PlaneSix

open PlaneSix

local notation "e" => (X 2 : A _)
local notation "t" => (X 1 : A _)
local notation "s" => (X 0 : A _)

/-- STATUS: Over any field of characteristic not 2, a division-free program that computes the double
`(t² F - F² - e³ s, F², e³ s)`, `F = s e - (e + t)²`, of a state of the slope plane from free `e, t, s` has at least six multiplications. -/
theorem six_le_plane (h2 : (2 : K) ≠ 0) {k : ℕ} {W : Submodule K (A K)} (h : Reach (inputs K (Fin 3)) k W)
    (he : t ^ 2 * planeF s t e - planeF s t e ^ 2 - e ^ 3 * s ∈ W) (ht : planeF s t e ^ 2 ∈ W) (hs : e ^ 3 * s ∈ W) :
    6 ≤ k := by
  obtain ⟨r, U, hr, hU, m⟩ := quartics_of_three h (G := ![planeF s t e ^ 2, t ^ 2 * planeF s t e, e ^ 3 * s])
    (fun i => by fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.zero_eta,
      Fin.mk_one, Fin.reduceFinMk, map_mul, map_pow, gr_plane, gr_X] <;> ring) plane_independent
    fun i => by
      fin_cases i
      exacts [ht, by simpa using add_mem (add_mem he hs) ht, hs]
  by_contra hk
  obtain ⟨U', hU', le⟩ := hU.pad (j := 2) (by omega)
  obtain ⟨l₁, l₂, w, h₁, h₂, H⟩ := quartics_two hU'
  have H' : ∀ G ∈ [planeF s t e ^ 2, t ^ 2 * planeF s t e, e ^ 3 * s], ∃ (y : A K) (c : K),
      G = l₁ * l₂ * y + C c * w ^ 2 := by
    have mono := Submodule.map_mono (f := part 4) (mul_le_mul' le le)
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    exact ⟨H _ (mono (m 0)), H _ (mono (m 1)), H _ (mono (m 2))⟩
  exact not_shape h2 h₁ h₂ H'

/-- STATUS: Over any field, seven multiplications give the double of a state of the slope plane from free `e, t, s`. -/
theorem exists_plane_seven : ∃ W : Submodule K (A K), Reach (inputs K (Fin 3)) 7 W ∧
    t ^ 2 * planeF s t e - planeF s t e ^ 2 - e ^ 3 * s ∈ W ∧ planeF s t e ^ 2 ∈ W ∧ e ^ 3 * s ∈ W := by
  obtain ⟨W, hW, m⟩ := Reach.slp (K := K) (V₀ := inputs K (Fin 3)) one_mem_inputs
    ⟨3, [.mul (.var 2) (.var 0), .sq (.add (.var 0) (.var 1)), .sq (.var 1), .sq (.var 0), .sub (.var 3) (.var 4),
      .sq (.var 7), .mul (.var 5) (.var 7), .mul (.var 6) (.var 3), .sub (.sub (.var 9) (.var 8)) (.var 10)], [11, 8, 10]⟩
    (inp := [e, t, s]) (by simp [X_mem_inputs])
  refine ⟨W, hW, m _ ?_, m _ ?_, m _ ?_⟩ <;> simp [Slp.eval, Slp.runLines, Expr.eval, planeF]
  · left; ring
  · right; left; ring
  · right; right; ring

end NistP.LowerBound
