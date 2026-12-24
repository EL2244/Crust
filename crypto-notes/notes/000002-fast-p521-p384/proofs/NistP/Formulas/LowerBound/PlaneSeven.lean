import NistP.Formulas.LowerBound.FourSquares
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.Supported
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# Two rounds in the two planes: seven multiplications and eight

Two plane models double in degree four: the slope plane without its scale `η`, with the results `e³ σ, F², t² F - F² - e³ σ`,
and the line model of `y² = x³ + λ x + λ`, `x = X / Z`, `λ = L / Z`, with the results `N₄, f L, f Z` up to constants, where
`f = X³ + L X Z + L Z²` and `N₄ = X⁴ - 2 L X² Z - 8 L X Z² + L² Z²`. Two rounds of products from the three free coordinates (and a
fourth free input) to these results have at least seven multiplications in the slope plane, which it attains, and at least four and
four in the line model. With a free `η` as fourth input and `η F` as fourth result, two rounds in the slope plane have at least
eight, attained. Two rounds reach degree four only, so a polynomial scale is a constant (`scale_const`).

**The proof.** Take the parts of highest degree with the fourth input at zero. Three independent quartics need `n₂ ≥ 3`. In the
slope plane, three products that span them have factors that span four dimensions; this is the case `n₂ = 3`, and also `n₁ ≤ 2`,
where all products lie in `⟨b₀², b₀ b₁, b₁²⟩`. In the line model, `n₁ ≤ 3` makes `f L` and `f Z` quadratic forms in three quadrics;
over the algebraic closure some combination is singular, so a product of two quadrics, but `f` is irreducible. And no
combination of the results with `N₄` in it is a product of two quadrics.

**Not covered.** That there are no other plane models of degree four, periods of several doublings, more than two rounds, other
or wider states, a fixed `a` or curve, other ways to carry the scale.
-/
namespace NistP.LowerBound.FourSquares

open MvPolynomial

variable {K : Type*} [Field K] {n₁ n₂ : ℕ} {p : Fin n₁ → B K} {q : Fin n₂ → B K} {V : Submodule K (B K)}

/-- The parts of highest degree of a program of two rounds. -/
theorem TwoRounds.tops (h : TwoRounds p q V) : ∃ (a : Fin n₁ → A K) (f g : Fin n₂ → A K), (∀ i, a i ∈ quads K) ∧
    (∀ j, f j ∈ Submodule.span K (Set.range a)) ∧ (∀ j, g j ∈ Submodule.span K (Set.range a)) ∧
    ∀ y ∈ V, ∀ z, gr (substZ 0 y) = Polynomial.C z * Polynomial.X ^ 4 →
      z ∈ Submodule.span K (Set.range fun j => f j * g j) := by
  obtain ⟨h₁, h₂, rfl⟩ := h
  choose f hf g hg hq using h₂
  refine ⟨fun i => part 2 (p i), fun j => part 2 (f j), fun j => part 2 (g j), fun i => ?_,
    fun j => (low_round h₁ (hf j)).2, fun j => (low_round h₁ (hg j)).2, fun y hy z e => ?_⟩
  · obtain ⟨f, hf, g, hg, e⟩ := h₁ i
    obtain ⟨-, r, s, hr, hs, e', -⟩ := gr_product hf hg
    simpa [e, e'] using mul_mem_quads hr hs
  · obtain ⟨v, hv, w, hw, rfl⟩ := Submodule.mem_sup.1 hy
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 hw
    have z4 : part 4 v = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt ((low_round h₁ hv).1.trans_lt (by norm_num))
    have four : ∀ j, part 4 (q j) = part 2 (f j) * part 2 (g j) := fun j => by
      change (gr (substZ 0 (q j))).coeff (2 + 2) = _
      rw [hq, map_mul, map_mul]
      exact Polynomial.coeff_mul_add_eq_of_natDegree_le (low_round h₁ (hf j)).1 (low_round h₁ (hg j)).1
    refine (Submodule.mem_span_range_iff_exists_fun K).2 ⟨c, ?_⟩
    have : part 4 (v + ∑ j, c j • q j) = z := by
      change (gr (substZ 0 _)).coeff 4 = z
      rw [e]; simp
    simpa [z4, four] using this

theorem TwoRounds.deg (h : TwoRounds p q V) {y : B K} (hy : y ∈ V) : y.totalDegree ≤ 4 := by
  obtain ⟨h₁, h₂, rfl⟩ := h
  have i1 : ∀ m, 1 ≤ m → inputs K (Fin 4) ≤ restrictTotalDegree (Fin 4) K m := fun m hm => Submodule.span_le.2 (by
    rintro _ (rfl | ⟨i, rfl⟩)
    · simp [mem_restrictTotalDegree]
    · simpa [mem_restrictTotalDegree] using hm)
  have r1 : ∀ m, 2 ≤ m → inputs K (Fin 4) ⊔ Submodule.span K (Set.range p) ≤ restrictTotalDegree (Fin 4) K m :=
    fun m hm => sup_le (i1 m (by omega)) (Submodule.span_le.2 (by
      rintro _ ⟨i, rfl⟩
      obtain ⟨f, hf, g, hg, e⟩ := h₁ i
      have a := (mem_restrictTotalDegree _ _ _).1 (i1 1 le_rfl hf)
      have b := (mem_restrictTotalDegree _ _ _).1 (i1 1 le_rfl hg)
      exact (mem_restrictTotalDegree _ _ _).2 (e ▸ (totalDegree_mul f g).trans (by omega))))
  refine (mem_restrictTotalDegree _ _ _).1 (sup_le (r1 4 (by omega)) (Submodule.span_le.2 ?_) hy)
  rintro _ ⟨j, rfl⟩
  obtain ⟨f, hf, g, hg, e⟩ := h₂ j
  have a := (mem_restrictTotalDegree _ _ _).1 (r1 2 le_rfl hf)
  have b := (mem_restrictTotalDegree _ _ _).1 (r1 2 le_rfl hg)
  exact (mem_restrictTotalDegree _ _ _).2 (e ▸ (totalDegree_mul f g).trans (by omega))

/-- STATUS: Two rounds of products reach degree four only: if they give `u y` with `u ≠ 0` and `y` of degree four, `u` is a constant. -/
theorem scale_const (h : TwoRounds p q V) {u y : B K} (hu : u ≠ 0) (h4 : y.totalDegree = 4) (hy : u * y ∈ V) :
    ∃ c, u = C c := by
  have d := h.deg hy
  rw [totalDegree_mul_of_isDomain hu (by rintro rfl; simp at h4), h4] at d
  exact ⟨_, totalDegree_eq_zero_iff_eq_C.1 (by omega)⟩

theorem exists_pad {m : ℕ} (h : n₁ ≤ m) (a : Fin n₁ → A K) (ha : ∀ i, a i ∈ quads K) : ∃ b : Fin m → A K,
    (∀ i, b i ∈ quads K) ∧ Submodule.span K (Set.range a) ≤ Submodule.span K (Set.range b) :=
  ⟨fun i => if hi : i.1 < n₁ then a ⟨i, hi⟩ else 0, fun i => by
    dsimp only; split_ifs; exacts [ha _, zero_mem _],
    Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨i.castLE h, by simp⟩)⟩

theorem le_of_indep {m : ℕ} {y : Fin m → A K} (li : LinearIndependent K y) {w : Fin n₂ → A K}
    (h : ∀ i, y i ∈ Submodule.span K (Set.range w)) : m ≤ n₂ := by
  have : FiniteDimensional K (Submodule.span K (Set.range w)) := FiniteDimensional.span_of_finite K (Set.finite_range _)
  have e := finrank_span_eq_card li
  have le := (Submodule.finrank_mono (Submodule.span_le.2 (Set.range_subset_iff.2 h))).trans (finrank_range_le_card w)
  simpa [e] using le

section Slope

local notation "σ" => (X 0 : B _)
local notation "t" => (X 1 : B _)
local notation "e" => (X 2 : B _)

/-- The results `σ', t', e'` of a doubling in the slope plane are known. -/
def DoublesPlane (V : Submodule K (B K)) : Prop :=
  e ^ 3 * σ ∈ V ∧ planeF σ t e ^ 2 ∈ V ∧ t ^ 2 * planeF σ t e - planeF σ t e ^ 2 - e ^ 3 * σ ∈ V

/-- STATUS: Over any field of characteristic not 2, two rounds of `n₁` and `n₂` products from free `σ, t, e` and a fourth free
input to the results `e³ σ, F², t² F - F² - e³ σ` of the slope plane have `n₁ ≥ 3`, `n₂ ≥ 3` and `n₁ + n₂ ≥ 7`. -/
theorem seven_le_plane (h2 : (2 : K) ≠ 0) (h : TwoRounds p q V) (hd : DoublesPlane V) :
    3 ≤ n₁ ∧ 3 ≤ n₂ ∧ 7 ≤ n₁ + n₂ := by
  obtain ⟨a, f, g, ha, hf, hg, top⟩ := h.tops
  obtain ⟨hσ, ht, he⟩ := hd
  have mσ := top _ hσ (X 2 ^ 3 * X 0) (by simp only [map_mul, map_pow, substZ_x, substZ_l, gr_X]; ring)
  have mt := top _ ht (F ^ 2) (by simp only [map_pow, gr_F]; ring)
  have mH := top _ (add_mem (add_mem he ht) hσ) (X 1 ^ 2 * F) (by
    simp only [sub_sub, add_assoc, sub_add_cancel, map_mul, map_pow, gr_F, substZ_n, gr_X]; ring)
  have hN : ∀ v, net v ∈ Submodule.span K (Set.range fun j => f j * g j) := fun v => by
    simp only [net, ← smul_eq_C_mul]
    exact add_mem (add_mem (Submodule.smul_mem _ _ mt) (Submodule.smul_mem _ _ mH)) (Submodule.smul_mem _ _ mσ)
  have four : ∀ {m : ℕ} {b : Fin m → A K}, roundOne K ≤ Submodule.span K (Set.range b) → 4 ≤ m := fun {m b} le => by
    have : FiniteDimensional K (Submodule.span K (Set.range b)) := FiniteDimensional.span_of_finite K (Set.finite_range _)
    simpa using four_le_finrank_roundOne.trans ((Submodule.finrank_mono le).trans (finrank_range_le_card b))
  have h₃ := le_of_indep ((Pi.basisFun K (Fin 3)).linearIndependent.map' netMap
    (LinearMap.ker_eq_bot.2 net_injective)) fun i => hN _
  by_cases h₂ : n₂ ≤ 3
  · have := four (roundOne_le h2 (Submodule.span_le.2 (Set.range_subset_iff.2 ha)) hf hg
      ((finrank_range_le_card _).trans (by simpa using h₂)) hN)
    omega
  suffices 3 ≤ n₁ by omega
  by_contra hk
  obtain ⟨b, hb, le⟩ := exists_pad (m := 2) (by omega) a ha
  have m := fun i => Submodule.subset_span (R := K) (s := Set.range b) ⟨i, rfl⟩
  refine absurd (four (roundOne_le h2 (Submodule.span_le.2 (Set.range_subset_iff.2 hb)) (f := ![b 0, b 0, b 1])
    (g := ![b 0, b 1, b 1]) (fun j => by fin_cases j <;> exact m _) (fun j => by fin_cases j <;> exact m _)
    ((finrank_range_le_card _).trans (by simp)) fun v => Submodule.span_le.2 ?_ (hN v))) (by norm_num)
  rintro _ ⟨j, rfl⟩
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 (le (hf j))
  obtain ⟨d, hd⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 (le (hg j))
  refine (Submodule.mem_span_range_iff_exists_fun K).2 ⟨![c 0 * d 0, c 0 * d 1 + c 1 * d 0, c 1 * d 1], ?_⟩
  simp only [← hc, ← hd, Fin.sum_univ_three, Fin.sum_univ_two, Matrix.cons_val, smul_eq_C_mul, map_add, map_mul]
  ring

/-- STATUS: Over any field of characteristic not 2, two rounds of `n₁` and `n₂` products from free `σ, t, e, η` to the results
`σ', t', e', η'` of the slope plane have `n₁ + n₂ ≥ 8`; `plane_twoRounds` attains it. -/
theorem eight_le_plane (h2 : (2 : K) ≠ 0) (h : TwoRounds p q V) (hd : Doubles V) : 8 ≤ n₁ + n₂ := by
  obtain ⟨hσ, ht, he, hη⟩ := hd
  obtain ⟨h₁, h₂, rfl⟩ := h
  obtain ⟨v, hv, w, hw, e₀⟩ := Submodule.mem_sup.1 hη
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 hw
  -- `η F` has degree three, so it uses a product of round 2
  obtain ⟨j, hj⟩ : ∃ j, c j ≠ 0 := by
    by_contra h0
    push Not at h0
    simp only [h0, zero_smul, Finset.sum_const_zero, add_zero] at e₀
    have d := TwoRounds.deg (p := p) (q := fun _ : Fin 1 => v * v) ⟨h₁, fun _ => ⟨v, hv, v, hv, rfl⟩, rfl⟩
      (Submodule.mem_sup_right (Submodule.subset_span ⟨0, rfl⟩))
    have hF : (planeF σ t e : B K) ≠ 0 := fun h0 => F_ne_zero (K := K) (by
      simpa [h0] using (congrArg (fun p => p.coeff 2) (gr_F (K := K))).symm)
    have d₂ := natDegree_substZ_le 0 (planeF σ t e : B K)
    have hv0 : v ≠ 0 := e₀ ▸ mul_ne_zero (X_ne_zero _) hF
    rw [totalDegree_mul_of_isDomain hv0 hv0, e₀, totalDegree_mul_of_isDomain (X_ne_zero _) hF, totalDegree_X] at d
    rw [C_0, gr_F, Polynomial.natDegree_C_mul_X_pow 2 _ F_ne_zero] at d₂
    omega
  obtain ⟨m, rfl⟩ : ∃ m, n₂ = m + 1 := ⟨n₂ - 1, by have := j.pos; omega⟩
  -- at `η = 0` that product is a combination of the others
  let φ : B K →ₐ[K] B K := aeval ![σ, t, e, 0]
  have hin : ∀ f ∈ inputs K (Fin 4), φ f ∈ inputs K (Fin 4) := fun f hf =>
    (Submodule.span_le (p := (inputs K (Fin 4)).comap φ.toLinearMap)).2 (by
      rintro _ (rfl | ⟨i, rfl⟩)
      · simpa using one_mem_inputs
      · fin_cases i <;> simp [φ, X_mem_inputs]) hf
  have one : ∀ f ∈ inputs K (Fin 4) ⊔ Submodule.span K (Set.range p),
      φ f ∈ inputs K (Fin 4) ⊔ Submodule.span K (Set.range fun i => φ (p i)) := fun f hf =>
    (sup_le (c := (inputs K (Fin 4) ⊔ Submodule.span K (Set.range fun i => φ (p i))).comap φ.toLinearMap)
      (fun f hf => Submodule.mem_sup_left (hin f hf)) (Submodule.span_le.2 (by
        rintro _ ⟨i, rfl⟩; exact Submodule.mem_sup_right (Submodule.subset_span ⟨i, rfl⟩)))) hf
  generalize hV : inputs K (Fin 4) ⊔ Submodule.span K (Set.range fun i => φ (p i)) ⊔
    Submodule.span K (Set.range fun i => φ (q (j.succAbove i))) = V'
  have other : ∀ i, φ (q (j.succAbove i)) ∈ V' := fun i => hV ▸ Submodule.mem_sup_right (Submodule.subset_span ⟨i, rfl⟩)
  have all : ∀ y ∈ inputs K (Fin 4) ⊔ Submodule.span K (Set.range p) ⊔ Submodule.span K (Set.range q), φ y ∈ V' :=
    fun y hy => (sup_le (c := V'.comap φ.toLinearMap) (fun f hf => hV ▸ Submodule.mem_sup_left (one f hf))
      (Submodule.span_le.2 (by
        rintro _ ⟨i, rfl⟩
        refine Fin.succAboveCases j ?_ other i
        have := congrArg φ e₀
        rw [Fin.sum_univ_succAbove _ j, map_add, map_add, map_smul, map_sum, map_mul,
          show φ (X 3) = 0 by simp [φ], zero_mul] at this
        change φ (q j) ∈ V'
        rw [← V'.smul_mem_iff hj, show c j • φ (q j) = -(φ v + ∑ i, φ (c (j.succAbove i) • q (j.succAbove i))) by
          linear_combination this]
        exact neg_mem (add_mem (hV ▸ Submodule.mem_sup_left (one v hv))
          (Submodule.sum_mem _ fun i _ => by rw [map_smul]; exact V'.smul_mem _ (other i)))))) hy
  have := (seven_le_plane h2 (p := fun i => φ (p i)) (q := fun i => φ (q (j.succAbove i))) (V := V')
    ⟨fun i => by
      obtain ⟨f, hf, g, hg, ee⟩ := h₁ i
      exact ⟨_, hin f hf, _, hin g hg, by rw [ee, map_mul]⟩, fun i => by
      obtain ⟨f, hf, g, hg, ee⟩ := h₂ (j.succAbove i)
      exact ⟨_, one f hf, _, one g hg, by rw [ee, map_mul]⟩, hV.symm⟩
    ⟨by simpa [φ] using all _ hσ, by simpa [φ, planeF] using all _ ht, by simpa [φ, planeF] using all _ he⟩).2.2
  omega

/-- STATUS: Two rounds of four and three products give the results `e³ σ, F², t² F - F² - e³ σ` of the slope plane. -/
theorem plane_seven : ∃ (p : Fin 4 → B K) (q : Fin 3 → B K) (V : Submodule K (B K)), TwoRounds p q V ∧ DoublesPlane V := by
  let p : Fin 4 → B K := ![σ * e, (e + t) ^ 2, t ^ 2, e ^ 2]
  have hp : ∀ i, p i ∈ inputs K (Fin 4) ⊔ Submodule.span K (Set.range p) := fun i =>
    Submodule.mem_sup_right (Submodule.subset_span ⟨i, rfl⟩)
  have hF : planeF σ t e ∈ inputs K (Fin 4) ⊔ Submodule.span K (Set.range p) := sub_mem (hp 0) (hp 1)
  let q : Fin 3 → B K := ![planeF σ t e * planeF σ t e, t ^ 2 * planeF σ t e, e ^ 2 * (σ * e)]
  have hq : ∀ j, q j ∈ inputs K (Fin 4) ⊔ Submodule.span K (Set.range p) ⊔ Submodule.span K (Set.range q) :=
    fun j => Submodule.mem_sup_right (Submodule.subset_span ⟨j, rfl⟩)
  have hσ : (e ^ 3 * σ : B K) = q 2 := by simp only [q, Matrix.cons_val]; ring
  have ht : (planeF σ t e ^ 2 : B K) = q 0 := pow_two _
  obtain ⟨_, _, h, -⟩ := plane_twoRounds (K := K)
  refine ⟨p, q, _, ⟨h.one, fun j => ?_, rfl⟩, hσ ▸ hq 2, ht ▸ hq 0, sub_mem (sub_mem (hq 1) (ht ▸ hq 0)) (hσ ▸ hq 2)⟩
  fin_cases j
  exacts [⟨_, hF, _, hF, rfl⟩, ⟨_, hp 2, _, hF, rfl⟩, ⟨_, hp 3, _, hp 0, rfl⟩]

end Slope

/-! ## The line model -/

/-- The cubic `f` and the quartic `N₄` of the line model. -/
def lineF {R : Type*} [CommRing R] (x l z : R) : R := x ^ 3 + l * x * z + l * z ^ 2
def lineN {R : Type*} [CommRing R] (x l z : R) : R := x ^ 4 - 2 * l * x ^ 2 * z - 8 * l * x * z ^ 2 + l ^ 2 * z ^ 2

theorem line_doubles_one {x y l : K} (h : y ^ 2 = x ^ 3 + l * x + l) (hy : 2 * y ≠ 0) :
    (((3 * x ^ 2 + l) / (2 * y)) ^ 2 - 2 * x) * (4 * lineF x l 1) = lineN x l 1 := by
  have : 4 * lineF x l 1 = (2 * y) ^ 2 := by simp only [lineF]; linear_combination -4 * h
  rw [this, sub_mul, div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hy), ← this]
  simp only [lineF, lineN]; ring

/-- STATUS: On `y² = x³ + λ x + λ` with `x = X / Z`, `λ = L / Z`, `Z ≠ 0` and `2 y ≠ 0`, the x-coordinate `((3 x² + λ) / 2 y)² - 2 x` of the
double is `N₄ / (4 f Z)`. -/
theorem line_doubles {X L Z y : K} (hz : Z ≠ 0) (h : y ^ 2 = (X / Z) ^ 3 + L / Z * (X / Z) + L / Z) (hy : 2 * y ≠ 0) :
    ((3 * (X / Z) ^ 2 + L / Z) / (2 * y)) ^ 2 - 2 * (X / Z) = lineN X L Z / (4 * (lineF X L Z * Z)) ∧ 4 * (lineF X L Z * Z) ≠ 0 := by
  have e : 4 * (lineF X L Z * Z) = (2 * y) ^ 2 * Z ^ 4 := by
    rw [mul_pow, h]; simp only [lineF]; field_simp; ring
  have n : 4 * (lineF X L Z * Z) ≠ 0 := e ▸ mul_ne_zero (pow_ne_zero _ hy) (pow_ne_zero _ hz)
  refine ⟨eq_div_of_mul_eq n ?_, n⟩
  have := line_doubles_one h hy
  have a : lineF X L Z * Z = lineF (X / Z) (L / Z) 1 * Z ^ 4 := by simp only [lineF]; field_simp
  have b : lineN X L Z = lineN (X / Z) (L / Z) 1 * Z ^ 4 := by simp only [lineN]; field_simp
  rw [a, b, ← this]; ring

section Pencil
variable {R : Type*} [CommRing R] [Algebra K R]

/-- A quadratic form in three values. -/
def form6 (c : Fin 6 → K) (a : Fin 3 → R) : R :=
  c 0 • (a 0 * a 0) + c 1 • (a 1 * a 1) + c 2 • (a 2 * a 2) + c 3 • (a 0 * a 1) + c 4 • (a 0 * a 2) + c 5 • (a 1 * a 2)

def disc6 {S : Type*} [CommRing S] (c : Fin 6 → S) : S :=
  4 * c 0 * c 1 * c 2 + c 3 * c 4 * c 5 - c 0 * c 5 ^ 2 - c 1 * c 4 ^ 2 - c 2 * c 3 ^ 2

variable [IsAlgClosed K] (h2 : (2 : K) ≠ 0) {U : Submodule K R}
include h2

theorem split_lead {c : Fin 6 → K} (h : disc6 c = 0) (c0 : c 0 ≠ 0) {a : Fin 3 → R} (ha : ∀ i, a i ∈ U) :
    ∃ u ∈ U, ∃ w ∈ U, form6 c a = u * w := by
  obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_eq_mul_self (c 3 ^ 2 - 4 * c 0 * c 1)
  obtain ⟨ν, hν, hμν⟩ : ∃ ν, c 4 ^ 2 - 4 * c 0 * c 2 = ν * ν ∧ μ * ν = c 3 * c 4 - 2 * c 0 * c 5 := by
    obtain ⟨ν, hν⟩ := IsAlgClosed.exists_eq_mul_self (c 4 ^ 2 - 4 * c 0 * c 2)
    have : (μ * ν - (c 3 * c 4 - 2 * c 0 * c 5)) * (μ * -ν - (c 3 * c 4 - 2 * c 0 * c 5)) = 0 := by
      simp only [disc6] at h
      linear_combination (ν * ν) * hμ + (c 3 ^ 2 - 4 * c 0 * c 1) * hν - 4 * c 0 * h
    rcases mul_eq_zero.1 this with e | e
    exacts [⟨ν, hν, sub_eq_zero.1 e⟩, ⟨-ν, by rw [hν]; ring, sub_eq_zero.1 e⟩]
  have d : 4 * c 0 ≠ 0 := mul_ne_zero (by simpa [show (4 : K) = 2 * 2 by norm_num] using h2) c0
  have m : ∀ r s t : K, r • a 0 + s • a 1 + t • a 2 ∈ U := fun r s t =>
    add_mem (add_mem (U.smul_mem _ (ha 0)) (U.smul_mem _ (ha 1))) (U.smul_mem _ (ha 2))
  refine ⟨_, U.smul_mem (4 * c 0)⁻¹ (m (2 * c 0) (c 3 + μ) (c 4 + ν)), _, m (2 * c 0) (c 3 - μ) (c 4 - ν), ?_⟩
  rw [smul_mul_assoc, eq_inv_smul_iff₀ d]
  have e₁ := congrArg (algebraMap K R) hμ
  have e₂ := congrArg (algebraMap K R) hν
  have e₃ := congrArg (algebraMap K R) hμν
  simp only [form6, Algebra.smul_def, map_add, map_sub, map_mul, map_pow, map_ofNat] at e₁ e₂ e₃ ⊢
  linear_combination -(a 1 * a 1) * e₁ - a 2 * a 2 * e₂ + 2 * (a 1 * a 2) * e₃

theorem split_singular {c : Fin 6 → K} (h : disc6 c = 0) {a : Fin 3 → R} (ha : ∀ i, a i ∈ U) :
    ∃ u ∈ U, ∃ w ∈ U, form6 c a = u * w := by
  by_cases c0 : c 0 ≠ 0
  · exact split_lead h2 h c0 ha
  by_cases c1 : c 1 ≠ 0
  · have := split_lead h2 (c := ![c 1, c 0, c 2, c 3, c 5, c 4]) (by simp only [disc6, Matrix.cons_val] at h ⊢; linear_combination h)
      c1 (a := ![a 1, a 0, a 2]) (U := U) fun i => by fin_cases i <;> exact ha _
    simp only [form6, Matrix.cons_val] at this ⊢
    obtain ⟨u, hu, w, hw, e⟩ := this
    exact ⟨u, hu, w, hw, by rw [← e]; ring_nf⟩
  by_cases c2 : c 2 ≠ 0
  · have := split_lead h2 (c := ![c 2, c 1, c 0, c 5, c 4, c 3]) (by simp only [disc6, Matrix.cons_val] at h ⊢; linear_combination h)
      c2 (a := ![a 2, a 1, a 0]) (U := U) fun i => by fin_cases i <;> exact ha _
    simp only [form6, Matrix.cons_val] at this ⊢
    obtain ⟨u, hu, w, hw, e⟩ := this
    exact ⟨u, hu, w, hw, by rw [← e]; ring_nf⟩
  push Not at c0 c1 c2
  have s : ∀ i j (r s : K), r • a i + s • a j ∈ U := fun i j r s => add_mem (U.smul_mem _ (ha i)) (U.smul_mem _ (ha j))
  have : c 3 = 0 ∨ c 4 = 0 ∨ c 5 = 0 := by simpa [disc6, c0, c1, c2, or_assoc] using h
  rcases this with e | e | e
  · exact ⟨_, ha 2, _, s 0 1 (c 4) (c 5), by simp only [form6, c0, c1, c2, e, Algebra.smul_def, map_zero]; ring⟩
  · exact ⟨_, ha 1, _, s 0 2 (c 3) (c 5), by simp only [form6, c0, c1, c2, e, Algebra.smul_def, map_zero]; ring⟩
  · exact ⟨_, ha 0, _, s 1 2 (c 3) (c 4), by simp only [form6, c0, c1, c2, e, Algebra.smul_def, map_zero]; ring⟩

omit h2 in
theorem exists_singular (c d : Fin 6 → K) : ∃ β γ : K, ¬(β = 0 ∧ γ = 0) ∧ disc6 (β • c + γ • d) = 0 := by
  by_cases h : disc6 d = 0
  · exact ⟨0, 1, by simp, by simpa using h⟩
  let P : Polynomial K := disc6 fun i => Polynomial.C (c i) + Polynomial.C (d i) * Polynomial.X
  have c3 : P.coeff 3 = disc6 d := by
    obtain ⟨u, v, w, e⟩ : ∃ u v w, P = Polynomial.C (disc6 d) * Polynomial.X ^ 3 + Polynomial.C u * Polynomial.X ^ 2
        + Polynomial.C v * Polynomial.X + Polynomial.C w :=
      ⟨4 * (c 0 * d 1 * d 2 + d 0 * c 1 * d 2 + d 0 * d 1 * c 2) + (c 3 * d 4 * d 5 + d 3 * c 4 * d 5 + d 3 * d 4 * c 5)
          - (c 0 * d 5 ^ 2 + 2 * d 0 * c 5 * d 5) - (c 1 * d 4 ^ 2 + 2 * d 1 * c 4 * d 4) - (c 2 * d 3 ^ 2 + 2 * d 2 * c 3 * d 3),
        4 * (d 0 * c 1 * c 2 + c 0 * d 1 * c 2 + c 0 * c 1 * d 2) + (d 3 * c 4 * c 5 + c 3 * d 4 * c 5 + c 3 * c 4 * d 5)
          - (d 0 * c 5 ^ 2 + 2 * c 0 * c 5 * d 5) - (d 1 * c 4 ^ 2 + 2 * c 1 * c 4 * d 4) - (d 2 * c 3 ^ 2 + 2 * c 2 * c 3 * d 3),
        disc6 c, by simp only [P, disc6, map_add, map_sub, map_mul, map_pow, map_ofNat]; ring⟩
    rw [e]; simp [-map_mul, -map_add, -map_sub]
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root P (fun h0 => h (by
    rw [← c3]; exact Polynomial.coeff_eq_zero_of_degree_lt (by rw [h0]; norm_num)))
  refine ⟨1, r, by simp, ?_⟩
  simp only [Polynomial.IsRoot, P, disc6] at hr
  simp only [disc6, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  simp at hr
  linear_combination hr

end Pencil

theorem prime_lineF : Prime (lineF (X 0) (X 1) (X 2) : A K) := by
  have h : (lineF (X 0) (X 1) (X 2) : A K) = X 2 * (X 0 + X 2) * X 1 + X 0 ^ 3 := by simp only [lineF]; ring
  have s : ∀ {f : A K}, f ∈ supported K ({1}ᶜ : Set (Fin 3)) → (1 : Fin 3) ∉ f.vars := fun hf hi =>
    mem_supported.1 hf hi rfl
  have x0 : (X 0 : A K) ∈ supported K ({1}ᶜ : Set (Fin 3)) := X_mem_supported.2 (by simp)
  have x2 : (X 2 : A K) ∈ supported K ({1}ᶜ : Set (Fin 3)) := X_mem_supported.2 (by simp)
  have nd : ¬(X 0 : A K) ∣ X 2 * (X 0 + X 2) := by
    rintro ⟨r, hr⟩
    simpa [ev_x, ev_l] using congrArg (ev 0 0 1) hr
  refine UniqueFactorizationMonoid.irreducible_iff_prime.1 (h ▸ irreducible_mul_X_add _ _ 1
    (fun h0 => nd (h0 ▸ dvd_zero _)) (s (mul_mem x2 (add_mem x0 x2))) (s (pow_mem x0 3))
    (X_prime.irreducible.isRelPrime_iff_not_dvd.2 nd).symm.pow_right)

/-- The results `N₄, f L, f Z` of a doubling in the line model are known; `X, L, Z` are the first three variables. -/
def DoublesLine (V : Submodule K (B K)) : Prop :=
  lineN (X 0) (X 1) (X 2) ∈ V ∧ lineF (X 0) (X 1) (X 2) * X 1 ∈ V ∧ lineF (X 0) (X 1) (X 2) * X 2 ∈ V

theorem four_le_first (h2 : (2 : K) ≠ 0) (h : TwoRounds p q V) (hd : DoublesLine V) : 4 ≤ n₁ ∧ 3 ≤ n₂ := by
  obtain ⟨a, f, g, ha, hf, hg, top⟩ := h.tops
  obtain ⟨hN, hL, hZ⟩ := hd
  have mN := top _ hN (lineN (X 0) (X 1) (X 2)) (by
    simp only [lineN, map_sub, map_add, map_mul, map_pow, map_ofNat, substZ_x, substZ_n, substZ_l, gr_X]; ring)
  have mL := top _ hL (lineF (X 0) (X 1) (X 2) * X 1) (by
    simp only [lineF, map_add, map_mul, map_pow, substZ_x, substZ_n, substZ_l, gr_X]; ring)
  have mZ := top _ hZ (lineF (X 0) (X 1) (X 2) * X 2) (by
    simp only [lineF, map_add, map_mul, map_pow, substZ_x, substZ_n, substZ_l, gr_X]; ring)
  constructor
  · by_contra hk
    obtain ⟨b, hb, le⟩ := exists_pad (m := 3) (by omega) a ha
    have six : ∀ y ∈ Submodule.span K (Set.range fun j => f j * g j), ∃ c, y = form6 c b := fun y hy => by
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨j, rfl⟩ := hy
        obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 (le (hf j))
        obtain ⟨d, hd⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 (le (hg j))
        refine ⟨![c 0 * d 0, c 1 * d 1, c 2 * d 2, c 0 * d 1 + c 1 * d 0, c 0 * d 2 + c 2 * d 0, c 1 * d 2 + c 2 * d 1], ?_⟩
        simp only [← hc, ← hd, form6, Fin.sum_univ_three, Matrix.cons_val, smul_eq_C_mul, map_add, map_mul]; ring
      | zero => exact ⟨0, by simp [form6]⟩
      | add y z _ _ hy hz =>
        obtain ⟨c, hy⟩ := hy
        obtain ⟨d, hz⟩ := hz
        exact ⟨c + d, by rw [hy, hz]; simp only [form6, Pi.add_apply, add_smul]; ring⟩
      | smul r y _ hy =>
        obtain ⟨c, hy⟩ := hy
        exact ⟨r • c, by rw [hy]; simp only [form6, Pi.smul_apply, smul_eq_mul, mul_smul, smul_add]⟩
    obtain ⟨c, hc⟩ := six _ mL
    obtain ⟨d, hd⟩ := six _ mZ
    let ι := algebraMap K (AlgebraicClosure K)
    have h2' : (2 : AlgebraicClosure K) ≠ 0 := fun h => h2 (ι.injective (by simpa [map_ofNat] using h))
    have up : ∀ c : Fin 6 → K, map ι (form6 c b) = form6 (ι ∘ c) fun i => map ι (b i) := fun c => by
      simp [form6, smul_eq_C_mul]
    have hc' := congrArg (map ι) hc
    have hd' := congrArg (map ι) hd
    rw [up] at hc' hd'
    simp only [lineF, map_add, map_mul, map_pow, map_X] at hc' hd'
    obtain ⟨β, γ, h0, hs⟩ := exists_singular (ι ∘ c) (ι ∘ d)
    obtain ⟨u, ⟨cu, rfl⟩, w, ⟨cw, rfl⟩, e⟩ := split_singular h2' (U := quads _) hs (a := fun i => map ι (b i)) fun i => by
      obtain ⟨r, hr⟩ := hb i
      exact ⟨ι ∘ r, by rw [← hr]; change quad _ = map ι (quad r); simp [quad]⟩
    have e' : lineF (X 0) (X 1) (X 2) * (C β * X 1 + C γ * X 2) = quad cu * quad cw := by
      refine Eq.trans ?_ e
      simp only [form6, Pi.add_apply, Pi.smul_apply, smul_eq_mul, smul_eq_C_mul, map_add, map_mul, lineF] at hc' hd' ⊢
      linear_combination C β * hc' + C γ * hd'
    have nz : quad cu * quad cw ≠ 0 := e' ▸ mul_ne_zero prime_lineF.ne_zero fun h => h0
      ⟨by simpa [ev_C, ev_n, ev_l] using congrArg (ev 0 1 0) h, by simpa [ev_C, ev_n, ev_l] using congrArg (ev 0 0 1) h⟩
    have nd : ∀ r : Fin 6 → AlgebraicClosure K, quad r ≠ 0 → ¬lineF (X 0) (X 1) (X 2) ∣ quad r := by
      rintro r r0 ⟨s, hs⟩
      have e₂ : gr (quad r) = Polynomial.C (quad r) * Polynomial.X ^ 2 := by
        simp only [quad, map_add, map_mul, map_pow, gr_C, gr_X]; ring
      have e₃ : gr (lineF (X 0) (X 1) (X 2) : A (AlgebraicClosure K))
          = Polynomial.C (lineF (X 0) (X 1) (X 2)) * Polynomial.X ^ 3 := by
        simp only [lineF, map_add, map_mul, map_pow, gr_X]; ring
      have := congrArg (fun p => (gr p).coeff 2) hs
      simp only [e₂, map_mul, e₃] at this
      rw [Polynomial.coeff_C_mul_X_pow, mul_right_comm, Polynomial.coeff_mul_X_pow'] at this
      exact r0 (by simpa using this)
    exact (prime_lineF.dvd_or_dvd (e' ▸ dvd_mul_right _ _)).elim (nd _ (left_ne_zero_of_mul nz))
      (nd _ (right_ne_zero_of_mul nz))
  · refine le_of_indep (y := ![lineN (X 0) (X 1) (X 2), lineF (X 0) (X 1) (X 2) * X 1, lineF (X 0) (X 1) (X 2) * X 2])
      (Fintype.linearIndependent_iff.2 fun c hc i => ?_) fun i => by fin_cases i; exacts [mN, mL, mZ]
    have E := fun x y z => congrArg (ev x y z) hc
    simp only [Fin.sum_univ_three, Matrix.cons_val, smul_eq_C_mul, lineN, lineF, map_add, map_sub, map_mul, map_pow,
      map_ofNat, map_zero, ev_C, ev_x, ev_n, ev_l] at E
    have z₀ : c 0 = 0 := by linear_combination E 1 0 0
    have z₁ : c 1 = 0 := by linear_combination E 1 1 0 - z₀
    have z₂ : c 2 = 0 := by linear_combination E 1 0 1 - z₀
    fin_cases i
    exacts [z₀, z₁, z₂]

theorem line_no_split (h2 : (2 : K) ≠ 0) {a b : Fin 6 → K} {α β γ : K}
    (h : quad a * quad b = α • lineN (X 0) (X 1) (X 2) + β • (lineF (X 0) (X 1) (X 2) * X 1)
      + γ • (lineF (X 0) (X 1) (X 2) * X 2)) : α = 0 := by
  have e : (α • lineN (X 0) (X 1) (X 2) + β • (lineF (X 0) (X 1) (X 2) * X 1) + γ • (lineF (X 0) (X 1) (X 2) * X 2) : A K) =
      mono α 4 0 0 + mono (-2 * α) 2 1 1 + mono (-8 * α + γ) 1 1 2 + mono (α + β) 0 2 2 + mono β 3 1 0 + mono β 1 2 1
      + mono γ 3 0 1 + mono γ 0 1 3 := by
    simp only [lineN, lineF, mono, smul_eq_C_mul, map_add, map_mul, map_neg, map_ofNat]; ring
  have c := fun i j k => congrArg (cf i j k) (h.trans e)
  simp only [quad_mul, map_add, cf_mono] at c
  have c1 : a 0 * b 0 = α := by simpa using c 4 0 0
  have c2 : a 0 * b 2 + a 2 * b 0 = γ := by simpa using c 3 0 1
  have c3 : a 0 * b 5 + a 2 * b 2 + a 5 * b 0 = 0 := by simpa using c 2 0 2
  have c4 : a 2 * b 5 + a 5 * b 2 = 0 := by simpa using c 1 0 3
  have c5 : a 5 * b 5 = 0 := by simpa using c 0 0 4
  have c6 : a 4 * b 5 + a 5 * b 4 = γ := by simpa using c 0 1 3
  have c7 : a 1 * b 5 + a 2 * b 4 + a 4 * b 2 + a 5 * b 1 = -8 * α + γ := by simpa using c 1 1 2
  by_contra hα
  have a0 : a 0 ≠ 0 := left_ne_zero_of_mul (c1 ▸ hα)
  have b0 : b 0 ≠ 0 := right_ne_zero_of_mul (c1 ▸ hα)
  obtain ⟨a5, b5⟩ : a 5 = 0 ∧ b 5 = 0 := by
    rcases mul_eq_zero.1 c5 with h5 | h5
    · refine ⟨h5, by_contra fun hb => ?_⟩
      have : a 2 = 0 := (mul_eq_zero.1 (show a 2 * b 5 = 0 by linear_combination c4 - b 2 * h5)).resolve_right hb
      exact mul_ne_zero a0 hb (by linear_combination c3 - b 2 * this - b 0 * h5)
    · refine ⟨by_contra fun ha => ?_, h5⟩
      have : b 2 = 0 := (mul_eq_zero.1 (show a 5 * b 2 = 0 by linear_combination c4 - a 2 * h5)).resolve_left ha
      exact mul_ne_zero ha b0 (by linear_combination c3 - a 2 * this - a 0 * h5)
  have g : γ = 0 := by linear_combination -c6 + a 4 * b5 + b 4 * a5
  have z2 : a 2 = 0 ∧ b 2 = 0 := by
    rcases mul_eq_zero.1 (show a 2 * b 2 = 0 by linear_combination c3 - a 0 * b5 - b 0 * a5) with h | h
    · exact ⟨h, (mul_eq_zero.1 (show a 0 * b 2 = 0 by linear_combination c2 + g - b 0 * h)).resolve_left a0⟩
    · exact ⟨(mul_eq_zero.1 (show a 2 * b 0 = 0 by linear_combination c2 + g - a 0 * h)).resolve_right b0, h⟩
  exact mul_ne_zero (pow_ne_zero 3 h2) hα
    (by linear_combination c7 + g - a 1 * b5 - b 4 * z2.1 - a 4 * z2.2 - b 1 * a5)

theorem four_le_second (h2 : (2 : K) ≠ 0) (h : TwoRounds p q V) (hd : DoublesLine V) : 4 ≤ n₂ := by
  obtain ⟨a, f, g, ha, hf, hg, top⟩ := h.tops
  obtain ⟨hN, hL, hZ⟩ := hd
  have mN := top _ hN (lineN (X 0) (X 1) (X 2)) (by
    simp only [lineN, map_sub, map_add, map_mul, map_pow, map_ofNat, substZ_x, substZ_n, substZ_l, gr_X]; ring)
  have mL := top _ hL (lineF (X 0) (X 1) (X 2) * X 1) (by
    simp only [lineF, map_add, map_mul, map_pow, substZ_x, substZ_n, substZ_l, gr_X]; ring)
  have mZ := top _ hZ (lineF (X 0) (X 1) (X 2) * X 2) (by
    simp only [lineF, map_add, map_mul, map_pow, substZ_x, substZ_n, substZ_l, gr_X]; ring)
  by_contra hk
  have li : LinearIndependent K (![lineN (X 0) (X 1) (X 2), lineF (X 0) (X 1) (X 2) * X 1,
      lineF (X 0) (X 1) (X 2) * X 2] : Fin 3 → A K) := Fintype.linearIndependent_iff.2 fun c hc i => by
    have E := fun x y z => congrArg (ev x y z) hc
    simp only [Fin.sum_univ_three, Matrix.cons_val, smul_eq_C_mul, lineN, lineF, map_add, map_sub, map_mul, map_pow,
      map_ofNat, map_zero, ev_C, ev_x, ev_n, ev_l] at E
    have z₀ : c 0 = 0 := by linear_combination E 1 0 0
    have z₁ : c 1 = 0 := by linear_combination E 1 1 0 - z₀
    have z₂ : c 2 = 0 := by linear_combination E 1 0 1 - z₀
    fin_cases i
    exacts [z₀, z₁, z₂]
  have fin : FiniteDimensional K (Submodule.span K (Set.range fun j => f j * g j)) :=
    FiniteDimensional.span_of_finite K (Set.finite_range _)
  have le : Submodule.span K (Set.range (![lineN (X 0) (X 1) (X 2), lineF (X 0) (X 1) (X 2) * X 1,
      lineF (X 0) (X 1) (X 2) * X 2] : Fin 3 → A K)) ≤ Submodule.span K (Set.range fun j => f j * g j) :=
    Submodule.span_le.2 (Set.range_subset_iff.2 fun i => by fin_cases i; exacts [mN, mL, mZ])
  have eqN := Submodule.eq_of_le_of_finrank_le le (by
    rw [finrank_span_eq_card li]
    exact (finrank_range_le_card fun j => f j * g j).trans (by simp; omega))
  have hU : Submodule.span K (Set.range a) ≤ quads K := Submodule.span_le.2 (Set.range_subset_iff.2 ha)
  have z : ∀ j, ev 1 0 0 (f j * g j) = 0 := fun j => by
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 (eqN.ge (Submodule.subset_span ⟨j, rfl⟩))
    obtain ⟨u, hu⟩ := hU (hf j)
    obtain ⟨w, hw⟩ := hU (hg j)
    change quad u = _ at hu
    change quad w = _ at hw
    simp only [Fin.sum_univ_three, Matrix.cons_val] at hc
    have c0 := line_no_split h2 (a := u) (b := w) (by rw [hu, hw, ← hc])
    rw [← hc, c0]
    simp [lineF, smul_eq_C_mul, ev_x, ev_n, ev_l]
  obtain ⟨d, hd⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 mN
  have e0 : ev (1 : K) 0 0 (∑ j, d j • (f j * g j)) = 0 := by
    rw [map_sum]
    exact Finset.sum_eq_zero fun j _ => by rw [smul_eq_C_mul, map_mul, z, mul_zero]
  rw [hd] at e0
  simp [lineN, ev_x, ev_n, ev_l] at e0

/-- STATUS: Over any field of characteristic not 2, two rounds of `n₁` and `n₂` products from free `X, L, Z` and a fourth free input
to the results `N₄, f L, f Z` of the line model have `n₁ ≥ 4` and `n₂ ≥ 4`. -/
theorem eight_le_line (h2 : (2 : K) ≠ 0) (h : TwoRounds p q V) (hd : DoublesLine V) : 4 ≤ n₁ ∧ 4 ≤ n₂ :=
  ⟨(four_le_first h2 h hd).1, four_le_second h2 h hd⟩

/-- STATUS: Two rounds of four and six products give the results `N₄, f L, f Z` of the line model. -/
theorem line_ten : ∃ (p : Fin 4 → B K) (q : Fin 6 → B K) (V : Submodule K (B K)), TwoRounds p q V ∧ DoublesLine V := by
  have x := fun i : Fin 4 => X_mem_inputs (K := K) i
  have hY : X 0 + X 2 ∈ inputs K (Fin 4) := add_mem (x 0) (x 2)
  have hM : X 1 + 3 * X 2 ∈ inputs K (Fin 4) := add_mem (x 1) (by simpa using intCast_mul_mem 3 (x 2))
  let p : Fin 4 → B K := ![(X 0 + X 2) * X 2, (X 0 + X 2) * (X 1 + 3 * X 2), X 2 * X 2,
    (X 0 + X 2 + X 2) * (X 0 + X 2 + (X 1 + 3 * X 2))]
  have hp : ∀ i, p i ∈ inputs K (Fin 4) ⊔ Submodule.span K (Set.range p) := fun i =>
    Submodule.mem_sup_right (Submodule.subset_span ⟨i, rfl⟩)
  have hs := sub_mem (sub_mem (hp 3) (hp 0)) (hp 1)
  let q : Fin 6 → B K := ![(p 3 - p 0 - p 1) * (p 3 - p 0 - p 1), p 0 * (p 1 - (2 : ℤ) * p 2), p 2 * p 2,
    p 0 * (p 3 - p 0 - p 1 - (3 : ℤ) * p 0), (p 3 - p 0 - p 1) * (p 1 - p 2), p 0 * (p 0 - (3 : ℤ) * p 1)]
  have hq : ∀ j, q j ∈ inputs K (Fin 4) ⊔ Submodule.span K (Set.range p) ⊔ Submodule.span K (Set.range q) :=
    fun j => Submodule.mem_sup_right (Submodule.subset_span ⟨j, rfl⟩)
  have hZ := sub_mem (hq 3) (hq 2)
  refine ⟨p, q, _, ⟨fun i => ?_, fun j => ?_, rfl⟩, ?_, ?_, ?_⟩
  · fin_cases i
    exacts [⟨_, hY, _, x 2, rfl⟩, ⟨_, hY, _, hM, rfl⟩, ⟨_, x 2, _, x 2, rfl⟩,
      ⟨_, add_mem hY (x 2), _, add_mem hY hM, rfl⟩]
  · fin_cases j
    exacts [⟨_, hs, _, hs, rfl⟩, ⟨_, hp 0, _, sub_mem (hp 1) (intCast_mul_mem 2 (hp 2)), rfl⟩, ⟨_, hp 2, _, hp 2, rfl⟩,
      ⟨_, hp 0, _, sub_mem hs (intCast_mul_mem 3 (hp 0)), rfl⟩, ⟨_, hs, _, sub_mem (hp 1) (hp 2), rfl⟩,
      ⟨_, hp 0, _, sub_mem (hp 0) (intCast_mul_mem 3 (hp 1)), rfl⟩]
  · convert sub_mem (sub_mem (sub_mem (hq 0) (intCast_mul_mem 4 (hq 1))) (intCast_mul_mem 12 (hq 2)))
      (intCast_mul_mem 4 hZ) using 1
    simp only [q, p, lineN, Matrix.cons_val]; push_cast; ring
  · convert sub_mem (add_mem (hq 4) (hq 5)) (intCast_mul_mem 3 hZ) using 1
    simp only [q, p, lineF, Matrix.cons_val]; push_cast; ring
  · convert hZ using 1
    simp only [q, p, lineF, Matrix.cons_val]; push_cast; ring

end NistP.LowerBound.FourSquares
