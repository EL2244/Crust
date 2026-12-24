import NistP.Formulas.LowerBound.GrowthLead
import NistP.Formulas.LowerBound.Reductions

/-!
# Several doublings at once: at least four reductions a doubling, and one or two more

In the model of `NistP.Formulas.LowerBound.Sums` (a step is a sum of products under one reduction, free variables
`X, N, L, Z`, no division) the state after `r ≥ 1` doublings needs at least `4 r + 1` steps without its `Z`, at any polynomial scale,
and `4 r + 2` with it, at any scale that `Z` does not divide. For two doublings these are nine and ten. The known
programs use `5 r` and `6 r`.

**The proof.** After `N = 18 s t`, `L = 54 s² t`, `X = 3 s² + t - c` the targets lead with `s⁴ t²`, `s⁴ t³ c` and `s⁴ t⁶` for the
weights 3, 5, 1 of `s, t, c`, so the sixteen monomials `Nⁱ Lʲ` (`i < 8`, `j < 2`) are independent over `K[X', N', L']`, and `16 ^ r` products of such over the
polynomials in the state after `r` doublings. At scale 1 all these are combinations of monomials `Xᵃ Nᵇ Lᶜ` with `2 a ≤ b`, and the
other monomials add a positive share of `D³` dimensions. At another scale the top parts for the weights 2, 3, 4 leave room
for one more independent value. So `2 ^ k > 16 ^ r` by `ReachSum.growth_le`. At `Z = 0` the step for the last target drops out.

**Not covered.** A fixed curve, a fixed `a`, programs that are right only at points,
longer states, unreduced factors, values handed on unreduced, division, branches; for reductions with `Z`, scales that `Z`
divides.
-/
namespace NistP.LowerBound

open MvPolynomial
open Finsupp (weight)

variable {K : Type*} [Field K]

section Three

local notation "x" => (X 0 : A _)
local notation "n" => (X 1 : A _)
local notation "l" => (X 2 : A _)

/-- The substitution of `X', N', L'` for `X, N, L`. -/
noncomputable def dbl : A K →ₐ[K] A K := aeval ![dblX x n l, dblN x n l, dblL x n l]

theorem dbl_x : dbl (K := K) x = dblX x n l := by simp [dbl]
theorem dbl_n : dbl (K := K) n = dblN x n l := by simp [dbl]
theorem dbl_l : dbl (K := K) l = dblL x n l := by simp [dbl]

theorem lead_of {w : Fin 3 → ℤ} {f r : A K} {k : K} (hk : k ≠ 0) (a b c : ℕ)
    (e : f = C k * x ^ a * n ^ b * l ^ c + r) (hr : r ∈ Fil K w (a * w 0 + b * w 1 + c * w 2 - 1)) :
    Lead w f (ex a b c) := ⟨k, hk, by rwa [monomial_ex, weight_ex, e, add_sub_cancel_left]⟩

theorem Lead.pw {w : Fin 3 → ℤ} {a b c : A K} {m₁ m₂ m₃ : Fin 3 →₀ ℕ} (ha : Lead w a m₁) (hb : Lead w b m₂)
    (hc : Lead w c m₃) (p : ℕ × ℕ × ℕ) : Lead w (pw a b c p) (p.1 • m₁ + p.2.1 • m₂ + p.2.2 • m₃) :=
  ((ha.pow _).mul (hb.pow _)).mul (hc.pow _)

theorem mon_hom {w : Fin 3 → ℤ} {e : ℤ} (k : K) (a b c : ℕ) (h : a * w 0 + b * w 1 + c * w 2 = e) :
    IsWeightedHomogeneous w (C k * x ^ a * n ^ b * l ^ c : A K) e := by
  rw [← monomial_ex]
  exact isWeightedHomogeneous_monomial w _ _ (by rw [weight_ex, h])

theorem dblX_eq : (dblX x n l : A K) = C 1 * x ^ 0 * n ^ 0 * l ^ 2 + C (-2) * x ^ 1 * n ^ 2 * l ^ 0 := by
  simp only [dblX, map_one, map_neg, map_ofNat]; ring

theorem dblN_eq : (dblN x n l : A K) = C 2 * x ^ 0 * n ^ 0 * l ^ 3 + C (-6) * x ^ 1 * n ^ 2 * l ^ 1
    + C 1 * x ^ 0 * n ^ 4 * l ^ 0 := by
  simp only [dblN, map_one, map_neg, map_ofNat]; ring

theorem dblL_eq : (dblL x n l : A K) = C 3 * x ^ 0 * n ^ 0 * l ^ 4 + C (-12) * x ^ 1 * n ^ 2 * l ^ 2
    + C 9 * x ^ 2 * n ^ 4 * l ^ 0 + C 1 * x ^ 0 * n ^ 4 * l ^ 1 := by
  simp only [dblL, dblN, map_one, map_neg, map_ofNat]; ring

/-- The weight for which `N² X` and `L` stay bounded while `X` grows. -/
def level : Fin 3 → ℤ := ![2, -1, 0]

/-- The weights of `X, N, L`. -/
def wt : Fin 3 → ℤ := ![2, 3, 4]

theorem dbl_mem_Fil (f : A K) : dbl f ∈ Fil K level 0 := by
  refine Fil.aeval (fun i => ?_) f
  fin_cases i
  · exact dblX_eq (K := K) ▸ add_mem (mon_mem_Fil _ _ _ _ (by decide)) (mon_mem_Fil _ _ _ _ (by decide))
  · exact dblN_eq (K := K) ▸ add_mem (add_mem (mon_mem_Fil _ _ _ _ (by decide)) (mon_mem_Fil _ _ _ _ (by decide)))
      (mon_mem_Fil _ _ _ _ (by decide))
  · exact dblL_eq (K := K) ▸ add_mem (add_mem (add_mem (mon_mem_Fil _ _ _ _ (by decide))
      (mon_mem_Fil _ _ _ _ (by decide))) (mon_mem_Fil _ _ _ _ (by decide))) (mon_mem_Fil _ _ _ _ (by decide))

theorem hom_pw {a b c : A K} {δ : ℤ} (ha : IsWeightedHomogeneous wt a (δ * 2)) (hb : IsWeightedHomogeneous wt b (δ * 3))
    (hc : IsWeightedHomogeneous wt c (δ * 4)) (p : ℕ × ℕ × ℕ) :
    IsWeightedHomogeneous wt (pw a b c p) (δ * (2 * p.1 + 3 * p.2.1 + 4 * p.2.2)) := by
  have := ((ha.pow p.1).mul (hb.pow p.2.1)).mul (hc.pow p.2.2)
  rwa [show p.1 • (δ * 2) + p.2.1 • (δ * 3) + p.2.2 • (δ * 4) = δ * (2 * p.1 + 3 * p.2.1 + 4 * p.2.2) by
    simp only [nsmul_eq_mul]; ring] at this

theorem hom_dbl {f : A K} {d : ℤ} (h : IsWeightedHomogeneous wt f d) : IsWeightedHomogeneous wt (dbl f) (4 * d) := by
  have hX : IsWeightedHomogeneous wt (dblX x n l : A K) (4 * 2) :=
    dblX_eq (K := K) ▸ (mon_hom _ _ _ _ (by decide)).add (mon_hom _ _ _ _ (by decide))
  have hN : IsWeightedHomogeneous wt (dblN x n l : A K) (4 * 3) :=
    dblN_eq (K := K) ▸ ((mon_hom _ _ _ _ (by decide)).add (mon_hom _ _ _ _ (by decide))).add
      (mon_hom _ _ _ _ (by decide))
  have hL : IsWeightedHomogeneous wt (dblL x n l : A K) (4 * 4) :=
    dblL_eq (K := K) ▸ (((mon_hom _ _ _ _ (by decide)).add (mon_hom _ _ _ _ (by decide))).add
      (mon_hom _ _ _ _ (by decide))).add (mon_hom _ _ _ _ (by decide))
  rw [f.as_sum, map_sum]
  refine IsWeightedHomogeneous.sum _ _ _ fun m hm => ?_
  have hw := h (mem_support_iff.1 hm)
  have em : m = ex (m 0) (m 1) (m 2) := by ext i; fin_cases i <;> simp
  rw [em, weight_ex] at hw
  rw [← mul_one (f.coeff m), ← smul_eq_mul, ← smul_monomial, em, ← pw_X (K := K) (m 0, m 1, m 2), map_smul, map_pw,
    dbl_x, dbl_n, dbl_l, smul_eq_C_mul]
  convert (hom_pw hX hN hL (m 0, m 1, m 2)).C_mul _ using 2
  rw [← hw]; simp [wt]; ring

theorem hom_dbl_pow (r : ℕ) {f : A K} {d : ℤ} (h : IsWeightedHomogeneous wt f d) :
    IsWeightedHomogeneous wt ((dbl ^ r) f) (4 ^ r * d) := by
  induction r with
  | zero => simpa using h
  | succ r ih =>
    rw [pow_succ', AlgHom.mul_apply, pow_succ' (4 : ℤ), mul_assoc]
    exact hom_dbl ih

variable (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
include h2 h3

/-- The sixteen monomials `Nⁱ Lʲ` are independent over the polynomials in `X', N', L'`. -/
theorem freeOver_dbl : FreeOver (dbl (K := K)) fun q : Fin 8 × Fin 2 => n ^ (q.1 : ℕ) * l ^ (q.2 : ℕ) := by
  have nz : ∀ i j : ℕ, (2 : K) ^ i * 3 ^ j ≠ 0 := fun i j => mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ h3)
  let θ : A K →ₐ[K] A K := aeval ![3 * x ^ 2 + n - l, 18 * x * n, 54 * x ^ 2 * n]
  let w : Fin 3 → ℤ := ![3, 5, 1]
  have θx : θ x = 3 * x ^ 2 + n - l := by simp [θ]
  have θn : θ n = 18 * x * n := by simp [θ]
  have θl : θ l = 54 * x ^ 2 * n := by simp [θ]
  have ln : Lead w (θ n) (ex 1 1 0) := lead_of (r := 0) (nz 1 2) 1 1 0
    (by simp only [θn, map_mul, map_pow, map_ofNat]; ring) (zero_mem _)
  have ll : Lead w (θ l) (ex 2 1 0) := lead_of (r := 0) (nz 1 3) 2 1 0
    (by simp only [θl, map_mul, map_pow, map_ofNat]; ring) (zero_mem _)
  have lX : Lead w (θ (dblX x n l)) (ex 4 2 0) := lead_of (nz 2 5) 4 2 0
    (r := C (-648) * x ^ 2 * n ^ 3 * l ^ 0 + C 648 * x ^ 2 * n ^ 2 * l ^ 1)
    (by simp only [dblX, θx, θn, θl, map_sub, map_mul, map_pow, map_neg, map_ofNat]; ring)
    (add_mem (mon_mem_Fil _ _ _ _ (by decide)) (mon_mem_Fil _ _ _ _ (by decide)))
  have lN : Lead w (θ (dblN x n l)) (ex 4 3 1) := lead_of (r := 0) (nz 4 8) 4 3 1
    (by simp only [dblN, θx, θn, θl, map_add, map_sub, map_mul, map_pow, map_ofNat]; ring) (zero_mem _)
  have lL : Lead w (θ (dblL x n l)) (ex 4 6 0) := lead_of (nz 4 10) 4 6 0
    (r := C (-1889568) * x ^ 4 * n ^ 5 * l ^ 1 + C 944784 * x ^ 4 * n ^ 4 * l ^ 2 + C 5668704 * x ^ 6 * n ^ 4 * l ^ 1)
    (by simp only [dblL, dblN, θx, θn, θl, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat]; ring)
    (add_mem (add_mem (mon_mem_Fil _ _ _ _ (by decide)) (mon_mem_Fil _ _ _ _ (by decide)))
      (mon_mem_Fil _ _ _ _ (by decide)))
  refine freeOver_of_linearIndependent (.of_comp θ.toLinearMap (linearIndependent_of_lead (w := w)
    (m := fun q => q.1.1 • ex 4 2 0 + q.1.2.1 • ex 4 3 1 + q.1.2.2 • ex 4 6 0
      + ((q.2.1 : ℕ) • ex 1 1 0 + (q.2.2 : ℕ) • ex 2 1 0)) (fun q => ?_) ?_))
  · simpa only [Function.comp, AlgHom.toLinearMap_apply, map_mul, map_pow, map_pw, dbl_x, dbl_n, dbl_l] using
      (lX.pw lN lL q.1).mul ((ln.pow _).mul (ll.pow _))
  · rintro ⟨⟨a, b, c⟩, i, j⟩ ⟨⟨a', b', c'⟩, i', j'⟩ e
    simp only [smul_ex, ex_add] at e
    obtain ⟨e₁, e₂, e₃⟩ := ex_inj e
    simp only [Prod.mk.injEq, Fin.ext_iff]
    omega

/-- After `r` doublings there are `16 ^ r` independent values. -/
theorem exists_tower (r : ℕ) : ∃ (ι : Type) (_ : Fintype ι) (g : ι → A K) (γ : ι → ℕ), Fintype.card ι = 16 ^ r ∧
    (∀ j, g j ∈ Fil K level 0) ∧ (∀ j, IsWeightedHomogeneous wt (g j) (γ j)) ∧
    LinearIndependent K fun q : (ℕ × ℕ × ℕ) × ι => (dbl ^ r) (pw x n l q.1) * g q.2 := by
  induction r with
  | zero =>
    refine ⟨Unit, inferInstance, fun _ => 1, fun _ => 0, rfl, fun _ => Fil.one,
      fun _ => isWeightedHomogeneous_one K wt, ?_⟩
    simpa [Function.comp_def] using
      (linearIndependent_pw (K := K)).comp (Prod.fst : _ × Unit → _) fun p q e => Prod.ext e rfl
  | succ r ih =>
    obtain ⟨ι, _, g, γ, hc, -, hh, hi⟩ := ih
    have mon : ∀ i j : ℕ, (n ^ i * l ^ j : A K) = C 1 * x ^ 0 * n ^ i * l ^ j := fun i j => by simp
    refine ⟨ι × Fin 8 × Fin 2, inferInstance, fun q => dbl (g q.1) * (n ^ (q.2.1 : ℕ) * l ^ (q.2.2 : ℕ)),
      fun q => 4 * γ q.1 + (3 * q.2.1 + 4 * q.2.2), by simp [hc, pow_succ], fun q => ?_, fun q => ?_, ?_⟩
    · have := Fil.mul (dbl_mem_Fil (g q.1)) (mon_mem_Fil (w := level) (e := 0) (1 : K) 0 q.2.1 q.2.2 (by simp [level]))
      rwa [← mon, add_zero] at this
    · have := (hom_dbl (hh q.1)).mul (mon_hom (w := wt) (1 : K) 0 q.2.1 q.2.2 rfl)
      rw [← mon] at this
      convert this using 1
      simp [wt]; ring
    · convert ((freeOver_dbl h2 h3).linearIndependent hi).comp _ (Equiv.prodAssoc _ ι _).symm.injective using 2 with q
      simp [pow_succ', mul_assoc]

omit h2 h3

/-- `W ^ D` has more than `M` times the dimension of the polynomials of degree `D` in three variables, by a share of it. -/
def Big {R : Type*} [CommRing R] [Algebra K R] (W : Submodule K R) (M : ℕ) : Prop :=
  ∃ d, ∀ m, M * (simplex (2 * m + 1)).card + (simplex m).card ≤ growth W (2 * m + 1 + d)

theorem Big.lt {R : Type*} [CommRing R] [Algebra K R] {W : Submodule K R} {M M' : ℕ} (h : Big W M)
    (h' : ∀ D, growth W D ≤ M' * (simplex D).card) : M < M' := by
  obtain ⟨d, h⟩ := h
  obtain ⟨m, hm⟩ := exists_card_simplex_lt M d
  by_contra hM
  have := Nat.mul_le_mul_right (simplex (2 * m + 1 + d)).card (not_lt.1 hM)
  have := h m
  have := h' (2 * m + 1 + d)
  omega

theorem pw_mul_mem {R : Type*} [CommRing R] [Algebra K R] {W : Submodule K R} (h1 : (1 : R) ∈ W) {a b c G : R}
    {m d : ℕ} (ha : a ∈ W) (hb : b ∈ W) (hc : c ∈ W) {p : ℕ × ℕ × ℕ} (hp : p ∈ simplex m) (hG : G ∈ W ^ d) :
    pw a b c p * G ∈ W ^ (m + d) := by
  rw [pow_add]
  exact Submodule.mul_mem_mul (by
    simpa using pw_mem (k := 1) h1 (by simpa using ha) (by simpa using hb) (by simpa using hc) hp) hG

/-- At scale 1: the monomials of positive level are independent of all that has level at most 0. The ring of values `R`
may be larger, with a family `e` that is independent over `K[X, N, L]`. -/
theorem big_of_level {R : Type*} [CommRing R] [Algebra K R] {W : Submodule K R} (hW : W.FG) (h1 : (1 : R) ∈ W)
    {ψ : A K →ₐ[K] R} {κ : Type} [Fintype κ] [Nonempty κ] {e : κ → R} (he : FreeOver ψ e) {d' : ℕ}
    (hd' : ∀ j, e j ∈ W ^ d') (hin : ∀ i, ψ (X i) ∈ W) {τ : A K →ₐ[K] A K} (hτ : ∀ f, τ f ∈ Fil K level 0)
    (hout : ∀ i, ψ (τ (X i)) ∈ W) {ι : Type} [Fintype ι] {g : ι → A K} (hF : ∀ j, g j ∈ Fil K level 0)
    (hi : LinearIndependent K fun q : (ℕ × ℕ × ℕ) × ι => τ (pw x n l q.1) * g q.2) :
    Big W (Fintype.card ι * Fintype.card κ) := by
  obtain ⟨d, hd⟩ := exists_mem_pow h1 ψ hin g
  refine ⟨d + d', fun m => ?_⟩
  have ind : LinearIndependent K (Sum.elim (fun q : simplex (2 * m + 1) × ι => τ (pw x n l q.1) * g q.2)
      fun p : simplex m => pw x (x * n) l p * x) := by
    refine linearIndependent_sum_of_lead (w := 0) (v := level) LinearMap.id
      (hi.comp (Prod.map Subtype.val id) (Subtype.val_injective.prodMap Function.injective_id))
      (fun q => ?_) (m := fun p => ex (p.1.1 + p.1.2.1 + 1) p.1.2.1 p.1.2.2) (fun p => ?_) ?_ fun p => ?_
    · simpa using Fil.mul (hτ _) (hF q.2)
    · exact lead_of (r := 0) one_ne_zero _ _ _ (by simp [pw]; ring) (zero_mem _)
    · rintro ⟨⟨a, b, c⟩, _⟩ ⟨⟨a', b', c'⟩, _⟩ e
      obtain ⟨e₁, e₂, e₃⟩ := ex_inj e
      simp only [Subtype.mk.injEq, Prod.mk.injEq] at *
      omega
    · rw [weight_ex]; simp [level]; omega
  have := card_le_growth hW (he.linearIndependent ind) (D := 2 * m + 1 + (d + d')) (by
    rintro ⟨⟨p, j⟩ | p, i⟩ <;> rw [← add_assoc, pow_add] <;> refine Submodule.mul_mem_mul ?_ (hd' i)
    · simpa only [Sum.elim_inl, map_mul, map_pw] using pw_mul_mem h1 (hout 0) (hout 1) (hout 2) p.2 (hd j)
    · refine pow_le_pow_of_one_mem h1 (Nat.le_add_right _ d) ?_
      have sq : ∀ {y}, y ∈ W → y ∈ W ^ 2 := fun hy => pow_le_pow_of_one_mem h1 one_le_two (by simpa using hy)
      have xn : ψ x * ψ n ∈ W ^ 2 := by rw [pow_two]; exact Submodule.mul_mem_mul (hin 0) (hin 1)
      rw [pow_succ]
      simpa only [Sum.elim_inr, map_mul, map_pw] using
        Submodule.mul_mem_mul (pw_mem h1 (sq (hin 0)) xn (sq (hin 2)) p.2) (hin 0))
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_coe] at this
  have pos : (simplex m).card * 1 ≤ (simplex m).card * Fintype.card κ := Nat.mul_le_mul_left _ Fintype.card_pos
  rw [add_mul, mul_assoc, mul_comm] at this
  omega

/-- At a scale whose top part has positive weight there is room for one more independent value. -/
theorem big_of_scale {W : Submodule K (A K)} (hW : W.FG) (h1 : (1 : A K) ∈ W) (hin : ∀ i, X i ∈ W)
    {w : Fin 3 → ℤ} {u t : A K} {ω : ℤ} (ht : t ≠ 0) (hT : Top w u t ω) (hω : 0 < ω) {τ : A K →ₐ[K] A K} {δ : ℕ}
    (pos : 0 < δ) (hpw : ∀ p : ℕ × ℕ × ℕ, IsWeightedHomogeneous w (τ (pw x n l p))
      ((δ * (2 * p.1 + 3 * p.2.1 + 4 * p.2.2) : ℕ) : ℤ))
    (hX : u ^ 2 * τ x ∈ W) (hN : u ^ 3 * τ n ∈ W) (hL : u ^ 4 * τ l ∈ W) {ι : Type} [Fintype ι] [Nonempty ι]
    {g : ι → A K} {γ : ι → ℕ} (hh : ∀ j, IsWeightedHomogeneous w (g j) (γ j : ℤ))
    (hi : LinearIndependent K fun q : (ℕ × ℕ × ℕ) × ι => τ (pw x n l q.1) * g q.2) : Big W (Fintype.card ι) := by
  obtain ⟨E, hE⟩ : ∃ E : ℕ × ℕ × ℕ → ℕ, ∀ p, E p = 2 * p.1 + 3 * p.2.1 + 4 * p.2.2 := ⟨_, fun _ => rfl⟩
  simp only [← hE] at hpw
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℕ × ℕ × ℕ, ∀ v, E (β v) = v + 2 :=
    ⟨fun v => (v / 2 + 1 - v % 2, v % 2, 0), fun v => by rw [hE]; simp only; omega⟩
  -- shifts that bring the weights into one window
  obtain ⟨Ω, s, hs⟩ : ∃ (Ω : ℕ) (s : ι → ℕ), ∀ j, γ j / δ + s j = Ω :=
    ⟨∑ j, γ j / δ, fun j => ∑ j, γ j / δ - γ j / δ, fun j => Nat.add_sub_cancel'
      (Finset.single_le_sum (f := fun j => γ j / δ) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))⟩
  let G : Option ι → A K := fun o => o.elim (τ (pw x n l (β (Ω + 1)))) fun j => τ (pw x n l (β (s j))) * g j
  let Γ : Option ι → ℕ := fun o => o.elim δ fun j => γ j % δ
  have hG : ∀ o, IsWeightedHomogeneous w (G o) ((δ * (Ω + 2) + Γ o : ℕ) : ℤ) := by
    rintro (_ | j)
    · have := hpw (β (Ω + 1))
      rwa [hβ, show Ω + 1 + 2 = Ω + 2 + 1 by ring, Nat.mul_succ] at this
    · have := (hpw (β (s j))).mul (hh j)
      rwa [hβ, ← Nat.cast_add, ← Nat.div_add_mod (γ j) δ, ← add_assoc, ← mul_add,
        show s j + 2 + γ j / δ = Ω + 2 by rw [← hs j]; ring] at this
  have lt : ∀ j, Γ (some j) < δ := fun j => Nat.mod_lt _ pos
  have win : ∀ o, Γ o ≤ δ := by
    rintro (_ | j)
    exacts [le_rfl, (lt j).le]
  obtain ⟨d, hd⟩ := exists_mem_pow h1 (AlgHom.id K (A K)) hin G
  refine ⟨d, fun m => ?_⟩
  let P : (simplex (2 * m + 1) × ι) ⊕ simplex m → ℕ × ℕ × ℕ := Sum.elim (fun q => q.1) fun p => p
  let O : (simplex (2 * m + 1) × ι) ⊕ simplex m → Option ι := Sum.elim (fun q => some q.2) fun _ => none
  have ind : LinearIndependent K fun i => u ^ E (P i) * (τ (pw x n l (P i)) * G (O i)) := by
    refine linearIndependent_of_top (fun i => (hT.pow (E (P i))).mul (Top.of_hom ((hpw (P i)).mul (hG (O i)))))
      fun e => ?_
    rcases Set.eq_empty_or_nonempty {i | (E (P i) : ℤ) * ω + (((δ * E (P i) : ℕ) : ℤ)
      + ((δ * (Ω + 2) + Γ (O i) : ℕ) : ℤ)) = e} with h0 | ⟨i₀, hi₀⟩
    · rw [h0]; exact linearIndepOn_empty _ _
    have same : ∀ i, (E (P i) : ℤ) * ω + (((δ * E (P i) : ℕ) : ℤ) + ((δ * (Ω + 2) + Γ (O i) : ℕ) : ℤ)) = e →
        E (P i) = E (P i₀) ∧ Γ (O i) = Γ (O i₀) := fun i hi => by
      have e₁ : (E (P i) : ℤ) * (ω + δ) + Γ (O i) = E (P i₀) * (ω + δ) + Γ (O i₀) := by
        have := hi.trans (Eq.symm hi₀)
        push_cast at this
        linear_combination this
      have w₁ := win (O i)
      have w₂ := win (O i₀)
      have : (E (P i) : ℤ) = E (P i₀) := by
        rcases lt_trichotomy (E (P i) : ℤ) (E (P i₀)) with c | c | c
        · have := mul_le_mul_of_nonneg_right (Int.add_one_le_of_lt c) (show 0 ≤ ω + δ by positivity)
          rw [add_mul, one_mul] at this
          omega
        · exact c
        · have := mul_le_mul_of_nonneg_right (Int.add_one_le_of_lt c) (show 0 ≤ ω + δ by positivity)
          rw [add_mul, one_mul] at this
          omega
      rw [this] at e₁
      omega
    have base : LinearIndepOn K (fun i => τ (pw x n l (P i)) * G (O i)) {i | Γ (O i) = Γ (O i₀)} := by
      rcases i₀ with q₀ | p₀
      · refine ((linearIndepOn_range_iff Sum.inl_injective _).2 ?_).mono ?_
        · have := hi.comp (fun q : simplex (2 * m + 1) × ι => (q.1.1 + β (s q.2), q.2)) (by
            rintro ⟨p, j⟩ ⟨p', j'⟩ e
            obtain ⟨e₁, rfl⟩ := Prod.mk.inj e
            exact Prod.ext (Subtype.val_injective (add_right_cancel e₁)) rfl)
          simp only [Function.comp_def, pw_add, map_mul, mul_assoc] at this
          exact this
        · rintro (q | p) hi
          · exact ⟨q, rfl⟩
          · exact absurd hi (lt _).ne'
      · refine ((linearIndepOn_range_iff Sum.inr_injective _).2 ?_).mono ?_
        · obtain ⟨j⟩ := ‹Nonempty ι›
          refine .of_comp (LinearMap.mulRight K (g j)) ?_
          have := hi.comp (fun p : simplex m => (p.1 + β (Ω + 1), j))
            fun p p' e => Subtype.val_injective (add_right_cancel (Prod.mk.inj e).1)
          simp only [Function.comp_def, pw_add, map_mul] at this
          exact this
        · rintro (q | p) hi
          · exact absurd hi (lt _).ne
          · exact ⟨p, rfl⟩
    have := LinearIndependent.map' (base.mono fun i hi => (same i hi).2) (LinearMap.mulLeft K (t ^ E (P i₀)))
      (LinearMap.ker_eq_bot.2 (mul_right_injective₀ (pow_ne_zero _ ht)))
    refine (linearIndepOn_congr fun i hi => ?_).1 (show LinearIndepOn K
      (fun i => t ^ E (P i₀) * (τ (pw x n l (P i)) * G (O i))) _ from this)
    simp only [(same i hi).1]
  have := card_le_growth hW ind (D := 2 * m + 1 + d) fun i => by
    have hP : P i ∈ simplex (2 * m + 1) := by
      rcases i with q | p
      · exact q.1.2
      · exact mem_simplex.2 ((mem_simplex.1 p.2).trans (by omega))
    convert pw_mul_mem h1 hX hN hL hP (hd (O i)) using 1
    simp only [map_pw, pw, hE, AlgHom.id_apply, map_mul, map_pow]
    ring
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_coe] at this
  rwa [mul_comm] at this

theorem eq_C_of_top {w : Fin 3 → ℤ} (hw : ∀ i, 0 < w i) {u t : A K} {ω : ℤ} (hT : Top w u t ω) (hω : ω ≤ 0) :
    u = C (u.coeff 0) := by
  ext m
  rw [coeff_C]
  split_ifs with e
  · rw [e]
  · refine Fil.coeff_eq_zero hT.mem (lt_of_le_of_lt hω ?_)
    have em : m = ex (m 0) (m 1) (m 2) := by ext i; fin_cases i <;> simp
    by_contra h0
    rw [em, weight_ex] at h0
    have z : ∀ i, (m i : ℤ) * w i ≤ 0 → m i = 0 := fun i hi => by
      by_contra h
      exact absurd (mul_pos (by exact_mod_cast Nat.pos_of_ne_zero h) (hw i)) (not_lt.2 hi)
    have p : ∀ i, 0 ≤ (m i : ℤ) * w i := fun i => mul_nonneg (Int.natCast_nonneg _) (hw i).le
    have p₀ := p 0
    have p₁ := p 1
    have p₂ := p 2
    refine e (by rw [em, z 0 (by omega), z 1 (by omega), z 2 (by omega)]; simp [ex])

theorem mem_of_C_pow_mul {R : Type*} [CommRing R] [Algebra K R] {W : Submodule K R} {c : K} (hc : c ≠ 0) {i : ℕ}
    {y : R} (h : algebraMap K R c ^ i * y ∈ W) : y ∈ W := by
  rwa [← map_pow, ← Algebra.smul_def, Submodule.smul_mem_iff _ (pow_ne_zero i hc)] at h

include h2 h3 in
theorem doublings_three {r : ℕ} (hr : 1 ≤ r) {u : A K} (hu : u ≠ 0) {k : ℕ} {W : Submodule K (A K)}
    (h : ReachSum (inputs K (Fin 3)) k W) (hX : u ^ 2 * (dbl ^ r) x ∈ W) (hN : u ^ 3 * (dbl ^ r) n ∈ W)
    (hL : u ^ 4 * (dbl ^ r) l ∈ W) : 4 * r + 1 ≤ k := by
  obtain ⟨ι, _, g, γ, hc, hF, hh, hi⟩ := exists_tower h2 h3 r
  have h1 := h.base_le one_mem_inputs
  have hin := fun i => h.base_le (X_mem_inputs i)
  have big : Big W (16 ^ r) := by
    obtain ⟨t, ω, ht, hT⟩ := exists_top (w := wt) hu
    rcases le_or_gt ω 0 with hω | hω
    · have e := eq_C_of_top (by decide) hT hω
      have hc0 : u.coeff 0 ≠ 0 := fun h0 => hu (by rw [e, h0, map_zero])
      rw [e] at hX hN hL
      have := big_of_level (h.fg inputs_fg) h1 (ψ := AlgHom.id K _) (e := fun _ : Unit => 1) (d' := 0) (τ := dbl ^ r)
        (fun p hp => funext fun _ => by simpa using hp) (fun _ => by simp [Submodule.one_eq_span]) hin
        (fun f => by
          obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hr
          rw [pow_succ', AlgHom.mul_apply]; exact dbl_mem_Fil _)
        (fun i => by
          fin_cases i
          exacts [mem_of_C_pow_mul hc0 hX, mem_of_C_pow_mul hc0 hN, mem_of_C_pow_mul hc0 hL]) hF hi
      rwa [hc, Fintype.card_unit, mul_one] at this
    · have : Nonempty ι := Fintype.card_pos_iff.1 (by rw [hc]; positivity)
      refine hc ▸ big_of_scale (h.fg inputs_fg) h1 hin ht hT hω (δ := 4 ^ r) (by positivity) (fun p => ?_)
        hX hN hL hh hi
      have := hom_dbl_pow r (hom_pw (δ := 1) (isWeightedHomogeneous_X K wt 0) (isWeightedHomogeneous_X K wt 1)
        (isWeightedHomogeneous_X K wt 2) p)
      rw [one_mul] at this
      exact_mod_cast this
  have := big.lt fun D => (h.growth_le inputs_fg one_mem_inputs D).trans (Nat.mul_le_mul_left _ (growth_inputs D))
  rw [show 16 = 2 ^ 4 by rfl, ← pow_mul] at this
  exact (Nat.pow_lt_pow_iff_right (by omega)).1 this

end Three

/-! ## The state with `Z` -/

/-- One doubling of the state `(X, N, L, Z)`; the last value is `N Z`, which is `Z'` up to its sign. -/
def dblState {R : Type*} [CommRing R] (s : R × R × R × R) : R × R × R × R :=
  (dblX s.1 s.2.1 s.2.2.1, dblN s.1 s.2.1 s.2.2.1, dblL s.1 s.2.1 s.2.2.1, s.2.1 * s.2.2.2)

theorem map_dblState {R S F : Type*} [CommRing R] [CommRing S] [FunLike F R S] [RingHomClass F R S] (φ : F) (r : ℕ)
    (a b c d : R) : dblState^[r] (φ a, φ b, φ c, φ d) = (φ (dblState^[r] (a, b, c, d)).1,
      φ (dblState^[r] (a, b, c, d)).2.1, φ (dblState^[r] (a, b, c, d)).2.2.1, φ (dblState^[r] (a, b, c, d)).2.2.2) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [Function.iterate_succ_apply', ih, dblState, dblX, dblN, dblL, map_add, map_sub, map_mul, map_pow,
      map_ofNat]

theorem dblState_eq_dbl_pow (r : ℕ) (p : A K) : (dblState^[r] (X 0, X 1, X 2, p)).1 = (dbl ^ r) (X 0) ∧
    (dblState^[r] (X 0, X 1, X 2, p)).2.1 = (dbl ^ r) (X 1) ∧
    (dblState^[r] (X 0, X 1, X 2, p)).2.2.1 = (dbl ^ r) (X 2) := by
  induction r with
  | zero => exact ⟨rfl, rfl, rfl⟩
  | succ r ih =>
    simp only [Function.iterate_succ_apply', dblState, ih.1, ih.2.1, ih.2.2, pow_succ, AlgHom.mul_apply, dbl_x, dbl_n,
      dbl_l, dblX, dblN, dblL, map_add, map_sub, map_mul, map_one, map_ofNat, pow_zero, and_self]

local notation "x" => (X 0 : B _)
local notation "n" => (X 1 : B _)
local notation "l" => (X 2 : B _)
local notation "z" => (X 3 : B _)

/-- The state after `r` doublings of free `X, N, L, Z`, at the scale `u`. -/
noncomputable def doublings (u : B K) (r : ℕ) : B K × B K × B K × B K :=
  let s := dblState^[r] (x, n, l, z)
  (u ^ 2 * s.1, u ^ 3 * s.2.1, u ^ 4 * s.2.2.1, u * s.2.2.2)

theorem substZ_doublings (p : A K) (u : B K) (r : ℕ) :
    substZ p (doublings u r).1 = substZ p u ^ 2 * (dbl ^ r) (X 0) ∧
    substZ p (doublings u r).2.1 = substZ p u ^ 3 * (dbl ^ r) (X 1) ∧
    substZ p (doublings u r).2.2.1 = substZ p u ^ 4 * (dbl ^ r) (X 2) := by
  have e := map_dblState (substZ p) r x n l z
  rw [substZ_x, substZ_n, substZ_l, substZ_z] at e
  have e' := dblState_eq_dbl_pow r p
  simp only [e] at e'
  simp only [doublings, map_mul, map_pow, e', and_self]

theorem map_doublings {K' : Type*} [Field K'] (σ : K →+* K') (u : B K) (r : ℕ) :
    doublings (MvPolynomial.map σ u) r = (MvPolynomial.map σ (doublings u r).1, MvPolynomial.map σ (doublings u r).2.1,
      MvPolynomial.map σ (doublings u r).2.2.1, MvPolynomial.map σ (doublings u r).2.2.2) := by
  have e := map_dblState (MvPolynomial.map σ) r x n l z
  simp only [map_X] at e
  simp only [doublings, map_mul, map_pow, e]

theorem doublings_Z {r : ℕ} (hr : 1 ≤ r) (u : B K) : ∃ q, q ≠ 0 ∧ (doublings u r).2.2.2 = u * q * n * z := by
  have fix : ∀ r, dblState^[r] ((0, 1, 0, 1) : K × K × K × K) = (0, 1, 0, 1) := fun r =>
    Function.iterate_fixed (by simp [dblState, dblX, dblN, dblL]) r
  have e := map_dblState (aeval ![(0 : K), 1, 0, 1] : B K →ₐ[K] K) r x n l z
  simp only [aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, fix, Prod.mk.injEq] at e
  obtain ⟨q, hq⟩ : ∃ q, (dblState^[r] (x, n, l, z)).2.2.2 = q * n * (z : B K) := by
    clear e
    induction r, hr using Nat.le_induction with
    | base => exact ⟨1, by simp [dblState]⟩
    | succ r _ ih =>
      obtain ⟨q, hq⟩ := ih
      exact ⟨(dblState^[r] (x, n, l, z)).2.1 * q, by
        rw [Function.iterate_succ_apply', dblState]; simp only [hq, mul_assoc]⟩
  refine ⟨q, fun h0 => ?_, by simp only [doublings, hq, mul_assoc]⟩
  simpa [hq, h0] using e.2.2.2

theorem map_inputs {K' : Type*} [Field K'] (σ : K →+* K') {τ : Type*} :
    ∀ f ∈ inputs K τ, MvPolynomial.map σ f ∈ inputs K' τ := fun f hf => by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    rcases hf with rfl | ⟨i, rfl⟩
    · simpa using one_mem_inputs
    · simpa using X_mem_inputs i
  | zero => simp
  | add f g _ _ hf hg => simpa using Submodule.add_mem _ hf hg
  | smul a f _ hf => simpa [smul_eq_C_mul] using Submodule.smul_mem _ (σ a) hf

section
variable (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) {r : ℕ} (hr : 1 ≤ r) {u : B K} {k : ℕ}
include h2 h3 hr

/-- STATUS: Over any field of characteristic not 2 or 3, a division-free program that computes `X, N, L` of the state
after `r ≥ 1` doublings from free `X, N, L, Z`, at any polynomial scale `u ≠ 0`, needs at least `4 r + 1` reductions,
however many products are added up before each of them. -/
theorem doublings_reductions_le (hu : u ≠ 0)
    (h : k ∈ EnoughSteps [(doublings u r).1, (doublings u r).2.1, (doublings u r).2.2.1]) : 4 * r + 1 ≤ k := by
  obtain ⟨W, hW, hm⟩ := h
  let σ := algebraMap K (AlgebraicClosure K)
  have hσ : Function.Injective σ := σ.injective
  obtain ⟨W', hW', hm'⟩ := hW.map (MvPolynomial.map σ) σ (fun c f => by simp [smul_eq_C_mul]) (map_inputs σ)
  obtain ⟨t, ht⟩ := exists_substZ_C_ne_zero (u := MvPolynomial.map σ u)
    fun h0 => hu (map_injective σ hσ (by simpa using h0))
  obtain ⟨V, hV, hm''⟩ := hW'.subst t
  obtain ⟨eX, eN, eL⟩ := substZ_doublings (C t) (MvPolynomial.map σ u) r
  rw [map_doublings] at eX eN eL
  exact doublings_three (fun h => h2 (hσ (by simpa [map_ofNat] using h))) (fun h => h3 (hσ (by simpa [map_ofNat] using h)))
    hr ht hV (by rw [← eX]; exact hm'' _ (hm' _ (hm _ (by simp)))) (by rw [← eN]; exact hm'' _ (hm' _ (hm _ (by simp))))
    (by rw [← eL]; exact hm'' _ (hm' _ (hm _ (by simp))))

/-- STATUS: With `Z` of that state as a fourth result at least `4 r + 2` reductions, at any scale that `Z` does not
divide. -/
theorem doublings_reductions_le_with_Z (hu : ¬z ∣ u) (h : k ∈ EnoughSteps [(doublings u r).1, (doublings u r).2.1,
    (doublings u r).2.2.1, (doublings u r).2.2.2]) : 4 * r + 2 ≤ k := by
  obtain ⟨W, hW, hm⟩ := h
  have h0 : substZ (C 0) u ≠ 0 := fun h0 => hu (by
    have := z_dvd_sub u
    rw [C_0] at h0
    rwa [h0, map_zero, sub_zero] at this)
  obtain ⟨q, hq, e⟩ := doublings_Z hr u
  obtain ⟨j, V, rfl, hV, hm'⟩ := hW.subst_save 0 (y := u * q * n * z) (e ▸ hm _ (by simp))
    (by rw [totalDegree_mul_nz (mul_ne_zero (fun h => h0 (by simp [h])) hq)]; omega)
    (by rw [map_mul, substZ_z, C_0, mul_zero]; exact zero_mem _)
  obtain ⟨eX, eN, eL⟩ := substZ_doublings (C 0) u r
  exact Nat.succ_le_succ (doublings_three h2 h3 hr h0 hV (by rw [← eX]; exact hm' _ (hm _ (by simp)))
    (by rw [← eN]; exact hm' _ (hm _ (by simp))) (by rw [← eL]; exact hm' _ (hm _ (by simp))))

/-- STATUS: Counted in multiplications, from free `X, N, L, Z`, all four results need at least `4 r + 2` at every polynomial
scale `u ≠ 0`. -/
theorem doublings_products_le (hu : u ≠ 0) (h : k ∈ Enough [(doublings u r).1, (doublings u r).2.1,
    (doublings u r).2.2.1, (doublings u r).2.2.2]) : 4 * r + 2 ≤ k := by
  obtain ⟨W, hW, hm⟩ := h
  let σ := algebraMap K (AlgebraicClosure K)
  have hσ : Function.Injective σ := σ.injective
  obtain ⟨W', hW', hm'⟩ := hW.map (MvPolynomial.map σ) σ (fun c f => by simp [smul_eq_C_mul]) (map_inputs σ)
  obtain ⟨q, hq, e⟩ := doublings_Z hr (MvPolynomial.map σ u)
  obtain ⟨j, V, p, hV, hp, hm'', -, hj⟩ := reduce (u := MvPolynomial.map σ u * q)
    (mul_ne_zero (fun h0 => hu (map_injective σ hσ (by simpa using h0))) hq) hW'
  obtain ⟨eX, eN, eL⟩ := substZ_doublings p (MvPolynomial.map σ u) r
  rw [map_doublings] at eX eN eL e
  have := doublings_three (fun h => h2 (hσ (by simpa [map_ofNat] using h)))
    (fun h => h3 (hσ (by simpa [map_ofNat] using h))) hr (u := substZ p (MvPolynomial.map σ u))
    (fun h0 => hp (by rw [map_mul, h0, zero_mul])) hV.reachSum
    (by rw [← eX]; exact hm'' _ (hm' _ (hm _ (by simp)))) (by rw [← eN]; exact hm'' _ (hm' _ (hm _ (by simp))))
    (by rw [← eL]; exact hm'' _ (hm' _ (hm _ (by simp))))
  have := hj (by rw [← e]; exact hm' _ (hm _ (by simp)))
  omega

end

section
variable (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) {k : ℕ} {x' n' l' : B K} (hx : x' = dblX x n l) (hn : n' = dblN x n l)
  (hl : l' = dblL x n l)
include h2 h3 hx hn hl

/-- STATUS: From free `X, N, L, Z`, at scale 1, two doublings at once need at least nine reductions for `X'', N'', L''`. -/
theorem nine_reductions_le (h : k ∈ EnoughSteps [dblX x' n' l', dblN x' n' l', dblL x' n' l']) : 9 ≤ k :=
  doublings_reductions_le h2 h3 (r := 2) one_le_two one_ne_zero (by simpa [doublings, dblState, hx, hn, hl] using h)

/-- STATUS: From free `X, N, L, Z`, at scale 1, two doublings at once need at least ten reductions for
 `X'', N'', L''` and `N' N Z`. -/
theorem ten_reductions_le (h : k ∈ EnoughSteps [dblX x' n' l', dblN x' n' l', dblL x' n' l', n' * (n * z)]) : 10 ≤ k :=
  doublings_reductions_le_with_Z h2 h3 (r := 2) one_le_two (u := 1) (X_prime.not_dvd_one)
    (by simpa [doublings, dblState, hx, hn, hl] using h)

end

/-- STATUS: `6 r` reductions are enough for `r` doublings, and `5 r` without `Z`. -/
theorem doublings_enough (r : ℕ) :
    6 * r ∈ EnoughSteps [(doublings (1 : B K) r).1, (doublings 1 r).2.1, (doublings 1 r).2.2.1, (doublings 1 r).2.2.2] ∧
    5 * r ∈ EnoughSteps [(doublings (1 : B K) r).1, (doublings 1 r).2.1, (doublings 1 r).2.2.1] := by
  have one : ∀ {j : ℕ} {W : Submodule K (B K)} {a b c : B K}, ReachSum (inputs K (Fin 4)) j W → a ∈ W → b ∈ W → c ∈ W →
      ∃ W', ReachSum (inputs K (Fin 4)) (j + 5) W' ∧ W ≤ W' ∧ dblX a b c ∈ W' ∧ dblN a b c ∈ W' ∧ dblL a b c ∈ W' := by
    intro j W a b c hW ha hb hc
    obtain ⟨V, hV, hX, hN, hL⟩ := five_steps (K := K)
    let φ : B K →ₐ[K] B K := aeval ![a, b, c, 0]
    obtain ⟨W', hW', hm⟩ := hV.map φ.toRingHom id (W₀ := W) (fun c y => by simp) fun f hf =>
      (Submodule.span_le (p := W.comap φ.toLinearMap)).2 (by
        rintro _ (rfl | ⟨i, rfl⟩)
        · simpa using hW.base_le one_mem_inputs
        · fin_cases i <;> simp [φ, ha, hb, hc]) hf
    have join : ∀ {i : ℕ} {U : Submodule K (B K)}, ReachSum W i U → ReachSum (inputs K (Fin 4)) (j + i) U :=
      fun h => by
        induction h with
        | base => exact hW
        | step _ hw ih => exact ih.step hw
    exact ⟨W', join hW', hW'.base_le, by simpa [φ, dblX, map_ofNat] using hm _ hX,
      by simpa [φ, dblN, map_ofNat] using hm _ hN, by simpa [φ, dblL, dblN, map_ofNat] using hm _ hL⟩
  simp only [EnoughSteps, doublings, one_pow, one_mul, Set.mem_setOf_eq, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq]
  induction r with
  | zero => exact ⟨⟨_, .base, X_mem_inputs _, X_mem_inputs _, X_mem_inputs _, X_mem_inputs _⟩,
      ⟨_, .base, X_mem_inputs _, X_mem_inputs _, X_mem_inputs _⟩⟩
  | succ r ih =>
    obtain ⟨⟨W, hW, ha, hb, hc, hd⟩, ⟨V, hV, ha', hb', hc'⟩⟩ := ih
    rw [Function.iterate_succ_apply']
    obtain ⟨W', hW', le, hX, hN, hL⟩ := one hW ha hb hc
    obtain ⟨V', hV', -, hX', hN', hL'⟩ := one hV ha' hb' hc'
    exact ⟨⟨_, hW'.step (Submodule.mul_mem_mul (le hb) (le hd)), Submodule.mem_sup_left hX, Submodule.mem_sup_left hN,
      Submodule.mem_sup_left hL, new_mem _ _⟩, ⟨V', hV', hX', hN', hL'⟩⟩

end NistP.LowerBound
