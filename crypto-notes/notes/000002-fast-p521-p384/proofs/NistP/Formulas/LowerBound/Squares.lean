import NistP.Formulas.LowerBound.SquaresForms

/-!
# How many of the multiplications of a doubling can be squarings

One doubling of a run, without `Z'`, goes from free `X, N, L` and `g = N²` to `X', N', L'` and `g' = N'²`; we call this a period. A
program of `m` general multiplications and `s` squarings for it has `m + s ≥ 6` and `2 m + s ≥ 8`. The second bound excludes 1M + 5S, 6S and
7S, and the forms 2M + 4S, 1M + 6S and 8S meet it. Factors may be inhomogeneous and of any degree. A constant scale changes
nothing, since the known values form a subspace.

**The proof.** Give `X, N, L` the degrees `2, 1, 2`. The polynomials of degree at most two are the inputs, and the results lead
with `X'`, `L D`, `D (L² - g X)` and `L² D²` in the degrees `4, 6, 8, 12`, where `X' = L² - 2 g X`, `D = L² - 3 g X` and `L² - g X` are
irreducible. The dimensions of the spaces of leading forms add up to the number of steps at most. So five steps leave room
for one more form, and seven for three; a product is a difference of two squares, so seven squarings are the case to exclude.
In each case we exhibit a subspace that holds the inputs, is closed under the steps of the program, and lacks `g'`.

**Not covered.** Scales that are not constant, a fixed `a` or curve, other states, several doublings together, division,
branches, tables.
-/
namespace NistP.LowerBound

open MvPolynomial Module

variable {K : Type*} [Field K]

local notation "x" => (X 0 : A _)
local notation "n" => (X 1 : A _)
local notation "l" => (X 2 : A _)

namespace Squares

variable {U W : Submodule K (A K)} {k d e : ℕ} {r : A K → A K → Prop} {f g h t u : A K}

theorem Le_mul' {v : A K} {c : ℕ} (hu : u ∈ Le d) (hv : v ∈ Le e) (hc : c = d + e := by norm_num) : u * v ∈ Le c :=
  hc ▸ Le_mul hu hv

theorem co_mul' {v : A K} (c : ℕ) (hu : u ∈ Le d) (hv : v ∈ Le e) (hc : c = d + e := by norm_num) :
    co c (u * v) = co d u * co e v := hc ▸ co_mul hu hv

theorem mul_top' {v : A K} (c : ℕ) (hu : u ∈ Le d) (hv : v ∈ Le e) (h : u * v ∈ U) (hc : c = d + e := by norm_num) :
    co d u * co e v ∈ Top U c := hc ▸ mul_top hu hv h

theorem down' (c : ℕ) (hu : u ∈ Le c) (h : co c u = 0) (hc : c = d + 1 := by norm_num) : u ∈ Le d := by
  subst hc; exact down hu h

theorem unit {S : Submodule K (A K)} {c : K} (hc : c ≠ 0) (h : C c * u ∈ S) : u ∈ S := by
  rwa [← smul_eq_C_mul, Submodule.smul_mem_iff _ hc] at h

theorem C_mul_mem {S : Submodule K (A K)} (c : K) (h : u ∈ S) : C c * u ∈ S := smul_eq_C_mul u c ▸ S.smul_mem c h

theorem co_C_mul (c : K) : co d (C c * u) = C c * co d u := by rw [← smul_eq_C_mul, map_smul, smul_eq_C_mul]

theorem mem_step' : u ∈ W ⊔ Submodule.span K {f} ↔ ∃ c : K, ∃ v ∈ W, u = C c * f + v := by
  simp only [mem_step, smul_eq_C_mul]

theorem exists_deg (hu : u ∈ Le d) (u0 : u ≠ 0) : ∃ e ≤ d, u ∈ Le e ∧ co e u ≠ 0 := by
  induction d with
  | zero =>
    obtain ⟨c, rfl⟩ := eq_C hu
    exact ⟨0, le_rfl, hu, by simpa [co_C] using u0⟩
  | succ d ih =>
    by_cases h : co (d + 1) u = 0
    · obtain ⟨e, he, h⟩ := ih (down hu h)
      exact ⟨e, by omega, h⟩
    · exact ⟨_, le_rfl, hu, h⟩

theorem C_le (c : K) : (C c : A K) ∈ Le d := Le_mono (Nat.zero_le d) (Hom.C c).le

/-- The difference `(F + h)² - F²`. -/
theorem shift {F : A K} (c : ℕ) (hF : F ∈ Le d) (hh : h ∈ Le e) (hU : h * (C 2 * F + h) ∈ U)
    (he : e < d := by norm_num) (hc : c = e + d := by norm_num) : co e h * (C 2 * co d F) ∈ Top U c := by
  subst hc
  have := mul_top hh (add_mem (C_mul_mem 2 hF) (Le_mono he.le hh)) hU
  rwa [map_add, co_C_mul, hh d he, add_zero] at this

/-- The products of inputs that `U` holds. -/
noncomputable def first (r : A K → A K → Prop) (U : Submodule K (A K)) : Submodule K (A K) :=
  Le 2 ⊔ Submodule.span K {p | ∃ f ∈ Le 2, ∃ g ∈ Le 2, r f g ∧ f * g ∈ U ∧ p = f * g}

theorem first_le {S : Submodule K (A K)} (h₀ : Le 2 ≤ S)
    (h : ∀ f ∈ Le 2, ∀ g ∈ Le 2, r f g → f * g ∈ U → f * g ∈ S) : first r U ≤ S :=
  sup_le h₀ (Submodule.span_le.2 (by rintro _ ⟨f, hf, g, hg, hr, hU, rfl⟩; exact h f hf g hg hr hU))

theorem mem_first (hf : f ∈ Le 2) (hg : g ∈ Le 2) (hr : r f g) (hU : f * g ∈ U) : f * g ∈ first r U :=
  Submodule.mem_sup_right (Submodule.subset_span ⟨f, hf, g, hg, hr, hU, rfl⟩)

theorem first_Le : first r U ≤ Le 4 := first_le (Le_mono (by norm_num)) fun _ hf _ hg _ _ => Le_mul' hf hg

theorem first_top (S : Submodule K (A K))
    (h : ∀ f ∈ Le 2, ∀ g ∈ Le 2, r f g → f * g ∈ U → co 2 f * co 2 g ∈ S) (hu : u ∈ first r U) : co 4 u ∈ S :=
  first_le (S := S.comap (co 4)) (fun v hv => by rw [Submodule.mem_comap, hv 4 (by norm_num)]; exact S.zero_mem)
    (fun f hf g hg hr hU => by rw [Submodule.mem_comap, co_mul' 4 hf hg]; exact h f hf g hg hr hU) hu

/-- A space of values that ends a period after `k` steps. -/
structure Ctx (r : A K → A K → Prop) (k : ℕ) (U : Submodule K (A K)) : Prop where
  h2 : (2 : K) ≠ 0
  h3 : (3 : K) ≠ 0
  built : Built r (period K) k U
  ends : EndsPeriod U

theorem prime_D (h3 : (3 : K) ≠ 0) : Prime (P 3 : A K) := prime_P h3

theorem three_ne_one (h2 : (2 : K) ≠ 0) : (3 : K) ≠ 1 := fun h => h2 (by linear_combination h)

theorem lD_ne : (l * P 3 : A K) ≠ 0 := mul_ne_zero (X_ne_zero _) (P_ne _)

theorem DE_ne : (P 3 * P 1 : A K) ≠ 0 := mul_ne_zero (P_ne _) (P_ne _)

theorem co_g : co 12 (dblN x n l ^ 2 : A K) = C (2 * 2) * (l * P 3 * (l * P 3)) := by
  rw [pow_two, co_mul' 12 N_le N_le, co_N]
  simp only [map_mul]
  simp
  ring

theorem g_le : (dblN x n l ^ 2 : A K) ∈ Le 12 := pow_two (dblN x n l : A K) ▸ Le_mul' N_le N_le

namespace Ctx
variable (H : Ctx r k U)
include H

theorem le : Le 2 ≤ U := period_eq (K := K) ▸ H.built.le

theorem budget : τ U 3 + τ U 4 + τ U 5 + τ U 6 + τ U 7 + τ U 8 + τ U 9 + τ U 10 + τ U 12 + τ U 16 + τ U 32 ≤ k := by
  have := H.built.fin
  have h₁ := sum_τ H.le 30
  have h₂ := H.built.rank
  rw [period_eq] at h₂
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.reduceAdd] at h₁
  omega

theorem top4 : P 2 ∈ Top U 4 := by
  have e : (dblX x n l : A K) = P 2 := by simp only [dblX, P, map_ofNat]
  have := top_mem (e ▸ H.ends.1 : P 2 ∈ U) (hom_P 2).le
  rwa [(hom_P (2 : K)).co, ite_eq_left rfl] at this

theorem top6 : l * P 3 ∈ Top U 6 := unit H.h2 (by simpa [co_N] using top_mem H.ends.2.1 N_le)

theorem top8 : P 3 * P 1 ∈ Top U 8 := unit H.h3 (by simpa [co_L] using top_mem H.ends.2.2.1 L_le)

theorem top12 : l * P 3 * (l * P 3) ∈ Top U 12 :=
  unit (mul_ne_zero H.h2 H.h2) (co_g (K := K) ▸ top_mem H.ends.2.2.2 g_le)

theorem pos : 1 ≤ τ U 4 ∧ 1 ≤ τ U 6 ∧ 1 ≤ τ U 8 ∧ 1 ≤ τ U 12 :=
  have := H.built.fin
  ⟨top_pos H.top4 (P_ne _), top_pos H.top6 lD_ne, top_pos H.top8 DE_ne, top_pos H.top12 (mul_ne_zero lD_ne lD_ne)⟩

theorem zero (h : τ U d = 0) (ht : t ∈ Top U d) : t = 0 := have := H.built.fin; top_zero h ht

theorem dvd6 (h : τ U 6 ≤ 1) (ht : t ∈ Top U 6) : P 3 ∣ t := by
  have := H.built.fin
  obtain ⟨c, rfl⟩ := top_one h H.top6 lD_ne ht
  exact ((dvd_refl _).mul_left _).mul_left _

theorem dvd12 (h : τ U 12 ≤ 1) (ht : t ∈ Top U 12) : P 3 ∣ t := by
  have := H.built.fin
  obtain ⟨c, rfl⟩ := top_one h H.top12 (mul_ne_zero lD_ne lD_ne) ht
  exact (((dvd_refl _).mul_left _).mul_left _).mul_left _

theorem g_not (hd : d < 12) : (dblN x n l ^ 2 : A K) ∉ Le d := fun h =>
  mul_ne_zero (C_ne_zero.2 (mul_ne_zero H.h2 H.h2)) (mul_ne_zero lD_ne lD_ne) (co_g.symm.trans (h 12 hd))

/-- A space that holds the inputs and not `g'` misses a product of two of its members. -/
theorem escape (h₀ : Le 2 ≤ W) (hg : dblN x n l ^ 2 ∉ W) :
    ∃ f ∈ W, ∃ g ∈ W, r f g ∧ f ∈ U ∧ g ∈ U ∧ f * g ∈ U ∧ f * g ∉ W := by
  by_contra hc
  push Not at hc
  exact hg (H.built.gen W (period_eq (K := K) ▸ h₀) hc H.ends.2.2.2)

theorem not_DE (ht : Hom 4 t) (t0 : t ≠ 0) : ¬P 3 * P 1 ∣ t * t := fun h => by
  obtain ⟨a, rfl⟩ := eq_of_dvd ht (((prime_D H.h3).dvd_or_dvd ((dvd_mul_right _ _).trans h)).elim id id)
  have a0 : a ≠ 0 := fun h0 => t0 (by simp [h0])
  rw [show C a * P 3 * (C a * P 3) = P 3 * (C (a * a) * P 3 : A K) by rw [map_mul]; ring,
    mul_dvd_mul_iff_left (P_ne _), ((mul_ne_zero a0 a0).isUnit.map C).dvd_mul_left] at h
  exact P_not_dvd (three_ne_one H.h2).symm h

/-- A product of degree `4 + 2` leads with `D` times `L`, and the term `g²` of `N'` brings in a third form of degree four. -/
theorem pair {p : A K} (hpU : p ∈ U) (hp : p ∈ Le 4) (hh : h ∈ Le 2) (hU : p * h ∈ U) (p0 : co 4 p ≠ 0)
    (h0 : co 2 h ≠ 0) (τ5 : τ U 5 = 0) (τ6 : τ U 6 ≤ 1) :
    P 3 ∣ co 4 p ∧ 3 ≤ τ U 4 ∧ (τ U 4 ≤ 3 → ∀ t ∈ Top U 4, ev 1 0 0 t = 0) := by
  have := H.built.fin
  obtain ⟨a, ha⟩ := top_one τ6 H.top6 lD_ne (mul_top' 6 hp hh hU)
  have hd : P 3 ∣ co 4 p := ((prime_D H.h3).dvd_or_dvd (H.dvd6 τ6 (mul_top' 6 hp hh hU))).resolve_right
    (not_dvd _ (hom_co 2 h) (by norm_num) h0)
  obtain ⟨c, hc⟩ := eq_of_dvd (hom_co 4 p) hd
  have c0 : c ≠ 0 := fun h0 => p0 (by simp [hc, h0])
  have hl : C c * co 2 h = C a * l := mul_left_cancel₀ (P_ne 3) (by rw [hc] at ha; linear_combination ha)
  have a0 : a ≠ 0 := fun e => mul_ne_zero (C_ne_zero.2 c0) h0 (by simp [hl, e])
  have ev0 : ∀ a b, ev a b 0 (co 2 h) = 0 := fun a b => by
    simpa [ev_C, ev_l, c0] using congrArg (ev a b 0) hl
  have yU : C 2 * (p * h) - C a * dblN x n l ∈ U := sub_mem (C_mul_mem _ hU) (C_mul_mem _ H.ends.2.1)
  have y5 : C 2 * (p * h) - C a * dblN x n l ∈ Le 5 :=
    down' 6 (sub_mem (C_mul_mem _ (Le_mul' hp hh)) (C_mul_mem _ N_le)) (by
      rw [map_sub, co_C_mul, co_C_mul, co_mul' 6 hp hh, ha, co_N]; simp; ring)
  have e5 := H.zero τ5 (top_mem yU y5)
  have m4 := top_mem yU (down' (d := 4) 5 y5 e5)
  obtain ⟨⟨c₀, h₀⟩, ⟨b, h₁⟩, -⟩ := co_low h
  simp only [map_sub, co_C_mul, co_N] at e5 m4
  simp only [co_mul_sum, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    Nat.reduceSub, Nat.reduceAdd, hh 3 (by norm_num), hh 4 (by norm_num), hh 5 (by norm_num), hp 5 (by norm_num), h₀, h₁,
    hc] at e5 m4
  obtain rfl : b = 0 := by
    have := congrArg (ev 1 1 0) e5
    simp only [map_sub, map_add, map_mul, ev_C, ev_n, ev_P, ev0] at this
    simpa [H.h2, H.h3, c0] using this
  have mD : P 3 ∈ Top U 4 := unit c0 (hc ▸ top_mem hpU hp)
  have mR : C 2 * (co 2 p * co 2 h) - C a * n ^ 4 ∈ Top U 4 := by
    convert sub_mem m4 (C_mul_mem (2 * c * c₀) mD) using 1
    simp; ring
  have li : LinearIndependent K ![P 2, P 3, C 2 * (co 2 p * co 2 h) - C a * n ^ 4] := by
    rw [Fintype.linearIndependent_iff]
    intro w hw
    simp only [Fin.sum_univ_three, Matrix.cons_val, smul_eq_C_mul] at hw
    have w2 : w 2 = 0 := by
      have := congrArg (ev 0 1 0) hw
      simp only [map_sub, map_add, map_mul, map_pow, ev_C, ev_n, ev_P, ev0] at this
      simpa [a0] using this
    have := P_indep (a := w 0) (b := w 1) (c := 2) (c' := 3) (fun h => one_ne_zero (by linear_combination -h : (1 : K) = 0))
      (by simpa [w2] using hw)
    intro i
    fin_cases i
    exacts [this.1, this.2, w2]
  obtain ⟨h₁, h₂⟩ := indep_le li (fun i => by fin_cases i; exacts [H.top4, mD, mR])
  refine ⟨hd, h₁, fun h t ht => ?_⟩
  obtain ⟨w, rfl⟩ := h₂ h t ht
  simp only [Fin.sum_univ_three, Matrix.cons_val, smul_eq_C_mul, map_sub, map_add, map_mul, map_pow, ev_C, ev_n,
    ev_P, ev0]
  ring

/-- A product of degree `4 + 4` cannot lead with `D (L² - g X)` if there is no other form of degree six, and those of degree seven
are multiples of `D` that can be taken away. -/
theorem not_four_four (hf : f ∈ Le 4) (hg : g ∈ Le 4) (hU : f * g ∈ U) {a : K} (a0 : a ≠ 0)
    (ha : co 4 f * co 4 g = C a * (P 3 * P 1)) (hd : P 3 ∣ co 4 f) (τ6 : τ U 6 ≤ 1)
    (h7 : ∀ y ∈ U, y ∈ Le 7 → ∃ z ∈ U, z ∈ Le 7 ∧ co 7 z = co 7 y ∧ co 6 z = 0 ∧ P 3 ∣ co 7 y) : False := by
  have := H.built.fin
  obtain ⟨c, hc⟩ := eq_of_dvd (hom_co 4 f) hd
  have c0 : c ≠ 0 := fun h0 => mul_ne_zero (C_ne_zero.2 a0) DE_ne (by rw [← ha]; simp [hc, h0])
  have hE : C c * co 4 g = C a * P 1 := mul_left_cancel₀ (P_ne 3) (by rw [hc] at ha; linear_combination ha)
  have yU : C 3 * (f * g) - C a * dblL x n l ∈ U := sub_mem (C_mul_mem _ hU) (C_mul_mem _ H.ends.2.2.1)
  have y7 : C 3 * (f * g) - C a * dblL x n l ∈ Le 7 :=
    down' 8 (sub_mem (C_mul_mem _ (Le_mul' hf hg)) (C_mul_mem _ L_le)) (by
      rw [map_sub, co_C_mul, co_C_mul, co_mul' 8 hf hg, ha, co_L]; simp; ring)
  obtain ⟨z, zU, z7, ez, z6, s, e7⟩ := h7 _ yU y7
  obtain ⟨b, e6⟩ := top_one τ6 H.top6 lD_ne (top_mem (sub_mem yU zU)
    (down' (d := 6) 7 (sub_mem y7 z7) (by rw [map_sub, ez, sub_self])))
  simp only [map_sub, co_C_mul, co_L, z6] at e7 e6
  simp only [co_mul_sum, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    Nat.reduceSub, Nat.reduceAdd, hf 5 (by norm_num), hf 6 (by norm_num), hf 7 (by norm_num), hg 5 (by norm_num),
    hg 6 (by norm_num), hg 7 (by norm_num), hc] at e7 e6
  norm_num at e7 e6
  have f3 : co 3 f = 0 := by
    by_contra h0
    have : P 3 ∣ co 3 f * (C a * P 1) := (H.h3.isUnit.map C).dvd_mul_left.1
      ⟨C c * s - C 3 * (C c * C c * co 3 g), by rw [← hE]; linear_combination C c * e7⟩
    rcases (prime_D H.h3).dvd_or_dvd this with h | h
    · exact not_dvd _ (hom_co 3 f) (by norm_num) h0 h
    · exact P_not_dvd (three_ne_one H.h2) ((a0.isUnit.map C).dvd_mul_left.1 h)
  let ψ : A K →ₐ[K] Polynomial K := aeval ![0, 1, Polynomial.X]
  have ψP : ∀ c, ψ (P c) = Polynomial.X ^ 2 := fun c => by simp [ψ, P]
  have e : C 3 * (co 2 f * (C a * P 1) + C c * C c * P 3 * co 2 g) - C c * C a * (l * n ^ 4)
      = C c * C b * (l * P 3) := by
    rw [← hE]; rw [f3] at e6; linear_combination C c * e6
  have e' := congrArg ψ e
  simp only [map_sub, map_add, map_mul, map_pow, ψP, algHom_C, Polynomial.algebraMap_eq] at e'
  simp only [ψ, aeval_X, Matrix.cons_val] at e'
  have e'' : Polynomial.X * (Polynomial.C 3 * (ψ (co 2 f) * Polynomial.C a + Polynomial.C c * Polynomial.C c
      * ψ (co 2 g)) - Polynomial.C c * Polynomial.C b * Polynomial.X) = Polynomial.C c * Polynomial.C a :=
    mul_left_cancel₀ Polynomial.X_ne_zero (by linear_combination e')
  exact mul_ne_zero c0 a0 (by simpa using (congrArg (Polynomial.eval 0) e'').symm)

end Ctx

/-- Five multiplications are not enough. -/
theorem not_five (H : Ctx (K := K) (fun _ _ => True) 5 U) : False := by
  have := H.built.fin
  have B := H.budget
  obtain ⟨p4, p6, p8, p12⟩ := H.pos
  have low : ∀ {t s : A K} {d e} (c : K), c ≠ 0 → Hom d t → Hom e s → d < 4 → e < 4 → t ≠ 0 → s ≠ 0 →
      ¬P c ∣ t * s := fun c hc ht hs hd he t0 s0 h =>
    ((prime_P hc).dvd_or_dvd h).elim (not_dvd c ht hd t0) (not_dvd c hs he s0)
  have four : τ U 4 ≤ 1 → ∀ t ∈ Top U 4, P 2 ∣ t := fun h t ht => by
    obtain ⟨c, rfl⟩ := top_one h H.top4 (P_ne _) ht
    exact (dvd_refl _).mul_left _
  obtain ⟨f, hf, g, hg, -, fU, gU, hU, hn⟩ := H.escape (W := first (fun _ _ => True) U) le_sup_left
    fun h => H.g_not (by norm_num) (first_Le h)
  have extra : 2 ≤ τ U 3 + τ U 4 := by
    by_contra hc
    have le : first (fun _ _ => True) U ≤ Le 2 := first_le le_rfl fun a ha b hb _ hU => by
      have z : co 2 a * co 2 b = 0 := by
        by_contra h0
        exact low 2 H.h2 (hom_co 2 a) (hom_co 2 b) (by norm_num) (by norm_num) (left_ne_zero_of_mul h0)
          (right_ne_zero_of_mul h0) (four (by omega) _ (mul_top' 4 ha hb hU))
      have h3 : a * b ∈ Le 3 := down' 4 (Le_mul' ha hb) ((co_mul' 4 ha hb).trans z)
      exact down' 3 h3 (H.zero (by omega) (top_mem hU h3))
    exact hn (mem_first (le hf) (le hg) trivial hU)
  obtain ⟨i, hi, fi, f0⟩ := exists_deg (first_Le hf) (by rintro rfl; simp at hn)
  obtain ⟨j, hj, gj, g0⟩ := exists_deg (first_Le hg) (by rintro rfl; simp at hn)
  wlog hij : j ≤ i generalizing f g i j
  · exact this g hg f hf gU fU (mul_comm f g ▸ hU) (mul_comm f g ▸ hn) j hj gj g0 i hi fi f0 (by omega)
  have i3 : 3 ≤ i := by
    by_contra hc
    exact hn (mem_first (Le_mono (by omega) fi) (Le_mono (by omega) gj) trivial hU)
  have j1 : 1 ≤ j := by
    by_contra hc
    obtain ⟨c, rfl⟩ := eq_C (Le_mono (by omega) gj)
    exact hn (mul_comm f _ ▸ C_mul_mem c hf)
  have tm := mul_top fi gj hU
  have tp := top_pos tm (mul_ne_zero f0 g0)
  have fp := top_pos (top_mem fU fi) f0
  interval_cases i <;> interval_cases j <;> norm_num at tp tm
  · exact low 2 H.h2 (hom_co 3 f) (hom_co 1 g) (by norm_num) (by norm_num) f0 g0 (four (by omega) _ tm)
  · omega
  · exact low 3 H.h3 (hom_co 3 f) (hom_co 3 g) (by norm_num) (by norm_num) f0 g0 (H.dvd6 (by omega) tm)
  · omega
  · have := (H.pair fU fi gj hU f0 g0 (by omega) (by omega)).2.1
    omega
  · omega
  · obtain ⟨a, ha⟩ := top_one (by omega) H.top8 DE_ne tm
    have a0 : a ≠ 0 := fun h0 => mul_ne_zero f0 g0 (by simp [ha, h0])
    have h7 : ∀ y ∈ U, y ∈ Le 7 → ∃ z ∈ U, z ∈ Le 7 ∧ co 7 z = co 7 y ∧ co 6 z = 0 ∧ P 3 ∣ co 7 y := fun y yU y7 => by
      have := H.zero (by omega) (top_mem yU y7)
      exact ⟨0, zero_mem _, zero_mem _, by simp [this], by simp, by simp [this]⟩
    rcases (prime_D H.h3).dvd_or_dvd (ha ▸ (dvd_mul_right _ _).mul_left _ : P 3 ∣ co 4 f * co 4 g) with h | h
    · exact H.not_four_four fi gj hU a0 ha h (by omega) h7
    · exact H.not_four_four gj fi (mul_comm f g ▸ hU) a0 (mul_comm (co 4 f) _ ▸ ha) h (by omega) h7

/-! ## Seven squares are not enough -/

theorem sq_zero (H : Ctx r k U) {c : ℕ} (hf : f ∈ Le d) (hU : f * f ∈ U) (h : τ U c = 0)
    (hc : c = d + d := by norm_num) : co d f = 0 :=
  mul_self_eq_zero.1 (H.zero h (mul_top' c hf hf hU hc))

/-- The case that the first square of degree eight leads with the square of a form `t` prime to `D`, and that the squares
of inputs add nothing else. -/
theorem case_one (H : Ctx Eq k U) {F : A K} (FU : F ∈ U) (F4 : F ∈ Le 4) (FF : F * F ∈ U) (nd : ¬P 3 ∣ co 4 F)
    (hA : ∀ f ∈ Le 2, f * f ∈ U → f * f ∈ Le 2 ⊔ Submodule.span K {F})
    (B : τ U 5 + τ U 6 + τ U 9 + τ U 10 + τ U 12 + τ U 16 + τ U 32 ≤ 3) : False := by
  have := H.built.fin
  obtain ⟨-, p6, -, p12⟩ := H.pos
  have t0 : co 4 F ≠ 0 := fun h => nd (h ▸ dvd_zero _)
  have pD := prime_D H.h3
  have two : (C 2 : A K) * co 4 F ≠ 0 := mul_ne_zero (C_ne_zero.2 H.h2) t0
  have nd2 : ¬P 3 ∣ C 2 * co 4 F := fun h => nd ((H.h2.isUnit.map C).dvd_mul_left.1 h)
  have ndm : ∀ {m : A K}, Hom 2 m → P 3 ∣ m * (C 2 * co 4 F) → m = 0 := fun hm h => by
    by_contra h0
    exact (pD.dvd_or_dvd h).elim (not_dvd _ hm (by norm_num) h0) nd2
  set W₂ := Le 2 ⊔ Submodule.span K {F}
  set W₃ := W₂ ⊔ Submodule.span K {F * F}
  have l₂ : W₂ ≤ Le 4 := sup_le (Le_mono (by norm_num)) ((Submodule.span_singleton_le_iff_mem _ _).2 F4)
  have u₂ : W₂ ≤ U := sup_le H.le ((Submodule.span_singleton_le_iff_mem _ _).2 FU)
  have FF8 : F * F ∈ Le 8 := Le_mul' F4 F4
  have l₃ : W₃ ≤ Le 8 := sup_le (l₂.trans (Le_mono (by norm_num))) ((Submodule.span_singleton_le_iff_mem _ _).2 FF8)
  have F₂ : F ∈ W₂ := new_mem _ _
  have o₂ : ∀ {v}, v ∈ Le 2 → v ∈ W₂ := fun h => Submodule.mem_sup_left h
  have const : ∀ h ∈ Le 0, h * (C 2 * F + h) ∈ W₂ := fun h hh => by
    obtain ⟨c, rfl⟩ := eq_C hh
    exact C_mul_mem _ (add_mem (C_mul_mem _ F₂) (o₂ (C_le c)))
  -- squares of members of `W₂`
  have core : ∀ W, W₃ ≤ W → (∀ h ∈ Le 2, h * (C 2 * F + h) ∈ U → h * (C 2 * F + h) ∈ W) →
      ∀ f ∈ W₂, f * f ∈ U → f * f ∈ W := fun W le hW f hf hU => by
    obtain ⟨c, v, hv, rfl⟩ := mem_step'.1 hf
    by_cases c0 : c = 0
    · subst c0
      rw [map_zero, zero_mul, zero_add] at hU ⊢
      exact le (Submodule.mem_sup_left (hA v hv hU))
    obtain ⟨h, rfl⟩ : ∃ h, v = C c * h := ⟨C c⁻¹ * v, by rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ c0]; simp⟩
    have e : (C c * F + C c * h) * (C c * F + C c * h) = C (c * c) * (F * F + h * (C 2 * F + h)) := by
      simp only [map_mul, map_ofNat]; ring
    rw [e] at hU ⊢
    have hy := (add_mem_cancel_left FF).1 (unit (mul_ne_zero c0 c0) hU)
    exact C_mul_mem _ (add_mem (le (new_mem _ _)) (hW h (unit c0 hv) hy))
  -- a space `W₃ + ⟨z⟩` with `z` of degree five or six
  have fin : ∀ (z : A K) (e : ℕ), 4 < e → e < 8 → z ∈ Le e → τ U 16 = 0 →
      (∀ c : K, C c * co e z * (C c * co e z) ∈ Top U (e + e) → c = 0) →
      (∀ h ∈ Le 2, h * (C 2 * F + h) ∈ U → h * (C 2 * F + h) ∈ W₃ ⊔ Submodule.span K {z}) → False :=
    fun z e e4 e8 hz τ16 hc hW => by
      have le : W₃ ⊔ Submodule.span K {z} ≤ Le 8 :=
        sup_le l₃ ((Submodule.span_singleton_le_iff_mem _ _).2 (Le_mono e8.le hz))
      obtain ⟨f, hf, _, -, rfl, -, -, hU, hn⟩ := H.escape (W := W₃ ⊔ Submodule.span K {z})
        (fun _ h => Submodule.mem_sup_left (Submodule.mem_sup_left (o₂ h))) fun h => H.g_not (by norm_num) (le h)
      have z8 := sq_zero H (le hf) hU τ16
      obtain ⟨c₁, w, hw, rfl⟩ := mem_step'.1 hf
      obtain ⟨c₂, v, hv, rfl⟩ := mem_step'.1 hw
      rw [map_add, map_add, co_C_mul, co_C_mul, hz 8 e8, l₂ hv 8 (by norm_num), co_mul' 8 F4 F4] at z8
      obtain rfl : c₂ = 0 := by simpa [t0] using z8
      rw [map_zero, zero_mul, zero_add] at hU hn
      have fe : C c₁ * z + v ∈ Le e := add_mem (C_mul_mem _ hz) (Le_mono e4.le (l₂ hv))
      have := mul_top fe fe hU
      rw [map_add, co_C_mul, l₂ hv e e4, add_zero] at this
      obtain rfl := hc _ this
      rw [map_zero, zero_mul, zero_add] at hU hn
      exact hn (core _ le_sup_left hW v hv hU)
  have o₃ : ∀ {z v}, v ∈ W₂ → v ∈ W₃ ⊔ Submodule.span K {z} := fun h =>
    Submodule.mem_sup_left (Submodule.mem_sup_left h)
  by_cases τ5 : τ U 5 = 0
  swap
  · refine fin (n * F) 5 (by norm_num) (by norm_num) (Le_mul' hom_n.le F4) (by omega) (fun c hc => ?_)
      fun h hh hU => ?_
    · have := mul_self_eq_zero.1 (H.zero (d := 5 + 5) (by norm_num; omega) hc)
      rw [co_mul' 5 hom_n.le F4, hom_n.co] at this
      simpa [t0] using this
    · have h1 : h ∈ Le 1 := down' 2 hh (ndm (hom_co 2 h) (H.dvd6 (by omega) (shift 6 F4 hh hU)))
      obtain ⟨c, hc⟩ := eq_C (sub_co (d := 0) h1)
      obtain ⟨-, ⟨b, hb⟩, -⟩ := co_low h
      rw [Nat.zero_add, hb] at hc
      have : h * (C 2 * F + h) = C (2 * b) * (n * F) + (C (2 * c) * F + h * h) := by
        simp only [map_mul, ← hc]; ring
      rw [this]
      exact add_mem (C_mul_mem _ (new_mem _ _)) (o₃ (add_mem (C_mul_mem _ F₂) (o₂ (Le_mul' h1 h1))))
  have one : ∀ {h v}, h ∈ Le 1 → v ∈ Le 4 → h * (C 2 * F) + v ∈ U → h ∈ Le 0 := fun {h v} hh hv hU => by
    have m := Le_mul' (c := 5) hh (C_mul_mem 2 F4)
    have := H.zero τ5 (top_mem hU (add_mem m (Le_mono (by norm_num) hv)))
    rw [map_add, hv 5 (by norm_num), add_zero, co_mul' 5 hh (C_mul_mem 2 F4), co_C_mul] at this
    exact down' 1 hh ((mul_eq_zero.1 this).resolve_right two)
  by_cases hx : ∃ h₀ ∈ Le 2, h₀ * (C 2 * F + h₀) ∈ U ∧ co 2 h₀ ≠ 0
  · obtain ⟨h₀, hh₀, U₀, m0⟩ := hx
    have s₀ := shift 6 F4 hh₀ U₀
    obtain ⟨τ6, sp⟩ := top_two H.top6 lD_ne s₀ fun h => m0 (ndm (hom_co 2 h₀) ((dvd_mul_left _ _).trans h))
    have p4 : C 2 * F + h₀ ∈ Le 4 := add_mem (C_mul_mem _ F4) (Le_mono (by norm_num) hh₀)
    refine fin (h₀ * (C 2 * F + h₀)) 6 (by norm_num) (by norm_num) (Le_mul' hh₀ p4) (by omega) (fun c hc => ?_)
      fun h hh hU => ?_
    · by_contra c0
      rw [co_mul' 6 hh₀ p4, map_add, co_C_mul, hh₀ 4 (by norm_num), add_zero] at hc
      exact m0 (ndm (hom_co 2 h₀) ((c0 |> Ne.isUnit |>.map C).dvd_mul_left.1
        ((pD.dvd_or_dvd (H.dvd12 (by omega) hc)).elim id id)))
    · obtain ⟨a, b, e⟩ := sp (by omega) _ (shift 6 F4 hh hU)
      have h1 : h - C b * h₀ ∈ Le 1 := down' 2 (sub_mem hh (C_mul_mem _ hh₀)) (ndm (hom_co 2 _)
        ⟨C a * l, by rw [map_sub, co_C_mul]; linear_combination e⟩)
      have hd := sub_mem hU (C_mul_mem b U₀)
      obtain ⟨c, hc⟩ := eq_C (one h1 (v := h * h - C b * (h₀ * h₀))
        (sub_mem (Le_mul' hh hh) (C_mul_mem _ (Le_mul' hh₀ hh₀))) (by convert hd using 1; ring))
      obtain rfl : h = C b * h₀ + C c := by rw [← hc]; ring
      have e₁ : (C b * h₀ + C c) * (C 2 * F + (C b * h₀ + C c)) = C b * (h₀ * (C 2 * F + h₀))
          + (C (b * b - b) * (h₀ * h₀) + (C (2 * c) * F + (C (2 * b * c) * h₀ + C (c * c)))) := by
        simp only [map_mul, map_sub, map_ofNat]; ring
      have m : C (2 * c) * F + (C (2 * b * c) * h₀ + C (c * c)) ∈ W₂ :=
        add_mem (C_mul_mem _ F₂) (o₂ (add_mem (C_mul_mem _ hh₀) (C_le _)))
      rw [e₁] at hU ⊢
      have hs := (add_mem_cancel_right (u₂ m)).1 ((add_mem_cancel_left (C_mul_mem b U₀)).1 hU)
      refine add_mem (C_mul_mem _ (new_mem _ _)) (o₃ (add_mem ?_ m))
      by_cases b0 : b * b - b = 0
      · simp [b0]
      · exact C_mul_mem _ (hA h₀ hh₀ (unit b0 hs))
  push Not at hx
  have hW : ∀ W, W₃ ≤ W → ∀ f ∈ W₂, f * f ∈ U → f * f ∈ W := fun W le => core W le fun h hh hU =>
    le (Submodule.mem_sup_left (const h (one (down' 2 hh (hx h hh hU)) (Le_mul' (c := 4) hh hh)
      (by convert hU using 1; ring))))
  obtain ⟨G, hG, _, -, rfl, -, -, GG, hn⟩ := H.escape (W := W₃) (fun _ h => Submodule.mem_sup_left (o₂ h))
    fun h => H.g_not (by norm_num) (l₃ h)
  have G8 := l₃ hG
  obtain ⟨c, c0, tG, dG⟩ : ∃ c : K, c ≠ 0 ∧ co 8 G = C c * (co 4 F * co 4 F) ∧ G - C c * (F * F) ∈ W₂ := by
    obtain ⟨c, v, hv, rfl⟩ := mem_step'.1 hG
    refine ⟨c, ?_, ?_, by simpa using hv⟩
    · rintro rfl
      rw [map_zero, zero_mul, zero_add] at GG hn
      exact hn (hW _ le_rfl v hv GG)
    · rw [map_add, co_C_mul, l₂ hv 8 (by norm_num), add_zero, co_mul' 8 F4 F4]
  have g0 : co 8 G ≠ 0 := by simp [tG, c0, t0]
  have twoG : (C 2 : A K) * co 8 G ≠ 0 := mul_ne_zero (C_ne_zero.2 H.h2) g0
  have τ16 := top_pos (mul_top' 16 G8 G8 GG) (mul_ne_zero g0 g0)
  have GG16 : G * G ∈ Le 16 := Le_mul' G8 G8
  have lead : ∀ {a : K} {w}, w ∈ W₃ → co 16 (C a * (G * G) + w) = 0 → a = 0 := fun hw h => by
    rw [map_add, co_C_mul, l₃ hw 16 (by norm_num), add_zero, co_mul' 16 G8 G8] at h
    simpa [g0] using h
  obtain ⟨f, hf, _, -, rfl, -, -, hU, hn⟩ := H.escape (W := W₃ ⊔ Submodule.span K {G * G})
    (fun _ h => o₃ (o₂ h)) fun h => by
      obtain ⟨a, w, hw, e⟩ := mem_step'.1 h
      obtain rfl := lead hw (e ▸ g_le 16 (by norm_num))
      rw [map_zero, zero_mul, zero_add] at e
      exact H.g_not (by norm_num) (e ▸ l₃ hw)
  obtain ⟨a, w, hw, rfl⟩ := mem_step'.1 hf
  obtain rfl := lead hw (sq_zero H (c := 32) (add_mem (C_mul_mem _ GG16) (Le_mono (by norm_num) (l₃ hw))) hU (by omega))
  rw [map_zero, zero_mul, zero_add] at hU hn
  obtain ⟨a, v, hv, rfl⟩ := mem_step'.1 hw
  by_cases a0 : a = 0
  · subst a0
    rw [map_zero, zero_mul, zero_add] at hU hn
    exact hn (hW _ le_sup_left v hv hU)
  obtain ⟨h, hh, e⟩ : ∃ h ∈ W₂, C a * (F * F) + v = C (a / c) * (G + h) := by
    refine ⟨C (c / a) * v - (G - C c * (F * F)), sub_mem (C_mul_mem _ hv) dG, ?_⟩
    have e₁ : (C (a / c) : A K) * C c = C a := by rw [← map_mul, div_mul_cancel₀ _ c0]
    have e₂ : (C (a / c) : A K) * C (c / a) = 1 := by rw [← map_mul, div_mul_div_cancel₀ c0, div_self a0, map_one]
    linear_combination -(F * F) * e₁ - v * e₂
  have ac := div_ne_zero a0 c0
  have e' : C (a / c) * (G + h) * (C (a / c) * (G + h)) = C (a / c * (a / c)) * (G * G + h * (C 2 * G + h)) := by
    simp only [map_mul, map_ofNat]; ring
  rw [e, e'] at hU hn
  have hy := (add_mem_cancel_left GG).1 (unit (mul_ne_zero ac ac) hU)
  have h2 : h ∈ Le 2 := by
    obtain ⟨b, v, hv, rfl⟩ := mem_step'.1 hh
    have := H.dvd12 (by omega) (shift 12 G8 (l₂ hh) hy)
    rw [map_add, co_C_mul, hv 4 (by norm_num), add_zero, tG] at this
    by_cases b0 : b = 0
    · simpa [b0] using hv
    rcases pD.dvd_or_dvd this with h | h
    · exact absurd ((b0 |> Ne.isUnit |>.map C).dvd_mul_left.1 h) nd
    · exact absurd ((pD.dvd_or_dvd ((c0.isUnit.map C).dvd_mul_left.1
        ((H.h2.isUnit.map C).dvd_mul_left.1 h))).elim id id) nd
  have h1 : h ∈ Le 1 := down' 2 h2 ((mul_eq_zero.1 (H.zero (by omega) (shift 10 G8 h2 hy))).resolve_right twoG)
  obtain ⟨b, rfl⟩ := eq_C (down' 1 h1 ((mul_eq_zero.1 (H.zero (by omega) (shift 9 G8 h1 hy))).resolve_right twoG))
  exact hn (C_mul_mem _ (add_mem (new_mem _ _) (Submodule.mem_sup_left
    (C_mul_mem _ (add_mem (C_mul_mem _ hG) (Submodule.mem_sup_left (o₂ (C_le b))))))))

variable [IsAlgClosed K]

theorem prop_of_sq {t s : A K} {b : K} (h : t * t = C b * (s * s)) : ∃ β, t = C β * s := by
  obtain ⟨β, rfl⟩ := IsAlgClosed.exists_eq_mul_self b
  have : (t - C β * s) * (t + C β * s) = 0 := by rw [map_mul] at h; linear_combination h
  rcases mul_eq_zero.1 this with h | h
  · exact ⟨β, sub_eq_zero.1 h⟩
  · exact ⟨-β, by rw [map_neg]; linear_combination h⟩

theorem split_DE (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) {t s : A K} (ht : Hom 4 t) (hs : Hom 4 s) {a b : K}
    (h : t * t = C a * (P 3 * P 1) + C b * (s * s)) (hn : ¬∃ β, t = C β * s) :
    ∃ β u w : K, β ≠ 0 ∧ t - C β * s = C u * P 3 ∧ t + C β * s = C w * P 1 := by
  have a0 : a ≠ 0 := by rintro rfl; exact hn (prop_of_sq (by simpa using h))
  obtain ⟨β, rfl⟩ := IsAlgClosed.exists_eq_mul_self b
  have aux : ∀ β : K, (t - C β * s) * (t + C β * s) = C a * (P 3 * P 1) → P 3 ∣ t - C β * s →
      ∃ β u w : K, β ≠ 0 ∧ t - C β * s = C u * P 3 ∧ t + C β * s = C w * P 1 := fun β e hd => by
    obtain ⟨u, hu⟩ := eq_of_dvd (ht.sub (hs.C_mul β)) hd
    have u0 : u ≠ 0 := fun h0 => mul_ne_zero (C_ne_zero.2 a0) DE_ne (by rw [← e]; simp [hu, h0])
    have e' : t + C β * s = C (a / u) * P 1 := mul_left_cancel₀ (mul_ne_zero (C_ne_zero.2 u0) (P_ne 3)) (by
      have : (C u : A K) * C (a / u) = C a := by rw [← map_mul, mul_div_cancel₀ _ u0]
      rw [← hu, e, hu]; linear_combination -(P 3 * P 1) * this)
    refine ⟨β, u, a / u, ?_, hu, e'⟩
    rintro rfl
    exact u0 (P_indep (a := u) (b := -(a / u)) (three_ne_one h2) (by
      rw [map_neg, ← hu, neg_mul, ← e']; simp)).1
  have e : (t - C β * s) * (t + C β * s) = C a * (P 3 * P 1) := by rw [map_mul] at h; linear_combination h
  rcases (prime_D h3).dvd_or_dvd (e ▸ (dvd_mul_right _ _).mul_left _ : P 3 ∣ (t - C β * s) * (t + C β * s)) with hd | hd
  · exact aux β e hd
  · exact aux (-β) (by rw [map_neg]; linear_combination e) (by simpa using hd)

/-- The case that there are two more forms of degree three or four and one of degree eight. -/
theorem case_two (H : Ctx Eq k U) {F : A K} (hF : F ∈ first Eq U) (FF : F * F ∈ U) (t0 : co 4 F ≠ 0)
    (τ4 : τ U 4 ≤ 3) (τ5 : τ U 5 = 0) (τ6 : τ U 6 ≤ 1) (τ7 : τ U 7 = 0) (τ8 : τ U 8 ≤ 2) (τ16 : τ U 16 = 0) :
    False := by
  have := H.built.fin
  have pD := prime_D H.h3
  have F4 := first_Le hF
  have FU : F ∈ U := first_le H.le (fun _ _ _ _ _ h => h) hF
  have sp := (top_two H.top8 DE_ne (mul_top' 8 F4 F4 FF) (H.not_DE (hom_co 4 F) t0)).2 τ8
  -- two squares with the same leading form differ by a constant
  have same : ∀ {f g}, f ∈ U → g ∈ U → f ∈ Le 4 → g ∈ Le 4 → f * f ∈ U → g * g ∈ U → co 4 f = co 4 g →
      co 4 g ≠ 0 → f - g ∈ Le 0 := fun {f g} fU gU f4 g4 ff gg e g0 => by
    have two : (C 2 : A K) * co 4 g ≠ 0 := mul_ne_zero (C_ne_zero.2 H.h2) g0
    have hy : (f - g) * (C 2 * g + (f - g)) ∈ U := by
      convert sub_mem ff gg using 1; simp only [map_ofNat]; ring
    have h3 : f - g ∈ Le 3 := down' 4 (sub_mem f4 g4) (by rw [map_sub, e, sub_self])
    have h2 : f - g ∈ Le 2 := down' 3 h3 ((mul_eq_zero.1 (H.zero τ7 (shift 7 g4 h3 hy))).resolve_right two)
    have h1 : f - g ∈ Le 1 := down' 2 h2 (by
      by_contra h0
      have tp : co 4 (C 2 * g + (f - g)) = C 2 * co 4 g := by rw [map_add, co_C_mul, h2 4 (by norm_num), add_zero]
      obtain ⟨hd, -, hz⟩ := H.pair (add_mem (C_mul_mem 2 gU) (sub_mem fU gU))
        (add_mem (C_mul_mem 2 g4) (Le_mono (by norm_num) h2)) h2 (mul_comm (f - g) _ ▸ hy) (tp ▸ two) h0 τ5 τ6
      rw [tp, (H.h2.isUnit.map C).dvd_mul_left] at hd
      obtain ⟨a, b, e⟩ := sp _ (mul_top' 8 g4 g4 gg)
      have b0 : b ≠ 0 := by
        rintro rfl
        exact H.not_DE (hom_co 4 g) g0 ⟨C a, by simpa [mul_comm] using e⟩
      have : P 3 ∣ C b * (co 4 F * co 4 F) := by
        rw [← sub_eq_of_eq_add' e]
        exact dvd_sub (hd.mul_left _) ((dvd_mul_right _ _).mul_left _)
      obtain ⟨c, hc⟩ := eq_of_dvd (hom_co 4 F)
        ((pD.dvd_or_dvd ((b0.isUnit.map C).dvd_mul_left.1 this)).elim id id)
      let ψ : A K →ₗ[K] K := (aeval ![1, 1, 0]).toLinearMap - (aeval ![0, 1, 0]).toLinearMap
      have : co 4 F ∈ LinearMap.ker ψ := first_top _ (by
        rintro u hu _ - rfl hU
        have z := hz τ4 _ (mul_top' 4 hu hu hU)
        obtain ⟨-, -, a₁, a₂, a₃, e⟩ := co_low u
        rw [e] at z ⊢
        simp only [map_add, map_mul, map_pow, ev_C, ev_x, ev_n, ev_l] at z
        obtain rfl : a₁ = 0 := by simpa using z
        simp [ψ]) hF
      rw [hc] at this t0
      simp [ψ, P, H.h3] at this
      simp [this] at t0)
    exact down' 1 h1 ((mul_eq_zero.1 (H.zero τ5 (shift 5 g4 h1 hy))).resolve_right two)
  have closed : ∀ G, G ∈ U → G ∈ Le 4 → G * G ∈ U →
      (∀ a b : K, C b * (co 4 G * co 4 G) + C a * (co 4 F * co 4 F) = 0 → C b * (G * G) + C a * (F * F) = 0) →
      (∀ f ∈ U, f ∈ Le 4 → f * f ∈ U → ∃ β, co 4 f = C β * co 4 F ∨ co 4 f = C β * co 4 G) → False :=
    fun G GU G4 GG ind all => by
      have le : Le 4 ⊔ Submodule.span K {F * F} ⊔ Submodule.span K {G * G} ≤ Le 8 :=
        sup_le (sup_le (Le_mono (by norm_num)) ((Submodule.span_singleton_le_iff_mem _ _).2 (Le_mul' F4 F4)))
          ((Submodule.span_singleton_le_iff_mem _ _).2 (Le_mul' G4 G4))
      have o : ∀ {v}, v ∈ Le 4 → v ∈ Le 4 ⊔ Submodule.span K {F * F} ⊔ Submodule.span K {G * G} := fun h =>
        Submodule.mem_sup_left (Submodule.mem_sup_left h)
      obtain ⟨f, hf, _, -, rfl, fU, -, hU, hn⟩ := H.escape
        (W := Le 4 ⊔ Submodule.span K {F * F} ⊔ Submodule.span K {G * G})
        (fun _ h => o (Le_mono (by norm_num) h)) fun h => H.g_not (by norm_num) (le h)
      have f4 : f ∈ Le 4 := by
        have z8 := sq_zero H (le hf) hU τ16
        obtain ⟨b, w, hw, rfl⟩ := mem_step'.1 hf
        obtain ⟨a, v, hv, rfl⟩ := mem_step'.1 hw
        rw [map_add, map_add, co_C_mul, co_C_mul, hv 8 (by norm_num), add_zero, co_mul' 8 F4 F4,
          co_mul' 8 G4 G4] at z8
        rwa [← add_assoc, ind a b z8, zero_add]
      by_cases f0 : co 4 f = 0
      · have f3 : f ∈ Le 3 := down' 4 f4 f0
        have f2 : f ∈ Le 2 := down' 3 f3 (by
          by_contra h0
          exact not_dvd _ (hom_co 3 f) (by norm_num) h0
            ((pD.dvd_or_dvd (H.dvd6 τ6 (mul_top' 6 f3 f3 hU))).elim id id))
        exact hn (o (Le_mul' f2 f2))
      have last : ∀ {E} (β : K), E ∈ U → E ∈ Le 4 → E * E ∈ U → co 4 f = C β * co 4 E →
          E * E ∈ Le 4 ⊔ Submodule.span K {F * F} ⊔ Submodule.span K {G * G} → False := fun {E} β EU E4 EE e m => by
        have sq : C β * E * (C β * E) = C (β * β) * (E * E) := by rw [map_mul]; ring
        obtain ⟨c, hc⟩ := eq_C (same fU (C_mul_mem β EU) f4 (C_mul_mem β E4) hU (sq ▸ C_mul_mem _ EE)
          (by rw [co_C_mul, e]) (by rwa [co_C_mul, ← e]))
        obtain rfl : f = C β * E + C c := by rw [← hc]; ring
        refine hn ?_
        convert add_mem (C_mul_mem (β * β) m) (o (add_mem (C_mul_mem (2 * β * c) E4) (C_le (c * c)))) using 1
        simp only [map_mul, map_ofNat]; ring
      obtain ⟨β, e | e⟩ := all f fU f4 hU
      exacts [last β FU F4 FF e (Submodule.mem_sup_left (new_mem _ _)), last β GU G4 GG e (new_mem _ _)]
  by_cases hx : ∃ G ∈ U, G ∈ Le 4 ∧ G * G ∈ U ∧ ¬∃ β, co 4 G = C β * co 4 F
  · obtain ⟨G, GU, G4, GG, hn⟩ := hx
    refine closed G GU G4 GG (fun a b e => ?_) fun f fU f4 ff => ?_
    · obtain rfl : b = 0 := by
        by_contra b0
        refine hn (prop_of_sq (b := -a / b) (mul_left_cancel₀ (C_ne_zero.2 b0) ?_))
        have : (C b : A K) * C (-a / b) = -C a := by rw [← map_mul, mul_div_cancel₀ _ b0, map_neg]
        linear_combination e - co 4 F * co 4 F * this
      obtain rfl : a = 0 := by simpa [t0] using e
      simp
    · by_cases hf : ∃ β, co 4 f = C β * co 4 F
      · exact hf.imp fun _ => .inl
      obtain ⟨a, b, e⟩ := sp _ (mul_top' 8 G4 G4 GG)
      obtain ⟨a', b', e'⟩ := sp _ (mul_top' 8 f4 f4 ff)
      obtain ⟨β, u, w, β0, e₁, e₂⟩ := split_DE H.h2 H.h3 (hom_co 4 G) (hom_co 4 F) e hn
      obtain ⟨β', u', w', -, e₃, e₄⟩ := split_DE H.h2 H.h3 (hom_co 4 f) (hom_co 4 F) e' hf
      obtain ⟨i₁, i₂⟩ := P_indep (a := β * u' - β' * u) (b := β' * w - β * w') (three_ne_one H.h2) (by
        simp only [map_sub, map_mul]
        linear_combination C β' * e₁ - C β' * e₂ - C β * e₃ + C β * e₄)
      refine ⟨β' / β, .inr (mul_left_cancel₀ (C_ne_zero.2 (mul_ne_zero H.h2 β0)) ?_)⟩
      have j₁ := congrArg (C : K →+* A K) i₁
      have j₂ := congrArg (C : K →+* A K) i₂
      have j₃ : (C β : A K) * C (β' / β) = C β' := by rw [← map_mul, mul_div_cancel₀ _ β0]
      simp only [map_sub, map_mul, map_zero, map_ofNat] at j₁ j₂ ⊢
      linear_combination C β * e₃ + C β * e₄ - C β' * e₁ - C β' * e₂ + P 3 * j₁ - P 1 * j₂ - 2 * co 4 G * j₃
  · push Not at hx
    refine closed 0 (zero_mem _) (zero_mem _) (by simp) (fun a b e => ?_) fun f fU f4 ff =>
      (hx f fU f4 ff).imp fun _ => .inl
    obtain rfl : a = 0 := by simpa [t0] using e
    simp

theorem not_seven (H : Ctx (K := K) Eq 7 U) : False := by
  have := H.built.fin
  have B := H.budget
  have pD := prime_D H.h3
  obtain ⟨p4, p6, p8, p12⟩ := H.pos
  obtain ⟨F, hF, _, -, rfl, FU, -, FF, hn⟩ := H.escape (W := first Eq U) le_sup_left
    fun h => H.g_not (by norm_num) (first_Le h)
  have F4 := first_Le hF
  have nq : ∀ {m : A K} (c : K), c ≠ 0 → Hom 2 m → m ≠ 0 → ¬P c ∣ m * m := fun c hc hm m0 h =>
    not_dvd c hm (by norm_num) m0 (((prime_P hc).dvd_or_dvd h).elim id id)
  obtain ⟨a, ha, aa, a0⟩ : ∃ a ∈ Le 2, a * a ∈ U ∧ co 2 a ≠ 0 := by
    by_contra hc
    push Not at hc
    have le : first Eq U ≤ Le 2 := first_le le_rfl (by
      rintro a ha _ - rfl hU
      have := down' (d := 1) 2 ha (hc a ha hU)
      exact Le_mul' this this)
    exact hn (mem_first (le hF) (le hF) rfl FF)
  obtain ⟨τ4, sp4⟩ := top_two H.top4 (P_ne _) (mul_top' 4 ha ha aa) (nq 2 H.h2 (hom_co 2 a) a0)
  by_cases t0 : co 4 F = 0
  · -- a square of degree six
    have F3 : F ∈ Le 3 := down' 4 F4 t0
    have s0 : co 3 F ≠ 0 := fun h => hn (mem_first (down' 3 F3 h) (down' 3 F3 h) rfl FF)
    have nd : ¬P 3 ∣ co 3 F * co 3 F := fun h =>
      not_dvd _ (hom_co 3 F) (by norm_num) s0 ((pD.dvd_or_dvd h).elim id id)
    have τ3 := top_pos (top_mem FU F3) s0
    have τ6 := (top_two H.top6 lD_ne (mul_top' 6 F3 F3 FF) fun h => nd ((dvd_mul_left _ _).trans h)).1
    have le : Le 5 ⊔ Submodule.span K {F * F} ≤ Le 6 :=
      sup_le (Le_mono (by norm_num)) ((Submodule.span_singleton_le_iff_mem _ _).2 (Le_mul' F3 F3))
    obtain ⟨f, hf, _, -, rfl, fU, -, hU, hn⟩ := H.escape (W := Le 5 ⊔ Submodule.span K {F * F})
      ((Le_mono (by norm_num)).trans le_sup_left) fun h => H.g_not (by norm_num) (le h)
    have f5 : f ∈ Le 5 := by
      have := (pD.dvd_or_dvd (H.dvd12 (by omega) (mul_top' 12 (le hf) (le hf) hU))).elim id id
      obtain ⟨c, v, hv, rfl⟩ := mem_step'.1 hf
      rw [map_add, co_C_mul, hv 6 (by norm_num), add_zero, co_mul' 6 F3 F3] at this
      by_cases c0 : c = 0
      · simpa [c0] using hv
      · exact absurd ((c0 |> Ne.isUnit |>.map C).dvd_mul_left.1 this) nd
    have f4 : f ∈ Le 4 := down' 5 f5 (H.zero (by omega) (top_mem fU f5))
    have f3 : f ∈ Le 3 := down' 4 f4 (by
      by_contra h0
      obtain ⟨c, hc⟩ := top_one (by omega) H.top8 DE_ne (mul_top' 8 f4 f4 hU)
      exact H.not_DE (hom_co 4 f) h0 (hc ▸ dvd_mul_left _ _))
    obtain ⟨β, hβ⟩ := top_one (by omega) (top_mem FU F3) s0 (top_mem fU f3)
    refine hn (mem_step'.2 ⟨β * β, f * f - C (β * β) * (F * F), down' 6 (sub_mem (Le_mul' f3 f3)
      (C_mul_mem _ (Le_mul' F3 F3))) ?_, by ring⟩)
    rw [map_sub, co_C_mul, co_mul' 6 f3 f3, co_mul' 6 F3 F3, hβ, map_mul]; ring
  have τ8 := (top_two H.top8 DE_ne (mul_top' 8 F4 F4 FF) (H.not_DE (hom_co 4 F) t0)).1
  by_cases hc : 3 ≤ τ U 3 + τ U 4
  · exact case_two H hF FF t0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have all : ∀ f ∈ Le 2, f * f ∈ U → ∃ b, co 2 f * co 2 f = C b * (co 2 a * co 2 a) := fun f hf hU => by
    obtain ⟨c, b, e⟩ := sp4 (by omega) _ (mul_top' 4 hf hf hU)
    refine ⟨b, ?_⟩
    obtain ⟨β, rfl⟩ := IsAlgClosed.exists_eq_mul_self b
    have e' : (co 2 f - C β * co 2 a) * (co 2 f + C β * co 2 a) = C c * P 2 := by
      rw [map_mul] at e; linear_combination e
    have z : (co 2 f - C β * co 2 a) * (co 2 f + C β * co 2 a) = 0 := by
      by_contra h0
      exact ((prime_P H.h2).dvd_or_dvd (e' ▸ dvd_mul_left _ _)).elim
        (not_dvd _ ((hom_co 2 f).sub ((hom_co 2 a).C_mul β)) (by norm_num) (left_ne_zero_of_mul h0))
        (not_dvd _ ((hom_co 2 f).add ((hom_co 2 a).C_mul β)) (by norm_num) (right_ne_zero_of_mul h0))
    rw [map_mul]; linear_combination z
  obtain ⟨c, hc'⟩ : ∃ c, co 4 F = C c * (co 2 a * co 2 a) := by
    have := first_top (Submodule.span K {co 2 a * co 2 a}) (by
      rintro f hf _ - rfl hU
      obtain ⟨b, e⟩ := all f hf hU
      exact e ▸ C_mul_mem _ (Submodule.mem_span_singleton_self _)) hF
    obtain ⟨c, e⟩ := Submodule.mem_span_singleton.1 this
    exact ⟨c, by rw [← e, smul_eq_C_mul]⟩
  have c0 : c ≠ 0 := fun h => t0 (by simp [hc', h])
  refine case_one H FU F4 FF (fun h => nq 3 H.h3 (hom_co 2 a) a0 ((c0.isUnit.map C).dvd_mul_left.1 (hc' ▸ h)))
    (fun f hf hU => ?_) (by omega)
  obtain ⟨b, e⟩ := all f hf hU
  have h3 : f * f - C (b / c) * F ∈ Le 3 := down' 4 (sub_mem (Le_mul' hf hf) (C_mul_mem _ F4)) (by
    rw [map_sub, co_C_mul, co_mul' 4 hf hf, e, hc', ← mul_assoc (C (b / c)), ← map_mul C, div_mul_cancel₀ _ c0,
      sub_self])
  exact mem_step'.2 ⟨b / c, _, down' 3 h3 (H.zero (by omega) (top_mem (sub_mem hU (C_mul_mem _ FU)) h3)), by ring⟩

end Squares

variable (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) {V : Submodule K (A K)}
include h2 h3

/-- STATUS: Over any field of characteristic not 2 or 3, a division-free program from free `X, N, L` and `g = N²` to
`X', N', L'` and `g' = N'²` at a constant scale has at least six
products, squares included. -/
theorem six_le_period {k : ℕ} (h : Reach (period K) k V) (hV : EndsPeriod V) : 6 ≤ k := by
  by_contra hk
  obtain ⟨W, hW, le⟩ := h.pad (j := 5) (by omega)
  exact Squares.not_five ⟨h2, h3, hW.built, le hV.1, le hV.2.1, le hV.2.2.1, le hV.2.2.2⟩

/-- STATUS: Over any field of characteristic not 2 or 3, a division-free program of `m` general multiplications and `s` squarings from free
`X, N, L` and `g = N²` to `X', N', L'` and `g' = N'²`, at a constant scale, has `2 m + s ≥ 8`. So there is no 1M + 5S, no 6S and no 7S. -/
theorem eight_le_two_mul_add {m s : ℕ} (h : SqReach (period K) m s V) (hV : EndsPeriod V) : 8 ≤ 2 * m + s := by
  let σ := algebraMap K (AlgebraicClosure K)
  have hσ : Function.Injective σ := σ.injective
  have h2' : (2 : AlgebraicClosure K) ≠ 0 := fun h => h2 (hσ (by simpa [map_ofNat] using h))
  have h3' : (3 : AlgebraicClosure K) ≠ 0 := fun h => h3 (hσ (by simpa [map_ofNat] using h))
  obtain ⟨W, hW, hm⟩ := h.map (MvPolynomial.map σ) σ (W₀ := period _) (fun c f => by simp [smul_eq_C_mul])
    fun f hf => by
      obtain ⟨c, v, hv, rfl⟩ := mem_step.1 hf
      refine mem_step.2 ⟨σ c, MvPolynomial.map σ v, ?_, by simp [smul_eq_C_mul]⟩
      clear hf
      induction hv using Submodule.span_induction with
      | mem f hf =>
        rcases hf with rfl | ⟨i, rfl⟩
        · simpa using one_mem_inputs
        · simpa using X_mem_inputs i
      | zero => simp
      | add f g _ _ hf hg => simpa using Submodule.add_mem _ hf hg
      | smul a f _ hf => simpa [smul_eq_C_mul] using Submodule.smul_mem _ (σ a) hf
  obtain ⟨U, hU, le⟩ := hW.built h2'
  by_contra hk
  exact Squares.not_seven ⟨h2', h3', ⟨hU.le, hU.fin, hU.rank.trans (Nat.add_le_add_left (by omega) _), hU.gen⟩,
    le (by simpa [dblX, map_ofNat] using hm _ hV.1), le (by simpa [dblN, map_ofNat] using hm _ hV.2.1),
    le (by simpa [dblL, dblN, map_ofNat] using hm _ hV.2.2.1), le (by simpa [dblN, map_ofNat] using hm _ hV.2.2.2)⟩

omit h3 in
/-- The last two squares, `N'²` and `(L + N')²`. -/
private theorem last_two {m s : ℕ} (h : SqReach (period K) m s V) (hA : l * l ∈ V) (hv : n ^ 2 * x ∈ V)
    (hD : (l * l - C 3 * (n ^ 2 * x)) * (l * l - C 3 * (n ^ 2 * x)) ∈ V) (hN : dblN x n l ∈ V) :
    ∃ W, SqReach (period K) m (s + 2) W ∧ EndsPeriod W := by
  have old : ∀ {V : Submodule K (A K)} {w v}, v ∈ V → v ∈ V ⊔ Submodule.span K {w} := fun h => Submodule.mem_sup_left h
  have hl : l ∈ V := h.reach.base_le (Submodule.mem_sup_left (X_mem_inputs 2))
  have m := old (w := dblN x n l * dblN x n l) (add_mem hl hN)
  refine ⟨_, (h.sq hN).sq m, ?_, old (old hN), Squares.unit h2 ?_, old (pow_two (dblN x n l : A K) ▸ new_mem _ _)⟩
  · convert old (old (sub_mem hA (Squares.C_mul_mem 2 hv))) using 1
    simp only [dblX, map_ofNat]; ring
  · convert add_mem (old (old (sub_mem (Squares.C_mul_mem 2 hD) hA))) (sub_mem (new_mem _ _) (old (new_mem _ _))) using 1
    simp only [dblL, map_ofNat]; ring

omit h3 in
/-- STATUS: If `2 ≠ 0`, programs of 2M + 4S, 1M + 6S and 8S from `X, N, L, g` to `X', N', L', g'` exist. -/
theorem forms_period : (∃ V, SqReach (period K) 2 4 V ∧ EndsPeriod V) ∧ (∃ V, SqReach (period K) 1 6 V ∧ EndsPeriod V) ∧
    ∃ V, SqReach (period K) 0 8 V ∧ EndsPeriod V := by
  have old : ∀ {V : Submodule K (A K)} {w v}, v ∈ V → v ∈ V ⊔ Submodule.span K {w} := fun h => Submodule.mem_sup_left h
  have hx : x ∈ period K := old (X_mem_inputs 0)
  have hl : l ∈ period K := old (X_mem_inputs 2)
  have hg : n ^ 2 ∈ period K := new_mem _ _
  have D : ∀ {V : Submodule K (A K)}, l * l ∈ V → n ^ 2 * x ∈ V → l * l - C 3 * (n ^ 2 * x) ∈ V := fun hA hv =>
    sub_mem hA (Squares.C_mul_mem 3 hv)
  have three : ∀ {m s} {V : Submodule K (A K)}, SqReach (period K) m s V → l * l ∈ V → n ^ 2 * x ∈ V →
      n ^ 2 * n ^ 2 ∈ V → ∃ W, SqReach (period K) m (s + 1 + 1 + 2) W ∧ EndsPeriod W := fun h hA hv hgg => by
    have m := old (w := (l * l - C 3 * (n ^ 2 * x)) * (l * l - C 3 * (n ^ 2 * x))) (add_mem (h.reach.base_le hl) (D hA hv))
    refine last_two h2 ((h.sq (D hA hv)).sq m) (old (old hA)) (old (old hv)) (old (new_mem _ _)) ?_
    convert add_mem (sub_mem (new_mem _ _) (old (new_mem _ _))) (old (old (sub_mem hgg hA))) using 1
    simp only [dblN, map_ofNat]; ring
  have s₂ := (SqReach.base.sq hl).mul (old hg) (old hx)
  have hA : l * l ∈ period K ⊔ Submodule.span K {l * l} ⊔ Submodule.span K {n ^ 2 * x} := old (new_mem _ _)
  have hD := D hA (new_mem _ _)
  refine ⟨?_, three (s₂.sq (old (old hg))) (old hA) (old (new_mem _ _)) (new_mem _ _), ?_⟩
  · have d := sub_mem hD (old (old hl))
    refine last_two h2 ((s₂.sq hD).mul (old (add_mem (old (old hg)) d)) (old (sub_mem (old (old hg)) d)))
      (old (old hA)) (old (old (new_mem _ _))) (old (new_mem _ _)) ?_
    convert add_mem (new_mem _ _) (old (add_mem (new_mem _ _) (old hA))) using 1
    simp only [dblN, map_ofNat]; ring
  · have s₄ := (((SqReach.base.sq hl).sq (old hx)).sq (old (old hg))).sq (old (old (old (add_mem hx hg))))
    refine three s₄ (old (old (old (new_mem _ _)))) (Squares.unit h2 ?_) (old (new_mem _ _))
    convert sub_mem (new_mem _ _) (old (add_mem (new_mem _ _) (old (new_mem _ _)))) using 1
    simp only [map_ofNat]; ring

end NistP.LowerBound
