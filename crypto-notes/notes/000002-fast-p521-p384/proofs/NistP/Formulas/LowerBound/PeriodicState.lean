import NistP.Formulas.LowerBound.PeriodicBounds

/-!
# Periodic programs: a state that gives the x-coordinate without the scale
-/
namespace NistP.LowerBound

open Function

variable {k F : Type*} [Field k] [Field F] [Algebra k F] {σ : F →ₐ[k] F} {ι : Type*}

namespace Places
variable (E : Places σ) (Q : E.P) {t : F} (ht : t ≠ 0) (h : 0 < E.ord Q t)
include ht h

theorem ord_aeval {p : Polynomial k} (hp : p ≠ 0) :
    E.ord Q (Polynomial.aeval t p) = p.natTrailingDegree * E.ord Q t := by
  induction p using Polynomial.recOnHorner with
  | M0 => exact absurd rfl hp
  | MC p a h0 ha ih =>
    rw [Polynomial.natTrailingDegree_eq_zero.2 (.inr (by simpa [h0] using ha)), map_add, Polynomial.aeval_C, add_comm,
      (E.ord_add_of_lt Q ((map_ne_zero _).2 ha) fun hq => ?_).2, E.ord_const Q ha]
    · simp
    · have hp0 : p ≠ 0 := by rintro rfl; simp at hq
      have := mt Polynomial.natTrailingDegree_eq_zero.1 (not_or.2 ⟨hp0, not_not.2 h0⟩)
      rw [E.ord_const Q ha, ih hp0]
      positivity
  | MX p h0 ih =>
    rw [map_mul, Polynomial.aeval_X, E.ord_mul Q (E.aeval_ne_zero Q ht h h0) ht, ih h0, ← pow_one Polynomial.X,
      Polynomial.natTrailingDegree_mul_X_pow h0]
    push_cast; ring

/-- A rational function of `t` differs from a constant by a function whose order is a multiple of that of `t`. -/
theorem exists_dvd_ord {z : F} (hz : z ∈ IntermediateField.adjoin k {t}) (hc : ∀ c, z ≠ algebraMap k F c) :
    ∃ c, E.ord Q (z - algebraMap k F c) ≠ 0 ∧ E.ord Q t ∣ E.ord Q (z - algebraMap k F c) := by
  obtain ⟨p, q, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff k z).1 hz
  have hq : q ≠ 0 := by rintro rfl; exact hc 0 (by simp)
  have hq' := E.aeval_ne_zero Q ht h hq
  have key : ∀ c, E.ord Q (Polynomial.aeval t p / Polynomial.aeval t q - algebraMap k F c)
      = (((p - Polynomial.C c * q).natTrailingDegree : ℤ) - q.natTrailingDegree) * E.ord Q t ∧
      p - Polynomial.C c * q ≠ 0 := fun c => by
    have e : Polynomial.aeval t p / Polynomial.aeval t q - algebraMap k F c
        = Polynomial.aeval t (p - Polynomial.C c * q) / Polynomial.aeval t q := by
      rw [map_sub, map_mul, Polynomial.aeval_C]; field_simp
    have hp : p - Polynomial.C c * q ≠ 0 := fun h0 => hc c (sub_eq_zero.1 (by rw [e, h0]; simp))
    rw [e, E.ord_div Q (E.aeval_ne_zero Q ht h hp) hq', E.ord_aeval Q ht h hp, E.ord_aeval Q ht h hq]
    exact ⟨by ring, hp⟩
  refine ⟨p.coeff q.natTrailingDegree / q.trailingCoeff, ?_, (key _).1 ▸ dvd_mul_left ..⟩
  obtain ⟨e, hp⟩ := key (p.coeff q.natTrailingDegree / q.trailingCoeff)
  rw [e]
  refine mul_ne_zero (fun h0 => Polynomial.trailingCoeff_eq_zero.not.2 hp ?_) h.ne'
  rw [Polynomial.trailingCoeff, Nat.cast_injective (sub_eq_zero.1 h0), Polynomial.coeff_sub, Polynomial.coeff_C_mul]
  exact sub_eq_zero.2 (div_mul_cancel₀ _ (Polynomial.trailingCoeff_eq_zero.not.2 hq)).symm

end Places

theorem Places.ord_pow_map (E : Places σ) (m : ℕ) (Q : E.P) {f : F} (hf : f ≠ 0) :
    E.ord Q ((σ ^ m) f) = E.ord (E.dbl^[m] Q) f := by
  induction m generalizing Q with
  | zero => rfl
  | succ m ih => rw [pow_succ', AlgHom.mul_apply, E.ord_map Q ((map_ne_zero _).2 hf), ih, iterate_succ_apply]

namespace Run
variable (R : Run σ ι) (E : Places σ)

theorem val_iterate (j₀ : ι × ℕ) (m : ℕ) : ∃ Ψ : F, Ψ ≠ 0 ∧ ∀ j, R.val (sh^[m] j) = (σ ^ m) (R.val j) * Ψ ^ R.wt j := by
  induction m with
  | zero => exact ⟨1, one_ne_zero, by simp⟩
  | succ m ih =>
    obtain ⟨Ψ, h0, h⟩ := ih
    refine ⟨σ Ψ * R.ψ ^ R.D ^ m, mul_ne_zero ((map_ne_zero σ).2 h0) (pow_ne_zero _ (R.ψ_ne j₀)), fun j => ?_⟩
    rw [iterate_succ_apply', val_sh, h, wt_iterate, pow_succ', AlgHom.mul_apply, map_mul, map_pow, mul_pow, pow_mul,
      mul_assoc]

theorem moves_of_determines {x : F} (hx : R.Determines x) (h0 : x ≠ 0) {Q₀ : E.P} (h₁ : E.ord Q₀ x ≠ 0) :
    ∃ j l Q, R.wt l * R.o E j Q ≠ R.wt j * R.o E l Q := by
  by_contra h
  push Not at h
  obtain ⟨ν, fin, sum, hν⟩ : ∃ ν : E.P → ℝ, (support ν).Finite ∧ ∑ᶠ Q, ν Q = 0 ∧ ∀ j Q, R.o E j Q = R.wt j * ν Q := by
    rcases isEmpty_or_nonempty (ι × ℕ) with _ | ⟨⟨l⟩⟩
    · exact ⟨0, by simp, by simp, fun j => isEmptyElim j⟩
    have p : (R.wt l : ℝ) ≠ 0 := by exact_mod_cast (R.wt_pos l).ne'
    refine ⟨fun Q => (R.wt l : ℝ)⁻¹ * R.o E l Q, Fam.finite_mul _ (R.finite_o E l), ?_, fun j Q => ?_⟩
    · rw [← mul_finsum' _ _ (R.finite_o E l), finsum_o, mul_zero]
    · field_simp
      linarith [h j l Q]
  have mono : ∀ (m : Multiset (ι × ℕ)) Q, (m.map R.val).prod ≠ 0 ∧
      (E.ord Q (m.map R.val).prod : ℝ) = ((m.map R.wt).sum : ℕ) * ν Q := fun m Q => by
    induction m using Multiset.induction_on with
    | empty => simp [E.ord_one]
    | cons j m ih =>
      rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.sum_cons,
        E.ord_mul Q (R.val_ne j) ih.1]
      have := hν j Q
      rw [o] at this
      push_cast at ih ⊢
      exact ⟨mul_ne_zero (R.val_ne j) ih.1, by linarith [ih.2]⟩
  have form : ∀ {d f}, f ∈ R.forms d → f ≠ 0 → ∀ Q, (E.ord Q f : ℝ) - d * ν Q = 0 := fun {d f} hf h0 =>
    finsum_eq_zero_of_nonneg (((finite_cast E h0).union (Fam.finite_mul _ fin)).subset (support_sub _ _))
      (fun Q => by
        obtain ⟨_, ⟨m, rfl, rfl⟩, le⟩ := E.exists_le_of_mem_span Q hf h0
        rw [← (mono m Q).2, sub_nonneg]
        exact_mod_cast le)
      (by rw [finsum_sub_distrib (finite_cast E h0) (Fam.finite_mul _ fin), finsum_cast E h0,
        ← mul_finsum' _ _ fin, sum]; simp)
  obtain ⟨d, _, hf, g, hg, g0, rfl⟩ := hx
  have a := form hf (mul_ne_zero h0 g0) Q₀
  rw [E.ord_mul Q₀ h0 g0] at a
  push_cast at a
  have : (E.ord Q₀ x : ℝ) = 0 := by linarith [form hg g0 Q₀]
  exact h₁ (by exact_mod_cast this)

namespace Sorted
variable {R E} [Fintype ι] (Z : R.Sorted) (hm : ∃ j l Q, R.wt l * R.o E j Q ≠ R.wt j * R.o E l Q)
  (hn : Fintype.card ι = 4) (hs : ∀ c, Z.W c < Z.W (c + 1)) {c : ℕ} (hc : 2 * Z.W (c + 1) = 3 * Z.W c)
  {κ : k} (hsq : Z.V (c + 2) = κ • Z.V c ^ 2)
include Z hm hn hs hc hsq

/-- All later values are powers of `Y / X` times rational functions of `X³ / Y²`. -/
theorem V_mem (i : ℕ) : ∃ e, 2 * Z.W (c + i) = e * Z.W c ∧ Z.V (c + i) / (Z.V (c + 1) / Z.V c) ^ e
    ∈ IntermediateField.adjoin k {Z.V c ^ 3 / Z.V (c + 1) ^ 2} := by
  have n₀ := Z.V_ne c
  have n₁ := Z.V_ne (c + 1)
  have two := Z.W_add_two hm hn
  have p := R.wt_pos (Z.u c)
  have ht := IntermediateField.mem_adjoin_simple_self k (Z.V c ^ 3 / Z.V (c + 1) ^ 2)
  have up : ∀ i, 2 * Z.W (c + 2 * i + 1) = 3 * Z.W (c + 2 * i) := fun i => by
    induction i with
    | zero => exact hc
    | succ i ih => exact Z.ratio_add_two hm hn ih
  have comb : ∀ {a b d e : ℕ} {κ l : k}, Z.V (c + e) = κ • Z.V (c + a) ^ 2 + l • (Z.V (c + b) * Z.V (c + d)) →
      Z.W (c + e) = 2 * Z.W (c + a) → Z.W (c + e) = Z.W (c + b) + Z.W (c + d) →
      (∀ i ∈ [a, b, d], ∃ e, 2 * Z.W (c + i) = e * Z.W c ∧ Z.V (c + i) / (Z.V (c + 1) / Z.V c) ^ e
        ∈ IntermediateField.adjoin k {Z.V c ^ 3 / Z.V (c + 1) ^ 2}) →
      ∃ e', 2 * Z.W (c + e) = e' * Z.W c ∧ Z.V (c + e) / (Z.V (c + 1) / Z.V c) ^ e'
        ∈ IntermediateField.adjoin k {Z.V c ^ 3 / Z.V (c + 1) ^ 2} := by
    intro a b d e κ l h w₁ w₂ ih
    obtain ⟨ea, wa, ma⟩ := ih a (by simp)
    obtain ⟨eb, wb, mb⟩ := ih b (by simp)
    obtain ⟨ed, wd, md⟩ := ih d (by simp)
    have : 2 * ea = eb + ed := Nat.eq_of_mul_eq_mul_right p (by change _ * Z.W c = _ * Z.W c; nlinarith)
    refine ⟨2 * ea, by nlinarith, ?_⟩
    have e' : Z.V (c + e) / (Z.V (c + 1) / Z.V c) ^ (2 * ea) = κ • (Z.V (c + a) / (Z.V (c + 1) / Z.V c) ^ ea) ^ 2
        + l • (Z.V (c + b) / (Z.V (c + 1) / Z.V c) ^ eb * (Z.V (c + d) / (Z.V (c + 1) / Z.V c) ^ ed)) := by
      rw [h, div_mul_div_comm, ← pow_add, ← this, div_pow (Z.V (c + a)), ← pow_mul, mul_comm ea, add_div,
        smul_div_assoc, smul_div_assoc]
    rw [e']
    exact add_mem (IntermediateField.smul_mem _ (pow_mem ma 2)) (IntermediateField.smul_mem _ (mul_mem mb md))
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    match i with
    | 0 => exact ⟨2, rfl, by convert ht using 1; simp only [add_zero]; field_simp⟩
    | 1 => exact ⟨3, hc, by convert ht using 1; field_simp⟩
    | 2 =>
      exact comb (a := 0) (b := 0) (d := 0) (κ := κ) (l := 0) (by simpa using hsq) (two c)
        (by rw [two, add_zero, two_mul]) fun i hi => ih i (by simp at hi; omega)
    | i + 3 =>
      obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' i
      · obtain ⟨κ, l, -, h⟩ := Z.step_Y hm hn hs (up m)
        have := up m
        have := two (c + 2 * m)
        have := two (c + 2 * m + 1)
        simp only [add_assoc, Nat.reduceAdd] at *
        exact comb h (by omega) (by omega) fun i hi => ih i (by simp at hi; omega)
      · obtain ⟨κ, l, -, h⟩ := Z.step_X hm hn hs (up m)
        have := up m
        have := two (c + 2 * m)
        have := two (c + 2 * m + 1)
        have := two (c + 2 * m + 2)
        simp only [add_assoc, Nat.reduceAdd] at *
        exact comb h (by omega) (by omega) fun i hi => ih i (by simp at hi; omega)

theorem mem_adjoin_of_determines {x : F} (hx : R.Determines x) :
    (σ ^ (c + Z.t)) x ∈ IntermediateField.adjoin k {Z.V c ^ 3 / Z.V (c + 1) ^ 2} := by
  obtain ⟨Ψ, Ψ0, hΨ⟩ := R.val_iterate (Z.u 0) (c + Z.t)
  have p : 0 < Z.W c := R.wt_pos (Z.u c)
  have s0 := div_ne_zero (Z.V_ne (c + 1)) (Z.V_ne c)
  set s := Z.V (c + 1) / Z.V c
  set K := IntermediateField.adjoin k {Z.V c ^ 3 / Z.V (c + 1) ^ 2}
  have mono : ∀ m : Multiset (ι × ℕ), ∃ e, 2 * (4 ^ (c + Z.t) * (m.map R.wt).sum) = e * Z.W c ∧
      (σ ^ (c + Z.t)) (m.map R.val).prod * Ψ ^ (m.map R.wt).sum / s ^ e ∈ K := fun m => by
    induction m using Multiset.induction_on with
    | empty => exact ⟨0, by simp, by simp⟩
    | cons j m ih =>
      obtain ⟨e, w, h⟩ := ih
      obtain ⟨a, ha⟩ := Z.exists_iterate_eq j le_rfl
      have pos : Z.u (c + (a + 3 * c)) = sh^[c + Z.t] j := by
        rw [show c + (a + 3 * c) = a + 4 * c by ring, ← hn, Z.u_add_mul, ha, iterate_add_apply]
      obtain ⟨e', w', h'⟩ := Z.V_mem hm hn hs hc hsq (a + 3 * c)
      rw [W, pos, wt_iterate, Z.D_eq hm hn] at w'
      rw [show Z.V (c + (a + 3 * c)) = _ from (congrArg R.val pos).trans (hΨ j)] at h'
      refine ⟨e' + e, by rw [Multiset.map_cons, Multiset.sum_cons]; linarith, ?_⟩
      change _ / s ^ e' ∈ K at h'
      convert mul_mem h' h using 1
      rw [Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons, map_mul, pow_add Ψ, pow_add s]
      field_simp
  obtain ⟨d, _, hf, g, hg, g0, rfl⟩ := hx
  have form : ∀ f ∈ R.forms d, (σ ^ (c + Z.t)) f * Ψ ^ d / s ^ (2 * (4 ^ (c + Z.t) * d) / Z.W c) ∈ K := fun f hf => by
    induction hf using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨m, rfl, rfl⟩ := hf
      obtain ⟨e, w, h⟩ := mono m
      rwa [w, Nat.mul_div_cancel _ p]
    | zero => simp
    | add f g _ _ hf hg => rw [map_add, add_mul, add_div]; exact add_mem hf hg
    | smul a f _ hf => rw [map_smul, smul_mul_assoc, smul_div_assoc]; exact IntermediateField.smul_mem _ hf
  have := (map_ne_zero (σ ^ (c + Z.t))).2 g0
  convert div_mem (form _ hf) (form _ hg) using 1
  rw [map_mul]
  field_simp

theorem not_determines {x : F} (hc' : ∀ a, x ≠ algebraMap k F a)
    (h3 : ∀ Q a, (3 : ℤ) ∣ E.ord Q (x - algebraMap k F a) → E.ord Q (x - algebraMap k F a) = 0) :
    ¬R.Determines x := fun hx => by
  have n := Z.V_ne
  obtain ⟨Q, hQ⟩ := Z.exists_O_pos hm (Z.u c)
  obtain ⟨m, e⟩ := Z.exists_O_eq_int hm hn hs hc hsq Q
  have t : E.ord Q (Z.V c ^ 3 / Z.V (c + 1) ^ 2) = 3 * m := by
    have hc' : (2 : ℝ) * Z.W (c + 1) = 3 * Z.W c := by exact_mod_cast hc
    have := congrArg (Z.μ E Q * ·) hc'
    have : (3 : ℝ) * E.ord Q (Z.V c) - 2 * E.ord Q (Z.V (c + 1)) = 3 * m := by
      rw [ord_V, ord_V, Z.coprime hm hn hs hQ, e]; linarith
    rw [E.ord_div Q (pow_ne_zero _ (n _)) (pow_ne_zero _ (n _)), E.ord_pow Q (n _), E.ord_pow Q (n _)]
    exact_mod_cast this
  have m0 : 0 < m := by rw [e] at hQ; exact_mod_cast hQ
  obtain ⟨a, ne, dvd⟩ := E.exists_dvd_ord Q (div_ne_zero (pow_ne_zero _ (n _)) (pow_ne_zero _ (n _))) (by omega)
    (Z.mem_adjoin_of_determines hm hn hs hc hsq hx) fun a h =>
      hc' a ((σ ^ (c + Z.t)).injective (h.trans ((σ ^ (c + Z.t)).commutes a).symm))
  rw [← (σ ^ (c + Z.t)).commutes, ← map_sub, E.ord_pow_map _ _ (sub_ne_zero.2 (hc' a))] at ne dvd
  exact ne (h3 _ a ((Dvd.intro m t.symm).trans dvd))

end Sorted

variable {R E} [Fintype ι]

theorem five_le_card_of_determines (hR : R.Computes) (hq : NoQuadratic σ) {x : F} (hx : R.Determines x)
    (hc' : ∀ a, x ≠ algebraMap k F a) {Q₀ : E.P} (h₁ : E.ord Q₀ x ≠ 0)
    (h3 : ∀ Q a, (3 : ℤ) ∣ E.ord Q (x - algebraMap k F a) → E.ord Q (x - algebraMap k F a) = 0) :
    5 ≤ Fintype.card ι := by
  have hm := R.moves_of_determines E hx (by simpa using hc' 0) h₁
  refine lt_of_le_of_ne (four_le_card hR hm).2.2 fun hn => ?_
  have hn := hn.symm
  have : Nonempty ι := let ⟨j, _⟩ := hm; ⟨j.1⟩
  obtain ⟨Z⟩ := R.nonempty_sorted hR
  have hs := Z.lt_of_noQuadratic hm hn hq
  obtain ⟨c, hc⟩ := Z.exists_ratio hm hn hs
  have hc₂ := Z.ratio_add_two hm hn hc
  rcases Z.sq_or_sq hm hn hs hc with ⟨κ, h⟩ | ⟨κ, h⟩
  exacts [Z.not_determines hm hn hs hc₂ h hc' h3 hx,
    Z.not_determines hm hn hs (Z.ratio_add_two hm hn hc₂) h hc' h3 hx]

end Run
end NistP.LowerBound
