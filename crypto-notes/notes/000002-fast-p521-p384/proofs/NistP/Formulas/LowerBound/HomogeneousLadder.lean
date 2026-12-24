import NistP.Formulas.LowerBound.LadderFactors
import NistP.Formulas.LowerBound.Sums

/-!
# The results of `ladder-coz-8m3s`: eleven multiplications for homogeneous programs

The ladder step goes from `q, r` of weight 2 and `u, v` of weight 3, independent variables, to `q', r'` of weight 12 and `u', v'`
of weight 18. In characteristic not 2, if each factor of each product has one weight (`HReach`), eleven multiplications are the
least. In characteristic 3 inputs from a curve are not independent, so there this is a statement on the polynomials only. `addWeight` is `2, 2, 3, 3`, `killOdd` sets `u = v = 0`
and `killEven` sets `q = r = 0`.

**The proof.** Weights 12 and 18 hold two products each, at least. Below 12 lie five: the forms in `q, r` alone need two and
those in `u, v` alone two, and these four do not give `q'`, whose terms in `u²` and `u v` have two different cubic forms as
coefficients. If weight 12 holds only two products, one is `q' = d ρ`, which costs two at weight 8 or 10. With three at weight
18 the count is ten only if those two are among the five; then no cubic form in `q, r` is known, and `u'`, which does not vanish
at `u = v = 0`, is out of reach. If weight 18 holds only two, `u' = d μ` as one product costs two more at a weight from 14 to
17, which makes eleven. Otherwise they are `φ (q' - r')` and `v' = u³ γ`, and each way to split `v'` leads to eleven (`NistP.Formulas.LowerBound.LadderFactors`).

**Not covered.** Characteristic 2, factors of mixed weight, another denominator, other states, further inputs (`a`, `b`, the
x-coordinate of the base point), inputs tied by a fixed `a`, `b` or base point, division.
-/
namespace NistP.LowerBound.Ladder

open MvPolynomial Module

variable {K : Type*} [Field K]

local notation "q" => (X 0 : B K)
local notation "r" => (X 1 : B K)
local notation "u" => (X 2 : B K)
local notation "v" => (X 3 : B K)
local notation "d" => ((q - r) ^ 2 : B K)

private theorem smul_of_finrank {T : Submodule K (B K)} [Module.Finite K T] (h : finrank K T ≤ 1) {p t : B K}
    (hp : p ∈ T) (p0 : p ≠ 0) (ht : t ∈ T) : ∃ c : K, t = c • p := by
  have e : Submodule.span K {p} = T := Submodule.eq_of_le_of_finrank_le
    ((Submodule.span_singleton_le_iff_mem _ _).2 hp) (by rwa [finrank_span_singleton p0])
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 (e ▸ ht)
  exact ⟨c, rfl⟩

private theorem pair_of_finrank {T : Submodule K (B K)} [Module.Finite K T] (h : finrank K T ≤ 2) {p p' t : B K}
    (hp : p ∈ T) (hp' : p' ∈ T) (p0 : p ≠ 0) (hn : ∀ c : K, c • p ≠ p') (ht : t ∈ T) :
    ∃ a b : K, a • p + b • p' = t := by
  have li := finrank_span_eq_card ((LinearIndependent.pair_iff' p0).2 hn)
  rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty, Set.singleton_union] at li
  have e : Submodule.span K {p, p'} = T := Submodule.eq_of_le_of_finrank_le
    (Submodule.span_le.2 (Set.pair_subset hp hp')) (by rwa [li])
  exact Submodule.mem_span_pair.1 (e ▸ ht)

variable {k : ℕ} {I W : ℕ → Submodule K (B K)} (G : Grades I W k) (hI : ∀ e, 3 < e → I e = ⊥)
  (hom : ∀ {e t}, t ∈ W e → IsWeightedHomogeneous addWeight t e)
include G hI hom

/-- Values of weight six split into a cubic form in `q, r` and a quadratic form in `u, v`, both known; the dimensions of
the known cubic and of the known quadratic forms add up to at most the gain at weight six. -/
private theorem six : (∀ t ∈ W 6, killOdd t ∈ W 6 ⊓ LinearMap.ker killEven.toLinearMap ∧
      killEven t ∈ W 6 ⊓ LinearMap.ker killOdd.toLinearMap) ∧
    finrank K (W 6 ⊓ LinearMap.ker killEven.toLinearMap : Submodule K _)
      + finrank K (W 6 ⊓ LinearMap.ker killOdd.toLinearMap : Submodule K _) ≤ gain I W 6 := by
  have := G.fin 6
  constructor
  · intro t ht
    obtain ⟨h₁, h₂, h₃, -⟩ := (parts (hom ht)).2 rfl
    have : killEven t ∈ W 6 := G.le_of (J := (W 6).comap killEven.toLinearMap) ((hI 6 (by omega)).le.trans bot_le)
      (fun i j hi hj e f hf g hg hm => by
        change killEven _ ∈ W 6
        rw [map_mul]
        by_cases h3 : i = 3
        · rwa [(low_addWeight (hom hf)).2.2.2 h3, (low_addWeight (hom hg)).2.2.2 (by omega)]
        · simp [(parts (hom hf)).1 (by omega)]) ht
    exact ⟨⟨eq_sub_of_add_eq h₃.symm ▸ sub_mem ht this, h₁⟩, this, h₂⟩
  · rw [← Submodule.finrank_sup_add_finrank_inf_eq, Grades.gain_eq (hI 6 (by omega))]
    have : (W 6 ⊓ LinearMap.ker killEven.toLinearMap) ⊓ (W 6 ⊓ LinearMap.ker killOdd.toLinearMap) = ⊥ :=
      le_bot_iff.1 fun t ht => by
        have e := ((parts (hom ht.1.1)).2 rfl).2.2.1
        rwa [show killOdd t = 0 from ht.2.2, show killEven t = 0 from ht.1.2, add_zero] at e
    rw [this, finrank_bot, add_zero]
    exact Submodule.finrank_mono (sup_le inf_le_left inf_le_left)

omit hom in
private theorem zero {e : ℕ} (he : 3 < e) (h0 : gain I W e = 0) {t : B K} (ht : t ∈ W e) : t = 0 := by
  rwa [G.eq_of_gain h0, hI e he] at ht

/-- With at most one cubic form and no product of weight 5, 7, 8 or 10, `q'` is out of reach. -/
private theorem one_cubic (mq : d * ρ ∈ W 12)
    (ha : finrank K (W 6 ⊓ LinearMap.ker killEven.toLinearMap : Submodule K _) ≤ 1) (h5 : gain I W 5 = 0)
    (h7 : gain I W 7 = 0) (h8 : gain I W 8 = 0) (h10 : gain I W 10 = 0) : False := by
  have := G.fin 6
  obtain ⟨A, hA, eA, all⟩ : ∃ A : B K, IsWeightedHomogeneous addWeight A 6 ∧ killOdd A = A ∧
      ∀ t ∈ W 6, A ∣ killOdd t := by
    by_cases h : ∃ t ∈ W 6, killOdd t ≠ 0
    · obtain ⟨t, ht, t0⟩ := h
      have m := ((six G hI hom).1 t ht).1
      refine ⟨_, hom m.1, ?_, fun s hs => ?_⟩
      · simpa [show killEven (killOdd t) = 0 from m.2] using ((parts (hom m.1)).2 rfl).2.2.1.symm
      · obtain ⟨c, e⟩ := smul_of_finrank ha m t0 ((six G hI hom).1 s hs).1
        exact ⟨C c, by rw [e, smul_eq_C_mul, mul_comm]⟩
    · push Not at h
      exact ⟨0, isWeightedHomogeneous_zero .., map_zero _, fun t ht => by rw [h t ht]⟩
  have key : ∀ e, e ≤ 12 → e % 3 = 0 → e ≠ 0 → ∀ t ∈ W e, A ∣ t - killEven t := fun e => by
    induction e using Nat.strong_induction_on with
    | _ e ih =>
      intro h12 h3 h0
      by_cases e3 : e = 3
      · exact fun t ht => by simp [(low_addWeight (hom ht)).2.2.2 e3]
      by_cases e6 : e = 6
      · subst e6
        exact fun t ht => (all t ht).trans (dvd_of_eq (sub_eq_of_eq_add ((parts (hom ht)).2 rfl).2.2.1).symm)
      intro t ht
      have iff : ∀ t, t ∈ ((Ideal.span {A}).restrictScalars K).comap (LinearMap.id - killEven.toLinearMap) ↔
          A ∣ t - killEven t := fun t => by simp [Ideal.mem_span_singleton]
      refine (iff t).1 (G.le_of ((hI e (by omega)).le.trans bot_le) (fun i j hi hj e' f hf g hg _ => ?_) ht)
      rw [iff]
      by_cases h : i % 3 = 0
      · convert ((ih i (by omega) (by omega) h hi f hf).mul_right g).add
          ((ih j (by omega) (by omega) (by omega) hj g hg).mul_left (killEven f)) using 1
        rw [map_mul]; ring
      have z : ∀ {i t}, i = 1 ∨ i = 5 ∨ i = 7 ∨ i = 8 ∨ i = 10 → t ∈ W i → t = 0 := by
        rintro i t (rfl | rfl | rfl | rfl | rfl) ht
        exacts [(low_addWeight (hom ht)).1 rfl, zero G hI (by omega) h5 ht, zero G hI (by omega) h7 ht,
          zero G hI (by omega) h8 ht, zero G hI (by omega) h10 ht]
      by_cases hz : i = 1 ∨ i = 5 ∨ i = 7 ∨ i = 8 ∨ i = 10
      · simp [z hz hf]
      · simp [z (by omega) hg]
  have pt := fun a b : K => map_dvd (at₂ a b) (key 12 le_rfl rfl (by omega) _ mq)
  have fix : ∀ a b : K, at₂ a b A = A := fun a b =>
    (congrArg (at₂ a b) eA).symm.trans ((at₂_killOdd a b A).trans eA)
  simp only [fix] at pt
  refine not_dvd_both hA 0 ?_ ?_
  · convert (pt 1 0).sub (pt 1 1) using 1
    simp [at₂, killEven, ρ]; ring
  · convert (pt 1 0).sub (pt 0 0) using 1
    simp [at₂, killEven, ρ]; ring

/-- To form `q'` as one product costs two multiplications of weight 8 or 10. -/
private theorem pair_of_prod {a : K} (h : IsProd W 12 (a • (d * ρ))) (ha : a ≠ 0) :
    2 ≤ gain I W 8 ∨ 2 ≤ gain I W 10 := by
  obtain ⟨i, j, hi, hj, e, f, hf, g, hg, e'⟩ := h
  have h0 : f * g ≠ 0 := fun h => smul_ne_zero ha (mul_ne_zero d_ne irreducible_ρ.ne_zero) (e'.trans h)
  have hd : ρ ∣ f * g := ⟨C a * d, by rw [← e', smul_eq_C_mul]; ring⟩
  wlog hf' : ρ ∣ f generalizing i j f g
  · exact this j i hj hi (by omega) g hg f hf (e'.trans (mul_comm ..)) (by rwa [mul_comm]) (by rwa [mul_comm])
      ((irreducible_ρ.prime.dvd_or_dvd hd).resolve_left hf')
  have : j ≠ 1 := fun h => right_ne_zero_of_mul h0 ((low_addWeight (hom hg)).1 h)
  obtain ⟨d₀, hd₀, ⟨t, ht, t0, ⟨c, rfl⟩, np⟩, -⟩ :=
    Grades.exists_least irreducible_ρ.prime hf (left_ne_zero_of_mul h0) hf'
  obtain ⟨h8, hc⟩ := homogeneous_cofactor homogeneous.2.1 (hom ht) t0
  have : d₀ - 8 ≠ 1 := fun h => right_ne_zero_of_mul t0 ((low_addWeight hc).1 h)
  have : 2 ≤ gain I W d₀ := by
    by_contra h
    exact np (G.isProd_of_gain (hI _ (by omega)) (by omega) ht t0)
  rcases (by omega : d₀ = 8 ∨ d₀ = 10) with rfl | rfl
  exacts [.inl this, .inr this]

/-- Values of a weight above 3 vanish at `u = v = 0` if, for each split into even weights, all values of one of the two do. -/
private theorem dead {e : ℕ} (he : 3 < e) (H : ∀ i j, i + j = e → 0 < i → i ≤ j → i % 2 = 0 → j % 2 = 0 →
    (∀ t ∈ W i, killOdd t = 0) ∨ ∀ t ∈ W j, killOdd t = 0) : ∀ t ∈ W e, killOdd t = 0 :=
  G.le_of (J := LinearMap.ker killOdd.toLinearMap) ((hI e he).le.trans bot_le) fun i j hi hj e' f hf g hg _ => by
    change killOdd _ = 0
    rw [map_mul, mul_eq_zero]
    by_cases h₁ : i % 2 = 1
    · exact .inl ((low_addWeight (hom hf)).2.1 h₁)
    by_cases h₂ : j % 2 = 1
    · exact .inr ((low_addWeight (hom hg)).2.1 h₂)
    rcases le_total i j with h | h
    · exact (H i j e' (by omega) h (by omega) (by omega)).imp (· f hf) (· g hg)
    · exact (H j i (by omega) (by omega) h (by omega) (by omega)).symm.imp (· f hf) (· g hg)

/-- The forms in `u, v` alone need two multiplications of weight 6 or 9. -/
private theorem two_odd (mr : u ^ 3 * v ∈ W 12) :
    1 ≤ finrank K (W 6 ⊓ LinearMap.ker killOdd.toLinearMap : Submodule K _) ∧
      (2 ≤ finrank K (W 6 ⊓ LinearMap.ker killOdd.toLinearMap : Submodule K _) ∨ 1 ≤ gain I W 9) := by
  have := G.fin 6
  have fix : killEven (u ^ 3 * v : B K) = u ^ 3 * v := by simp [killEven]
  constructor
  · by_contra h
    have h6 : ∀ t ∈ W 6, killEven t = 0 := fun t ht => (Submodule.eq_bot_iff _).1
      (Submodule.finrank_eq_zero.1 (by omega)) _ ((six G hI hom).1 t ht).2
    have : ∀ e, 3 < e → W e ≤ LinearMap.ker killEven.toLinearMap := fun e => by
      induction e using Nat.strong_induction_on with
      | _ e ih =>
        intro he
        by_cases e6 : e = 6
        · subst e6
          exact h6
        refine G.le_of ((hI e he).le.trans bot_le) fun i j hi hj e' f hf g hg _ => ?_
        change killEven _ = 0
        rw [map_mul, mul_eq_zero]
        by_cases h₁ : 3 < i
        · exact .inl (ih i (by omega) h₁ hf)
        by_cases h₂ : 3 < j
        · exact .inr (ih j (by omega) h₂ hg)
        by_cases h₃ : i = 3
        · exact .inr ((parts (hom hg)).1 (by omega))
        · exact .inl ((parts (hom hf)).1 (by omega))
    exact mul_ne_zero (pow_ne_zero 3 (X_ne_zero _)) (X_ne_zero _) (fix.symm.trans (this 12 (by omega) mr))
  · by_contra h
    obtain ⟨β, hβ⟩ : ∃ β : B K, ∀ t ∈ W 6, ∃ c : K, killEven t = c • β := by
      by_cases h : ∃ t ∈ W 6, killEven t ≠ 0
      · obtain ⟨t, ht, t0⟩ := h
        exact ⟨_, fun s hs => smul_of_finrank (by omega) ((six G hI hom).1 t ht).2 t0 ((six G hI hom).1 s hs).2⟩
      · push Not at h
        exact ⟨0, fun t ht => ⟨0, by simp [h t ht]⟩⟩
    have le : W 12 ≤ (Submodule.span K {β ^ 2}).comap killEven.toLinearMap :=
      G.le_of ((hI 12 (by omega)).le.trans bot_le) fun i j hi hj e' f hf g hg _ => by
        rw [Submodule.mem_comap, AlgHom.toLinearMap_apply, map_mul]
        rcases (by omega : i % 3 ≠ 0 ∨ i = 9 ∨ j = 9 ∨ i = 6 ∧ j = 6) with h | rfl | rfl | ⟨rfl, rfl⟩
        · simp [(parts (hom hf)).1 h]
        · simp [zero G hI (by omega) (by omega) hf]
        · simp [zero G hI (by omega) (by omega) hg]
        · obtain ⟨a, ea⟩ := hβ f hf
          obtain ⟨b, eb⟩ := hβ g hg
          exact Submodule.mem_span_singleton.2 ⟨a * b, by rw [ea, eb, smul_mul_smul_comm, pow_two]⟩
    obtain ⟨c, e⟩ := Submodule.mem_span_singleton.1 (Submodule.mem_comap.1 (le mr))
    rw [AlgHom.toLinearMap_apply, fix, smul_eq_C_mul] at e
    have c0 : c ≠ 0 := by rintro rfl; simpa using e.symm
    obtain ⟨y, rfl⟩ : v ∣ β := X_prime.dvd_of_dvd_pow (n := 2)
      (((c0.isUnit.map C).dvd_mul_left).1 ⟨u ^ 3, e.trans (mul_comm ..)⟩)
    have : C c * v * y ^ 2 = u ^ 3 := mul_left_cancel₀ (X_ne_zero (R := K) 3) (by linear_combination e)
    simpa using congrArg (eval ![0, 0, 1, 0]) this

variable (h2 : (2 : K) ≠ 0)
include h2

private theorem five (mq : d * ρ ∈ W 12) (mr : u ^ 3 * v ∈ W 12) : 5 ≤ below I W 12 := by
  have := G.fin 6
  have q0 := (killOdd_values h2).1
  have n4 : 1 ≤ gain I W 4 := by
    by_contra h
    exact q0 (killOdd_of_gain G hI hom (by omega) 12 (by omega) mq)
  obtain ⟨b₁, b₂⟩ := two_odd G hI hom mr
  obtain ⟨split, ab⟩ := six G hI hom
  by_contra hc
  simp only [below, Finset.sum_range_succ, Finset.sum_range_zero] at hc
  by_cases ha : finrank K (W 6 ⊓ LinearMap.ker killEven.toLinearMap : Submodule K _) = 0
  swap
  · exact one_cubic G hI hom mq (by omega) (by omega) (by omega) (by omega) (by omega)
  have h6 : ∀ t ∈ W 6, killOdd t = 0 := fun t ht =>
    (Submodule.eq_bot_iff _).1 (Submodule.finrank_eq_zero.1 ha) _ (split t ht).1
  by_cases h8 : ∀ t ∈ W 8, killOdd t = 0
  · have h10 := dead G hI hom (e := 10) (by omega) fun i j e h₀ h₁ h₂ h₃ => by
      rcases (by omega : j = 8 ∨ j = 6) with rfl | rfl
      exacts [.inr h8, .inr h6]
    refine q0 (dead G hI hom (e := 12) (by omega) (fun i j e h₀ h₁ h₂ h₃ => ?_) _ mq)
    rcases (by omega : j = 10 ∨ j = 8 ∨ j = 6) with rfl | rfl | rfl
    exacts [.inr h10, .inr h8, .inr h6]
  push Not at h8
  obtain ⟨p, hp, p0⟩ := h8
  have p0' : p ≠ 0 := fun e => p0 (by rw [e, map_zero])
  have := G.gain_pos (hI _ (by omega)) hp p0'
  have fix : killOdd p = p := by
    obtain ⟨i, j, hi, hj, e, f, hf, g, hg, rfl⟩ := G.isProd_of_gain (hI _ (by omega)) (by omega) hp p0'
    rw [map_mul] at p0 ⊢
    have : i % 2 ≠ 1 := fun h => left_ne_zero_of_mul p0 ((low_addWeight (hom hf)).2.1 h)
    have : i ≠ 6 := fun h => left_ne_zero_of_mul p0 (h6 f (h ▸ hf))
    have : j ≠ 6 := fun h => right_ne_zero_of_mul p0 (h6 g (h ▸ hg))
    rw [((low_addWeight (hom hf)).2.2.1 (by omega)).1, ((low_addWeight (hom hg)).2.2.1 (by omega)).1]
  have z : ∀ {i t}, i = 1 ∨ i = 5 ∨ i = 7 ∨ i = 10 → t ∈ W i → t = 0 := by
    rintro i t (rfl | rfl | rfl | rfl) ht
    exacts [(low_addWeight (hom ht)).1 rfl, zero G hI (by omega) (by omega) ht, zero G hI (by omega) (by omega) ht,
      zero G hI (by omega) (by omega) ht]
  have f6 : ∀ t ∈ W 6, killEven t = t := fun t ht => by
    simpa [h6 t ht] using ((parts (hom ht)).2 rfl).2.2.1.symm
  have f8 : ∀ t ∈ W 8, killOdd t = t := fun t ht => by
    obtain ⟨c, rfl⟩ := G.exists_smul (hI _ (by omega)) (by omega) hp p0' ht
    rw [map_smul, fix]
  have z8 : ∀ t ∈ W 8, ∀ s ∈ W 1, t * s = 0 := fun t _ s hs => by rw [z (by omega) hs, mul_zero]
  have f9 : W 9 ≤ LinearMap.eqLocus killEven.toLinearMap LinearMap.id :=
    G.le_of ((hI 9 (by omega)).le.trans bot_le) fun i j hi hj e f hf g hg _ => by
      change killEven _ = f * g
      rcases (by omega : (i = 1 ∨ i = 5 ∨ i = 7 ∨ i = 10) ∨ (j = 1 ∨ j = 5 ∨ j = 7 ∨ j = 10) ∨ i = 3 ∧ j = 6
        ∨ i = 6 ∧ j = 3) with h | h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp [z h hf]
      · simp [z h hg]
      · rw [map_mul, f6 g hg, (low_addWeight (hom hf)).2.2.2 rfl]
      · rw [map_mul, f6 f hf, (low_addWeight (hom hg)).2.2.2 rfl]
  have le : W 12 ≤ LinearMap.eqLocus (killOdd.toLinearMap + killEven.toLinearMap) LinearMap.id :=
    G.le_of ((hI 12 (by omega)).le.trans bot_le) fun i j hi hj e f hf g hg _ => by
      rw [LinearMap.mem_eqLocus, LinearMap.add_apply, AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply,
        LinearMap.id_apply]
      wlog h : i ≤ j generalizing i j f g
      · rw [mul_comm]
        exact this j i hj hi (by omega) g hg f hf (by rwa [mul_comm]) (by omega)
      rw [map_mul, map_mul]
      rcases (by omega : (i = 1 ∨ i = 5 ∨ i = 7 ∨ i = 10) ∨ (j = 1 ∨ j = 5 ∨ j = 7 ∨ j = 10) ∨ i = 3 ∧ j = 9
        ∨ i = 4 ∧ j = 8 ∨ i = 6 ∧ j = 6) with h | h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp [z h hf]
      · simp [z h hg]
      · rw [(low_addWeight (hom hf)).2.1 rfl, (low_addWeight (hom hf)).2.2.2 rfl, show killEven g = g from f9 hg]
        simp
      · rw [((low_addWeight (hom hf)).2.2.1 (.inr rfl)).1, ((low_addWeight (hom hf)).2.2.1 (.inr rfl)).2, f8 g hg]
        simp
      · rw [h6 f hf, f6 f hf, f6 g hg]
        simp
  simpa [killOdd, killEven, ρ] using congrArg (eval ![0, 1, 1, 0]) (LinearMap.mem_eqLocus.1 (le mq))

/-- If `q'` and `r'` are known and weight 12 holds at most two multiplications, then weight 8 or weight 10 holds at least two. -/
private theorem pair (mq : d * ρ ∈ W 12) (mr : u ^ 3 * v ∈ W 12) (h : gain I W 12 ≤ 2) :
    2 ≤ gain I W 8 ∨ 2 ≤ gain I W 10 := by
  by_contra hc
  have q0 := (killOdd_values h2).1
  have r0 : killOdd (u ^ 3 * v : B K) = 0 := by simp [killOdd]
  refine q0 (G.le_of (J := LinearMap.ker killOdd.toLinearMap) ((hI 12 (by omega)).le.trans bot_le)
    (fun i j hi hj e f hf g hg hm => ?_) mq)
  obtain ⟨b, a, e'⟩ := G.exists_pair (hI _ (by omega)) h mr mq (by simp)
    (fun c e => q0 (by rw [← e, map_smul, r0, smul_zero])) hm
  by_cases ha : a = 0
  · change killOdd _ = 0
    rw [← e', ha, zero_smul, add_zero, map_smul, r0, smul_zero]
  by_cases hb : b = 0
  · exact absurd (pair_of_prod G hI hom ⟨i, j, hi, hj, e, f, hf, g, hg, by rw [← e', hb, zero_smul, zero_add]⟩ ha) hc
  · exact (((irreducible_pencil ha hb).isUnit_or_isUnit ((add_comm ..).trans e')).elim
      (not_isUnit_of_homogeneous (hom hf) hi) (not_isUnit_of_homogeneous (hom hg) hj)).elim

private theorem eleven_le (mq : d * ρ ∈ W 12) (mr : u ^ 3 * v ∈ W 12) (mu : d * μ ∈ W 18) (mv : u ^ 3 * γ ∈ W 18) :
    11 ≤ k := by
  have := G.fin 6
  have hw : ∀ i, addWeight i ≠ 0 := by decide
  obtain ⟨q0, u0⟩ := killOdd_values (K := K) h2
  have iγ := irreducible_γ (K := K) h2
  have v0 : (u ^ 3 * γ : B K) ≠ 0 := mul_ne_zero (by simp) iγ.ne_zero
  have kr : killOdd (u ^ 3 * v : B K) = 0 := by simp [killOdd]
  have kv : killOdd (u ^ 3 * γ : B K) = 0 := by simp [killOdd]
  have eu : killEven (d * μ : B K) = 0 := by simp [killEven]
  have ev : killEven (u ^ 3 * γ : B K) ≠ 0 := fun e => by
    simpa [killEven, γ, one_add_one_eq_two, h2] using congrArg (eval ![0, 0, 1, 1]) e
  have m5 := five G hI hom h2 mq mr
  have pair := pair G hI hom h2 mq mr
  have n4 : 1 ≤ gain I W 4 := by
    by_contra h
    exact q0 (killOdd_of_gain G hI hom (by omega) 12 (by omega) mq)
  obtain ⟨b₁, b₂⟩ := two_odd G hI hom mr
  obtain ⟨split, ab⟩ := six G hI hom
  have n12 : 2 ≤ gain I W 12 := by
    by_contra h
    obtain ⟨c, e⟩ := G.exists_smul (hI _ (by omega)) (by omega) mr (by simp) mq
    exact q0 (by rw [e, map_smul, kr, smul_zero])
  have n18 : 2 ≤ gain I W 18 := by
    by_contra h
    obtain ⟨c, e⟩ := G.exists_smul (hI _ (by omega)) (by omega) mv v0 mu
    exact u0 (by rw [e, map_smul, kv, smul_zero])
  have total := G.below_le 19
  simp only [below, Finset.sum_range_succ, Finset.sum_range_zero] at total m5
  by_contra hk
  by_cases h18 : gain I W 18 ≤ 2
  swap
  · have h6 : ∀ t ∈ W 6, killOdd t = 0 := fun t ht =>
      (Submodule.eq_bot_iff _).1 (Submodule.finrank_eq_zero.1 (by omega)) _ (split t ht).1
    have z : ∀ {e}, 3 < e → gain I W e = 0 → ∀ t ∈ W e, killOdd t = 0 := fun he h0 t ht => by
      rw [zero G hI he h0 ht, map_zero]
    refine u0 (dead G hI hom (e := 18) (by omega) (fun i j e h₀ h₁ h₂ h₃ => ?_) _ mu)
    rcases (by omega : j = 16 ∨ j = 14 ∨ i = 6 ∨ i = 8 ∧ j = 10) with rfl | rfl | rfl | ⟨rfl, rfl⟩
    · exact .inr (z (by omega) (by omega))
    · exact .inr (z (by omega) (by omega))
    · exact .inl h6
    · rcases pair (by omega) with h | h
      exacts [.inr (z (by omega) (by omega)), .inl (z (by omega) (by omega))]
  -- the products of weight 18 are multiples of `v'` or of `φ (q' - r')`
  have kind : ∀ p ∈ W 18, IsProd W 18 p → (∃ c : K, p = c • (u ^ 3 * γ)) ∨
      φ ∈ W 6 ∧ ∃ c : K, p = c • (φ * (d * ρ - u ^ 3 * v)) := by
    rintro _ hm ⟨i, j, hi, hj, e, f, hf, g, hg, rfl⟩
    obtain ⟨b, a, e'⟩ := G.exists_pair (hI _ (by omega)) h18 mv mu v0
      (fun c e => u0 (by rw [← e, map_smul, kv, smul_zero])) hm
    by_cases ha : a = 0
    · exact .inl ⟨b, by rw [← e', ha, zero_smul, add_zero]⟩
    right
    have k0 : killOdd f * killOdd g ≠ 0 := by
      rw [← map_mul, ← e', map_add, map_smul, map_smul, kv, smul_zero, zero_add]
      exact smul_ne_zero ha u0
    wlog hij : i ≤ j generalizing i j f g
    · rw [mul_comm]
      exact this j i hj hi (by omega) g hg f hf (by rwa [mul_comm]) (e'.trans (mul_comm ..)) (by rwa [mul_comm])
        (by omega)
    have : i % 2 ≠ 1 := fun h => left_ne_zero_of_mul k0 ((low_addWeight (hom hf)).2.1 h)
    by_cases h6 : i = 6
    · subst h6
      have e₁ : f * g = a • (φ * (d * ρ - u ^ 3 * v) + (1 + b / a) • (u ^ 3 * γ)) := by
        rw [← e', difference, smul_add, smul_add, smul_smul, mul_add, mul_one, mul_div_cancel₀ _ ha, add_smul]
        abel
      obtain ⟨c0, κ, κ0, e₂⟩ := factor_six h2 (hom hf) (left_ne_zero_of_mul k0) (c := 1 + b / a)
        ((((Ne.isUnit ha).map C).dvd_mul_left).1 (by rw [← smul_eq_C_mul, ← e₁]; exact dvd_mul_right f g))
      exact ⟨(Submodule.smul_mem_iff _ κ0).1 (by rwa [← e₂]), a, by rw [e₁, c0, zero_smul, add_zero]⟩
    exfalso
    obtain rfl : b = 0 := by
      have := congrArg killEven e'
      rw [map_add, map_smul, map_smul, eu, map_mul killEven f, (parts (hom hf)).1 (by omega), smul_zero, add_zero,
        zero_mul] at this
      exact (smul_eq_zero_iff_left ev).1 this
    have iμ := irreducible_μ (K := K) h2
    have f0 : f ≠ 0 := fun h => k0 (by simp [h])
    have g0 : g ≠ 0 := fun h => k0 (by simp [h])
    have hg' : μ ∣ g := (iμ.prime.dvd_or_dvd
      ⟨C a * d, by rw [← e', zero_smul, zero_add, smul_eq_C_mul]; ring⟩).resolve_left
      fun h => by have := weight_le_of_dvd homogeneous.2.2.2 (hom hf) f0 h; omega
    obtain ⟨d₀, hd₀, ⟨t, ht, t0, hd, np⟩, -⟩ := Grades.exists_least iμ.prime hg g0 hg'
    have := weight_le_of_dvd homogeneous.2.2.2 (hom ht) t0 hd
    have : 2 ≤ gain I W d₀ := by
      by_contra h
      exact np (G.isProd_of_gain (hI _ (by omega)) (by omega) ht t0)
    rcases (by omega : d₀ = 14 ∨ d₀ = 15 ∨ d₀ = 16 ∨ d₀ = 17) with rfl | rfl | rfl | rfl <;> omega
  have mφ : φ ∈ W 6 := by
    by_contra h
    refine u0 (G.le_of (J := LinearMap.ker killOdd.toLinearMap) ((hI 18 (by omega)).le.trans bot_le)
      (fun i j hi hj e f hf g hg hm => ?_) mu)
    obtain ⟨c, e⟩ := (kind _ hm ⟨i, j, hi, hj, e, f, hf, g, hg, rfl⟩).resolve_right fun h' => h h'.1
    change killOdd _ = 0
    rw [e, map_smul, kv, smul_zero]
  obtain ⟨c, c0, i, j, hi, hj, e, f, hf, g, hg, e'⟩ : ∃ c : K, c ≠ 0 ∧ IsProd W 18 (c • (u ^ 3 * γ)) := by
    by_contra h
    push Not at h
    obtain ⟨c, e⟩ := Submodule.mem_span_singleton.1 (G.le_of (J := Submodule.span K {φ * (d * ρ - u ^ 3 * v)})
      ((hI 18 (by omega)).le.trans bot_le) (fun i j hi hj e f hf g hg hm => by
        rcases kind _ hm ⟨i, j, hi, hj, e, f, hf, g, hg, rfl⟩ with ⟨c, e'⟩ | ⟨-, c, e'⟩
        · by_cases c0 : c = 0
          · simp [e', c0]
          · exact absurd ⟨i, j, hi, hj, e, f, hf, g, hg, e'.symm⟩ (h c c0)
        · exact Submodule.mem_span_singleton.2 ⟨c, e'.symm⟩) mv)
    have := congrArg killOdd e
    rw [kv, map_smul, eq_sub_of_add_eq difference.symm, map_sub, kv, sub_zero, smul_eq_zero_iff_left u0] at this
    exact v0 (by rw [← e, this, zero_smul])
  have mA : q * d ∈ W 6 ⊓ LinearMap.ker killEven.toLinearMap := by
    refine (Submodule.smul_mem_iff _ (neg_ne_zero.2 h2)).1 ?_
    convert (split _ mφ).1 using 1
    simp [killOdd, φ, smul_eq_C_mul, map_ofNat, mul_assoc]
  have mB : u ^ 2 + u * v ∈ W 6 ⊓ LinearMap.ker killOdd.toLinearMap := by
    convert (split _ mφ).2 using 1
    simp [killEven, φ]
  have qd : (q * d : B K) ≠ 0 := mul_ne_zero (X_ne_zero _) d_ne
  have a₁ : 1 ≤ finrank K (W 6 ⊓ LinearMap.ker killEven.toLinearMap : Submodule K _) := by
    by_contra h
    exact qd ((Submodule.eq_bot_iff _).1 (Submodule.finrank_eq_zero.1 (Nat.lt_one_iff.1 (not_le.1 h))) _ mA)
  have h0 : f * g ≠ 0 := fun h => smul_ne_zero c0 v0 (e'.trans h)
  have hd : γ ∣ f * g := ⟨C c * u ^ 3, by rw [← e', smul_eq_C_mul]; ring⟩
  wlog hf' : γ ∣ f generalizing i j f g
  · exact this j i hj hi (by omega) g hg f hf (e'.trans (mul_comm ..)) (by rwa [mul_comm]) (by rwa [mul_comm])
      ((iγ.prime.dvd_or_dvd hd).resolve_left hf')
  obtain ⟨y, rfl⟩ := hf'
  have hu := isWeightedHomogeneous_X K addWeight 2
  obtain ⟨h9, hy⟩ := homogeneous_cofactor homogeneous.2.2.1 (hom hf) (left_ne_zero_of_mul h0)
  have y0 : y ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul h0)
  have e₁ : y * g = C c * u ^ 3 := mul_left_cancel₀ iγ.ne_zero (by rw [smul_eq_C_mul] at e'; linear_combination -e')
  obtain ⟨m, hm, as⟩ := (dvd_prime_pow (X_prime (i := 2)) 3).1
    (((c0.isUnit.map C).dvd_mul_left).1 (Dvd.intro _ e₁))
  have w₁ : m * 3 ≤ i - 9 := weight_le_of_dvd (hu.pow m) hy y0 as.symm.dvd
  have w₂ : i - 9 ≤ m * 3 := weight_le_of_dvd hy (hu.pow m) (by simp) as.dvd
  obtain ⟨κ, κ0, rfl⟩ := eq_smul_of_dvd hw (hu.pow m) (by rwa [show i - 9 = m * 3 by omega] at hy) y0 as.symm.dvd
  rw [mul_smul_comm, Submodule.smul_mem_iff _ κ0] at hf
  have mg : u ^ (3 - m) ∈ W j := by
    have : c • u ^ (3 - m) = κ • g := mul_left_cancel₀ (pow_ne_zero m (X_ne_zero 2)) (by
      rw [mul_smul_comm, mul_smul_comm, ← pow_add, Nat.add_sub_cancel' hm, ← smul_mul_assoc, e₁, smul_eq_C_mul])
    exact (Submodule.smul_mem_iff _ c0).1 (by rw [this]; exact (W j).smul_mem κ hg)
  rcases (by omega : m = 0 ∧ i = 9 ∧ j = 9 ∨ m = 1 ∧ i = 12 ∧ j = 6 ∨ m = 2 ∧ i = 15) with
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have n9 : 2 ≤ gain I W 9 := by
      by_contra h
      obtain ⟨c, e⟩ := G.exists_smul (hI _ (by omega)) (by omega) mg (by simp) hf
      simpa [γ] using congrArg (eval ![1, 0, 0, 1]) e
    by_cases h12 : gain I W 12 ≤ 2
    · have := pair h12
      omega
    · exact one_cubic G hI hom mq (by omega) (by omega) (by omega) (by omega) (by omega)
  · have mu2 : u ^ 2 ∈ W 6 ⊓ LinearMap.ker killOdd.toLinearMap := ⟨mg, by simp [killOdd]⟩
    have muv : u * v ∈ W 6 ⊓ LinearMap.ker killOdd.toLinearMap := by simpa using sub_mem mB mu2
    have ind : ∀ c : K, c • u ^ 2 ≠ (u * v : B K) := fun c e => by
      have e₁ := congrArg (eval ![0, 0, 1, 0]) e
      have e₂ := congrArg (eval ![0, 0, 1, 1]) e
      simp at e₁ e₂
      exact one_ne_zero (e₂.symm.trans e₁)
    have b₂ : 2 ≤ finrank K (W 6 ⊓ LinearMap.ker killOdd.toLinearMap : Submodule K _) := by
      by_contra h
      obtain ⟨c, e⟩ := smul_of_finrank (by omega) mu2 (by simp) muv
      exact ind c e.symm
    have me : (u * v - q * d) ^ 2 ∈ W 12 := by
      convert add_mem hf (sub_mem mq mr) using 1
      simp only [γ, ρ]; ring
    have li : LinearIndependent K ![d * ρ, u ^ 3 * v, ((u * v - q * d) ^ 2 : B K)] :=
      Fintype.linearIndependent_iff.2 fun s hs => by
        have e₁ := congrArg (eval ![0, 1, 1, 0]) hs
        have e₂ := congrArg (eval ![1, 0, 0, 0]) hs
        have e₃ := congrArg (eval ![0, 0, 1, 1]) hs
        simp [Fin.sum_univ_three, ρ] at e₁ e₂ e₃
        intro i
        fin_cases i
        exacts [e₁, (by linear_combination e₃ - e₂ + e₁ : s 1 = 0), (by linear_combination e₂ - e₁ : s 2 = 0)]
    have hT : Submodule.span K (Set.range ![d * ρ, u ^ 3 * v, ((u * v - q * d) ^ 2 : B K)]) ≤ W 12 :=
      Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; fin_cases i; exacts [mq, mr, me])
    have rank : _ = 3 := (finrank_span_eq_card li).trans (Fintype.card_fin _)
    have n12' : 3 ≤ gain I W 12 := by
      have := G.fin 12
      rw [Grades.gain_eq (hI _ (by omega)), ← rank]
      exact Submodule.finrank_mono hT
    by_cases ha : finrank K (W 6 ⊓ LinearMap.ker killEven.toLinearMap : Submodule K _) ≤ 1 ∧ gain I W 5 = 0 ∧
      gain I W 7 = 0 ∧ gain I W 8 = 0 ∧ gain I W 10 = 0
    · exact one_cubic G hI hom mq ha.1 ha.2.1 ha.2.2.1 ha.2.2.2.1 ha.2.2.2.2
    have le := G.le_of_finrank (J := LinearMap.ker (aeval ![(0 : K), 1, 1, 0]).toLinearMap) (hI 12 (by omega)) hT
      (le_trans (by omega) rank.ge) fun p hp hp' => by
        obtain ⟨s, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 hp
        suffices s 0 = 0 by simp [Fin.sum_univ_three, this]
        simp only [Fin.sum_univ_three, Matrix.cons_val] at hp'
        by_contra s0
        obtain ⟨i, j, hi, hj, e, f, hf, g, hg, e'⟩ := id hp'
        by_cases h3 : i % 3 = 0
        · rcases (by omega : i = 9 ∨ j = 9 ∨ i = 6 ∧ j = 6) with rfl | rfl | ⟨rfl, rfl⟩
          · rw [zero G hI (by omega) (by omega) hf, zero_mul] at e'
            exact s0 (by simpa [ρ] using congrArg (eval ![0, 1, 1, 0]) e')
          · rw [zero G hI (by omega) (by omega) hg, mul_zero] at e'
            exact s0 (by simpa [ρ] using congrArg (eval ![0, 1, 1, 0]) e')
          · obtain ⟨f₁, f₂, ef⟩ := pair_of_finrank (by omega) mu2 muv (by simp) ind (split f hf).2
            obtain ⟨g₁, g₂, eg⟩ := pair_of_finrank (by omega) mu2 muv (by simp) ind (split g hg).2
            exact s0 (net (hom hf) (hom hg) ef.symm eg.symm e'.symm)
        · have e₁ := congrArg killEven e'
          rw [map_mul killEven f, (parts (hom hf)).1 h3, zero_mul] at e₁
          have e₂ := congrArg (eval ![0, 0, 1, 1]) e₁
          have e₃ := congrArg (eval ![0, 0, 1, -1]) e₁
          simp [killEven] at e₂ e₃
          have s₂ : s 2 = 0 := mul_left_cancel₀ h2 (by linear_combination e₂ + e₃)
          have s₁ : s 1 = 0 := by linear_combination e₂ - s₂
          rw [s₁, s₂, zero_smul, zero_smul, add_zero, add_zero] at hp'
          have := pair_of_prod G hI hom hp' s0
          omega
    simpa [ρ] using le (Submodule.subset_span ⟨0, rfl⟩)
  · have := G.gain_pos (hI _ (by omega)) hf (mul_ne_zero iγ.ne_zero (by simp))
    have := pair (by omega)
    omega

omit G hI hom h2

/-- Eleven multiplications suffice: the lines of `ladder-coz-8m3s`. -/
theorem program : ∃ V : Submodule K (B K), HReach addWeight 11 V ∧
    ∀ t ∈ Formulas.ladder_coz_8m3s.prog.eval [q, r, u, v], t ∈ V := by
  have hq := isWeightedHomogeneous_X K addWeight 0
  have hr := isWeightedHomogeneous_X K addWeight 1
  have hu := isWeightedHomogeneous_X K addWeight 2
  have hv := isWeightedHomogeneous_X K addWeight 3
  -- a step keeps what is known
  have step : ∀ {k V} {S : List (B K)} (f g : B K) {i j}, (HReach addWeight k V ∧ ∀ t ∈ S, t ∈ V) →
      IsWeightedHomogeneous addWeight f i → IsWeightedHomogeneous addWeight g j → ((∀ t ∈ S, t ∈ V) → f ∈ V ∧ g ∈ V) →
      ∃ V', HReach addWeight (k + 1) V' ∧ ∀ t ∈ f * g :: S, t ∈ V' := fun f g _ _ h hf hg hm =>
    ⟨_, h.1.step (hm h.2).1 (hm h.2).2 hf hg, List.forall_mem_cons.2
      ⟨new_mem _ _, fun t ht => Submodule.mem_sup_left (h.2 t ht)⟩⟩
  obtain ⟨D, eD⟩ : ∃ D, D = (q - r) * (q - r) := ⟨_, rfl⟩
  have hD : IsWeightedHomogeneous addWeight D 4 := eD ▸ (hq.sub hr).mul (hq.sub hr)
  have he : IsWeightedHomogeneous addWeight (u * v - q * D) 6 := (hu.mul hv).sub (hq.mul hD)
  have hf : IsWeightedHomogeneous addWeight (u * u + (u * v - q * D)) 6 := (hu.mul hu).add he
  have hg : IsWeightedHomogeneous addWeight (u * v * (u * u + (u * v - q * D)) - u * u * (r * D)) 12 :=
    ((hu.mul hv).mul hf).sub ((hu.mul hu).mul (hr.mul hD))
  obtain ⟨V₁, s₁⟩ := step (S := [q, r, u, v]) (q - r) (q - r) ⟨.base, by simp [X_mem_inputs]⟩ (hq.sub hr) (hq.sub hr)
    (by simp +contextual [sub_mem])
  rw [← eD] at s₁
  obtain ⟨V₂, s₂⟩ := step u v s₁ hu hv (by simp +contextual)
  obtain ⟨V₃, s₃⟩ := step u u s₂ hu hu (by simp +contextual)
  obtain ⟨V₄, s₄⟩ := step q D s₃ hq hD (by simp +contextual)
  obtain ⟨V₅, s₅⟩ := step r D s₄ hr hD (by simp +contextual)
  obtain ⟨V₆, s₆⟩ := step _ _ s₅ (hu.mul hv) hf (by simp +contextual [add_mem, sub_mem])
  obtain ⟨V₇, s₇⟩ := step _ _ s₆ (hu.mul hu) (hr.mul hD) (by simp +contextual)
  obtain ⟨V₈, s₈⟩ := step _ _ s₇ (hu.mul hu) (hu.mul hv) (by simp +contextual)
  obtain ⟨V₉, s₉⟩ := step _ _ s₈ he he (by simp +contextual [sub_mem])
  obtain ⟨V₁₀, s₁₀⟩ := step _ _ s₉ (hu.mul hu) hg (by simp +contextual [sub_mem])
  obtain ⟨V, s, hm⟩ := step _ _ s₁₀ (hf.sub (hq.mul hD)) ((he.mul he).sub hg) fun hm =>
    ⟨sub_mem (add_mem (hm _ (by simp)) (sub_mem (hm _ (by simp)) (hm _ (by simp)))) (hm _ (by simp)),
      sub_mem (hm _ (by simp)) (sub_mem (hm _ (by simp)) (hm _ (by simp)))⟩
  simp only [List.forall_mem_cons] at hm
  obtain ⟨m₁, m₂, m₃, m₄, m₅, m₆, -⟩ := hm
  refine ⟨V, s, ?_⟩
  simp only [eval_prog, List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, by simp⟩
  · convert add_mem (sub_mem m₃ (sub_mem m₆ m₅)) m₄ using 1
    simp only [ρ, eD]; ring
  · convert m₄ using 1
    ring
  · convert add_mem m₂ m₁ using 1
    simp only [μ, eD]; ring
  · convert m₂ using 1
    simp only [γ, eD]; ring

/-- STATUS: Over any field of characteristic not 2, among the division-free programs from the independent variables
`q, r, u, v` in which every factor is homogeneous for their weights 2, 2, 3, 3, the least number of multiplications for the four results of
`ladder-coz-8m3s` (a ladder step over one denominator) is exactly eleven. -/
theorem isLeast_eleven (h2 : (2 : K) ≠ 0) : IsLeast {k | ∃ V : Submodule K (B K), HReach addWeight k V ∧
    ∀ t ∈ Formulas.ladder_coz_8m3s.prog.eval [q, r, u, v], t ∈ V} 11 := by
  refine ⟨program, fun k ⟨V, hV, hm⟩ => ?_⟩
  simp only [eval_prog, List.forall_mem_cons] at hm
  obtain ⟨hd, hρ, hγ, hμ⟩ := homogeneous (K := K)
  have hu := isWeightedHomogeneous_X K addWeight 2
  exact eleven_le (hV.grades (by decide))
    (fun e he => part_inputs_eq_bot (by omega) fun i => by fin_cases i <;> simp [addWeight] <;> omega)
    (fun h => (mem_part.1 h).2) h2 (mem_part.2 ⟨hm.1, hd.mul hρ⟩)
    (mem_part.2 ⟨hm.2.1, (hu.pow 3).mul (isWeightedHomogeneous_X K addWeight 3)⟩)
    (mem_part.2 ⟨hm.2.2.1, hd.mul hμ⟩) (mem_part.2 ⟨hm.2.2.2.1, (hu.pow 3).mul hγ⟩)

end NistP.LowerBound.Ladder
