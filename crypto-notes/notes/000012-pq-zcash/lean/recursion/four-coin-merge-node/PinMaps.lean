import Mathlib
import RadiusTwoBPin
import ChainedDigits
/-! The pin maps of Lemma 4, and Theorem 2 in the ring of Section E. -/

namespace RadiusPins
set_option linter.deprecated false
set_option linter.unusedSectionVars false
open Finset Classical

/-! ### two sizes on the integers of a number field -/
section nf
open NumberField
variable {F : Type*} [Field F] [NumberField F]
/-- the vector of the embeddings; rms below is their root mean square -/
noncomputable def emb (a : 𝓞 F) : EuclideanSpace ℂ (F →ₐ[ℚ] ℂ) := WithLp.toLp 2 fun σ => σ (a : F)
noncomputable def rms (a : 𝓞 F) : ℝ := ‖emb a‖ / √(Module.finrank ℚ F)

theorem sub_nf (a b : 𝓞 F) : rms (a - b) ≤ rms a + rms b := by
  unfold rms
  have : emb (a - b) = emb a - emb b := by ext σ; simp [emb]
  rw [this, ← add_div]
  exact div_le_div_of_nonneg_right (norm_sub_le _ _) (Real.sqrt_nonneg _)

/-- mean of the absolute values of the embeddings -/
noncomputable def mean (a : 𝓞 F) : ℝ := (∑ σ : F →ₐ[ℚ] ℂ, ‖σ (a : F)‖) / Module.finrank ℚ F

lemma mean_nn (a : 𝓞 F) : 0 ≤ mean a := by unfold mean; positivity

lemma mean_sub (a b : 𝓞 F) : mean (a - b) ≤ mean a + mean b := by
  unfold mean
  rw [← add_div, ← sum_add_distrib]
  refine div_le_div_of_nonneg_right (sum_le_sum fun σ _ => ?_) (by positivity)
  simpa using norm_sub_le (σ (a : F)) (σ (b : F))

/-- Cauchy-Schwarz -/
lemma mean_mul (a b : 𝓞 F) : mean (a * b) ≤ rms a * rms b := by
  unfold mean rms
  rw [div_mul_div_comm, Real.mul_self_sqrt (by positivity), EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  simpa [emb] using Real.sum_mul_le_sqrt_mul_sqrt univ (fun σ : F →ₐ[ℚ] ℂ => ‖σ (a : F)‖) (fun σ => ‖σ (b : F)‖)

/-- the inequality of means -/
lemma amgm_nf (a : 𝓞 F) : ((Algebra.norm ℤ a).natAbs : ℝ) ≤ mean a ^ Module.finrank ℚ F := by
  set d := Module.finrank ℚ F with hd
  have hd0 : 0 < d := Module.finrank_pos
  have hc : Fintype.card (F →ₐ[ℚ] ℂ) = d := AlgHom.card ℚ F ℂ
  have h1 : ((Algebra.norm ℤ a).natAbs : ℝ) = ∏ σ : F →ₐ[ℚ] ℂ, ‖σ (a : F)‖ := by
    have := Algebra.norm_eq_prod_embeddings ℚ ℂ (a : F)
    rw [← norm_prod, ← this, ← Algebra.coe_norm_int]
    simp [Nat.cast_natAbs]
  have hdR : (0:ℝ) < d := by exact_mod_cast hd0
  have h2 := Real.geom_mean_le_arith_mean_weighted (univ : Finset (F →ₐ[ℚ] ℂ)) (fun _ => (d:ℝ)⁻¹)
    (fun σ => ‖σ (a : F)‖) (fun _ _ => by positivity)
    (by rw [sum_const, card_univ, hc, nsmul_eq_mul, mul_inv_cancel₀ hdR.ne']) (fun _ _ => by positivity)
  rw [Real.finset_prod_rpow _ _ (fun _ _ => by positivity), ← mul_sum] at h2
  have h3 := pow_le_pow_left₀ (by positivity) h2 d
  rw [Real.rpow_inv_natCast_pow (by positivity) hd0.ne'] at h3
  rw [h1, mean, ← hd, div_eq_inv_mul]; exact h3
end nf

namespace Proto
variable {R Y S V J C Ω Mid : Type*} [CommRing R]
    [AddCommGroup Y] [Module R Y] [AddCommGroup S] [Module R S] [AddCommGroup V] [Module R V]
    [Fintype C] [Fintype Ω] [Fintype Mid] [Fintype J] [DecidableEq J] {n : ℕ}

lemma unif_le {Z : Type*} [Fintype Z] (L : Law Ω) (ζ : Ω → Z)
    (hζ : ∀ r, L.P (fun ω => ζ ω = r) ≤ 1 / Fintype.card Z) (s : Finset Z) :
    L.P (fun ω => ζ ω ∈ s) ≤ s.card / Fintype.card Z := by
  calc _ ≤ L.E fun ω => ∑ r ∈ s, ind (ζ ω = r) :=
        L.E_mono fun ω => (ind_mono fun h => ⟨_, h, rfl⟩).trans (ind_exists_le s fun r => ζ ω = r)
    _ ≤ ∑ _r ∈ s, (1:ℝ) / Fintype.card Z := by rw [L.E_sum]; exact sum_le_sum fun r _ => hζ r
    _ = _ := by simp [div_eq_mul_inv]

/-- Lemma 4(i): R is finite and reduced, so a product of fields, each of size at least Q. -/
theorem power_pin_delta [Fintype R] [IsReduced R] (Q : ℕ) (hQ0 : 0 < Q)
    (hQ : ∀ I : Ideal R, I.IsMaximal → Q ≤ Nat.card (R ⧸ I)) (L : Law Ω) (ζ : Ω → R)
    (hζ : ∀ r, L.P (fun ω => ζ ω = r) ≤ 1 / Fintype.card R) (x : Fin n → R) (hx : x ≠ 0) :
    L.P (fun ω => ∑ i : Fin n, ζ ω ^ (i:ℕ) * x i = 0) ≤ ((n - 1 : ℕ) : ℝ) / Q := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
  have : ∃ I : Ideal R, I.IsPrime ∧ x i ∉ I := by
    by_contra h
    push Not at h
    exact hi (IsNilpotent.eq_zero (nilpotent_iff_mem_prime.2 h))
  obtain ⟨I, hp, hI⟩ := this
  have hm : I.IsMaximal := IsArtinianRing.isMaximal_of_isPrime I
  letI : Field (R ⧸ I) := Ideal.Quotient.field I
  letI : Fintype (R ⧸ I) := Fintype.ofFinite _
  have h1 := power_pin_bound (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective x
    ⟨i, fun h => hI (Ideal.Quotient.eq_zero_iff_mem.1 h)⟩
  have h2 := hQ I hm
  rw [Nat.card_eq_fintype_card] at h2
  refine le_trans (L.P_mono fun ω h => ?_) ((unif_le L ζ hζ
    (univ.filter fun ζ : R => ∑ i : Fin n, ζ^(i:ℕ) * x i = 0)).trans ?_)
  · exact mem_filter.2 ⟨mem_univ _, h⟩
  · rw [div_le_div_iff₀ (by exact_mod_cast Fintype.card_pos) (by exact_mod_cast hQ0)]
    exact_mod_cast (Nat.mul_le_mul_left _ h2).trans h1

/-- Theorem 2 with the pin map of Lemma 4(i): S = R, φ u = Σ ζ^i u_i, ζ uniform. -/
theorem slope_bound_pow_pin [Fintype R] [IsReduced R] (P : Proto R (Fin n → R) Y R V J C Ω Mid)
    (Q : ℕ) (hQ0 : 0 < Q) (hQ : ∀ I : Ideal R, I.IsMaximal → Q ≤ Nat.card (R ⧸ I))
    (ζ : Ω → R) (hζ : ∀ r, P.LΩ.P (fun ω => ζ ω = r) ≤ 1 / Fintype.card R)
    (hφ : ∀ ω u, P.φ ω u = ∑ i : Fin n, ζ ω ^ (i:ℕ) * u i) (μ e : ℝ)
    (hμ : ∀ j y, (P.Ls j).P (fun x => ¬ IsUnit (P.cv x - P.cv y)) ≤ μ) (he : P.MidErr e) (he0 : 0 ≤ e) :
    P.err ≤ e + Fintype.card J * μ + Fintype.card J * √(√(((n - 1 : ℕ) : ℝ) / Q))
      + (Fintype.card J + 1) * P.adv :=
  P.slope_fourthRoot μ _ e (by positivity) hμ (fun u u' _ _ _ h => by
    refine le_trans (P.LΩ.P_mono fun ω h => ?_) (power_pin_delta Q hQ0 hQ P.LΩ ζ hζ _ (sub_ne_zero.2 h))
    rw [← hφ, map_sub, h, sub_self]) he he0

open NumberField
variable (P : Proto R (Fin n → R) Y S V J C Ω Mid)

/-- Data of the pin map of Lemma 4(ii). ρ reduces the integers of F to R, and the kept factors are the
maps π s : R → K, with |K| = p. The norm is the root mean square of the embeddings. -/
structure SlotPin (F K I : Type*) [Field F] [NumberField F] [Field K] [Fintype K] [Fintype I] [DecidableEq I] where
  ρ : 𝓞 F →+* R
  π : I → R →+* K
  onto : ∀ s, Function.Surjective ((π s).comp ρ)
  distinct : Function.Injective fun s => RingHom.ker ((π s).comp ρ)
  ζ : Ω → I → K
  unif : ∀ r, P.LΩ.P (fun ω => ζ ω = r) ≤ 1 / Fintype.card (I → K)
  /-- φ is the tuple of the values Σ ζ_s^i π_s(u_i) (stated through its kernel) -/
  pin : ∀ ω u, P.φ ω u = 0 ↔ ∀ s, ∑ i : Fin n, ζ ω s ^ (i:ℕ) * π s (u i) = 0
  Γ : ℝ
  B : ℝ
  cl : C → 𝓞 F
  cl_eq : ∀ c, ρ (cl c) = P.cv c
  diff : ∀ c c', rms (cl c - cl c') ≤ Γ
  lift : ∀ z, P.short z → ∀ i, ∃ a, ρ a = z i ∧ rms a ≤ B

variable {F K I : Type*} [Field F] [NumberField F] [Field K] [Fintype K] [Fintype I] [DecidableEq I]

/-- Lemma 4(ii): δ = ((n-1)/p)^g with v+g factors, if (4ΓB)^d < p^(v+1). -/
theorem slot_pin_delta (D : P.SlotPin F K I) (v g : ℕ) (hI : v + g ≤ Fintype.card I)
    (hv : (4 * D.Γ * D.B) ^ Module.finrank ℚ F < (Fintype.card K : ℝ) ^ (v + 1))
    (u u' : Fin n → R) (hu : P.IsSlope u) (hu' : P.IsSlope u') (hne : u ≠ u') :
    P.LΩ.P (fun ω => P.φ ω u = P.φ ω u') ≤ (((n - 1 : ℕ) : ℝ) / Fintype.card K) ^ g := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
  obtain ⟨z1, z2, x, y, s1, s2, hc, rfl⟩ := hu
  obtain ⟨z3, z4, x', y', s3, s4, hc', rfl⟩ := hu'
  obtain ⟨a1, e1, b1⟩ := D.lift z1 s1 i
  obtain ⟨a2, e2, b2⟩ := D.lift z2 s2 i
  obtain ⟨a3, e3, b3⟩ := D.lift z3 s3 i
  obtain ⟨a4, e4, b4⟩ := D.lift z4 s4 i
  set u := P.slope z1 z2 x y with hu
  set u' := P.slope z3 z4 x' y' with hu'
  set a : 𝓞 F := (D.cl x' - D.cl y') * (a1 - a2) - (D.cl x - D.cl y) * (a3 - a4) with ha
  have hb : mean a ≤ 4 * D.Γ * D.B := by
    have r0 : ∀ t : 𝓞 F, 0 ≤ rms t := fun t => by unfold rms; positivity
    have p : ∀ c c' (t t' : 𝓞 F), rms t ≤ D.B → rms t' ≤ D.B →
        mean ((D.cl c - D.cl c') * (t - t')) ≤ D.Γ * (2 * D.B) := fun c c' t t' h h' =>
      (mean_mul _ _).trans (mul_le_mul (D.diff c c') (by linarith [sub_nf t t']) (r0 _)
        ((r0 _).trans (D.diff c c')))
    linarith [mean_sub ((D.cl x' - D.cl y') * (a1 - a2)) ((D.cl x - D.cl y) * (a3 - a4)),
      p x' y' a1 a2 b1 b2, p x y a3 a4 b3 b4]
  have key : D.ρ a = ((P.cv x - P.cv y) * (P.cv x' - P.cv y')) * (u i - u' i) := by
    have i1 := Ring.inverse_mul_cancel _ hc
    have i2 := Ring.inverse_mul_cancel _ hc'
    simp only [ha, hu, hu', slope, map_sub, map_mul, map_smul, D.cl_eq, e1, e2, e3, e4,
      Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    linear_combination (-(P.cv x' - P.cv y') * (z1 i - z2 i)) * i1
      + ((P.cv x - P.cv y) * (z3 i - z4 i)) * i2
  have ha0 : a ≠ 0 := fun h => by
    rw [h, map_zero] at key
    exact hi (sub_eq_zero.1 (((hc.mul hc').mul_right_eq_zero).1 key.symm))
  let ker : I → Ideal (𝓞 F) := fun s => RingHom.ker ((D.π s).comp D.ρ)
  have hs := slot_pin_norm (Fintype.card K) v Fintype.card_pos (univ.image ker)
    (fun J hJ => by
      obtain ⟨s, -, rfl⟩ := mem_image.1 hJ
      exact RingHom.ker_isMaximal_of_surjective _ (D.onto s))
    (fun J hJ => by
      obtain ⟨s, -, rfl⟩ := mem_image.1 hJ
      rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, ← Nat.card_eq_fintype_card]
      exact Nat.card_congr (RingHom.quotientKerEquivOfSurjective (D.onto s)).toEquiv) a ha0
    (by
      have := ((amgm_nf a).trans (pow_le_pow_left₀ (mean_nn a) hb _)).trans_lt hv
      exact_mod_cast this)
  have hs' : (univ.filter fun s => a ∈ ker s).card ≤ v := by
    refine le_trans (card_le_card_of_injOn ker (fun s hs => ?_) D.distinct.injOn) hs
    exact mem_coe.2 (mem_filter.2 ⟨mem_image_of_mem _ (mem_univ _), (mem_filter.1 (mem_coe.1 hs)).2⟩)
  have hg : g ≤ (univ.filter fun s => a ∈ ker s)ᶜ.card := by rw [card_compl]; omega
  obtain ⟨G, hG, rfl⟩ := exists_subset_card_eq hg
  have h1 := slot_pin_coins (fun s i => D.π s ((u - u') i)) G fun s hs h => by
    have h2 := congrFun h i
    refine (mem_compl.1 (hG hs)) (mem_filter.2 ⟨mem_univ _, ?_⟩)
    simp only [ker, RingHom.mem_ker, RingHom.comp_apply]
    rw [Pi.sub_apply] at h2
    rw [key, map_mul, h2]; simp
  refine le_trans (P.LΩ.P_mono fun ω h => ?_) ((unif_le P.LΩ D.ζ D.unif (univ.filter fun ζ : I → K =>
    ∀ s, ∑ i : Fin n, ζ s^(i:ℕ) * D.π s ((u - u') i) = 0)).trans ?_)
  · exact mem_filter.2 ⟨mem_univ _, (D.pin ω _).1 (by rw [map_sub, h, sub_self])⟩
  · rw [div_pow, div_le_div_iff₀ (by exact_mod_cast Fintype.card_pos)
      (pow_pos (by exact_mod_cast Fintype.card_pos) _)]
    exact_mod_cast h1

/-- Theorem 2 with the pin map of Lemma 4(ii). -/
theorem slope_bound_slot_pin (D : P.SlotPin F K I) (v g : ℕ) (hI : v + g ≤ Fintype.card I)
    (hv : (4 * D.Γ * D.B) ^ Module.finrank ℚ F < (Fintype.card K : ℝ) ^ (v + 1)) (μ e : ℝ)
    (hμ : ∀ j y, (P.Ls j).P (fun x => ¬ IsUnit (P.cv x - P.cv y)) ≤ μ) (he : P.MidErr e) (he0 : 0 ≤ e) :
    P.err ≤ e + Fintype.card J * μ + Fintype.card J * √(√((((n - 1 : ℕ) : ℝ) / Fintype.card K) ^ g))
      + (Fintype.card J + 1) * P.adv :=
  P.slope_fourthRoot μ _ e (by positivity) hμ (fun u u' a b _ h => P.slot_pin_delta D v g hI hv u u' a b h) he he0
end Proto

/-- an R-linear pin with the kernel required by SlotPin.pin: S = ∏_s R/ker π_s, ζ_s lifted to R -/
noncomputable def pinMap {R K I : Type*} [CommRing R] [Field K] {n : ℕ} (π : I → R →+* K) (l : I → R) :
    (Fin n → R) →ₗ[R] (∀ s, R ⧸ RingHom.ker (π s)) :=
  LinearMap.pi fun s => (RingHom.ker (π s)).mkQ ∘ₗ ∑ i : Fin n, l s ^ (i:ℕ) • LinearMap.proj i
theorem pinMap_ker {R K I : Type*} [CommRing R] [Field K] {n : ℕ} (π : I → R →+* K) (l : I → R)
    (x : Fin n → R) : pinMap π l x = 0 ↔ ∀ s, ∑ i : Fin n, π s (l s) ^ (i:ℕ) * π s (x i) = 0 := by
  rw [funext_iff]
  refine forall_congr' fun s => ?_
  simp only [pinMap, LinearMap.pi_apply, LinearMap.comp_apply, Pi.zero_apply, Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero, RingHom.mem_ker, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.proj_apply, smul_eq_mul]
  simp [map_sum]

/-! ### the ring of Section E -/
section ringE
open Polynomial ChainedDigits
abbrev q : ℕ := 2 ^ 40 + 141

theorem q_prime : q.Prime := by
  refine lucas_primality 1099511627917 (2 : ZMod 1099511627917) (by reduce_mod_char) fun r hr hd => ?_
  have h : 1099511627917 - 1 = [2, 2, 3, 13, 13, 10867, 49891].prod := by norm_num
  rw [h] at hd
  obtain ⟨a, ha, hra⟩ := (Prime.dvd_prod_iff hr.prime).mp hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  have hpa : a.Prime := by rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hr hpa).mp hra
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (reduce_mod_char; decide)
instance : Fact q.Prime := ⟨q_prime⟩

/-- Z_p[X]/(X^d + 1) -/
abbrev Rp (p d : ℕ) := AdjoinRoot (X ^ d + 1 : (ZMod p)[X])
abbrev Rq := Rp q 128

section prime
variable (p d : ℕ) [Fact p.Prime] [NeZero d]
instance : Finite (Rp p d) := by
  have h : (X ^ d + 1 : (ZMod p)[X]).Monic := by
    simpa using monic_X_pow_add_C (1 : ZMod p) (NeZero.ne d)
  haveI := (AdjoinRoot.powerBasis' h).finite
  exact Module.finite_of_finite (ZMod p)
noncomputable instance : Fintype (Rp p d) := Fintype.ofFinite _

omit [NeZero d] in
lemma reduced (hp : ¬ p ∣ d) : IsReduced (Rp p d) := by
  have h : (X ^ d + 1 : (ZMod p)[X]).Separable := by
    have := separable_X_pow_sub_C (n := d) (-1 : ZMod p)
      (by rwa [Ne, ZMod.natCast_eq_zero_iff]) (neg_ne_zero.2 one_ne_zero)
    rwa [map_neg, map_one, sub_neg_eq_add] at this
  exact (Ideal.isRadical_iff_quotient_reduced _).1 (isRadical_iff_span_singleton.1 h.squarefree.isRadical)

lemma factor_pow (hp : p ≠ 2) (k : ℕ) (hk : 2 ^ k = d) (I : Ideal (Rp p d)) (hI : I.IsMaximal) :
    ∃ f, 0 < f ∧ Nat.card (Rp p d ⧸ I) = p ^ f ∧ 2 ^ (k + 1) ∣ p ^ f - 1 := by
  letI := Ideal.Quotient.field I
  letI : Fintype (Rp p d ⧸ I) := Fintype.ofFinite _
  haveI : CharP (Rp p d ⧸ I) p := (CharP.charP_iff_prime_eq_zero Fact.out).2 (by
    rw [← map_natCast ((Ideal.Quotient.mk I).comp (AdjoinRoot.of _)), ZMod.natCast_self, map_zero])
  obtain ⟨f, -, hf⟩ := FiniteField.card (Rp p d ⧸ I) p
  obtain ⟨x, hx⟩ : ∃ x : Rp p d ⧸ I, x ^ 2 ^ k = -1 := by
    have h := AdjoinRoot.eval₂_root (X ^ d + 1 : (ZMod p)[X])
    rw [eval₂_add, eval₂_X_pow, eval₂_one] at h
    refine ⟨Ideal.Quotient.mk I (AdjoinRoot.root _), ?_⟩
    rw [← map_pow, hk, eq_neg_of_add_eq_zero_left h, map_neg, map_one]
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have ho : orderOf x = 2 ^ (k + 1) := orderOf_eq_prime_pow
    (by rw [hx]; exact Ring.neg_one_ne_one_of_char_ne_two (by rwa [ringChar.eq _ p]))
    (by rw [pow_succ 2 k, pow_mul, hx, neg_one_sq])
  have hx0 : x ≠ 0 := fun e => by
    rw [e, zero_pow (by positivity)] at hx; exact one_ne_zero (neg_eq_zero.1 hx.symm)
  refine ⟨f, f.pos, by rw [Nat.card_eq_fintype_card, hf], ?_⟩
  rw [← ho, ← hf]
  exact orderOf_dvd_of_pow_eq_one (FiniteField.pow_card_sub_one_eq_one x hx0)

omit [NeZero d] in
lemma unit_of_ne (x y : ℕ) (h : (x : ZMod p) - y ≠ 0) : IsUnit ((x : Rp p d) - y) := by
  have := (IsUnit.mk0 _ h).map (AdjoinRoot.of (X ^ d + 1 : (ZMod p)[X]))
  rwa [map_sub, map_natCast, map_natCast] at this
end prime

instance : IsReduced Rq := reduced q 128 (by norm_num)

/-- Each factor of R_q has at least q^64 elements. -/
theorem factor_card (I : Ideal Rq) (hI : I.IsMaximal) : q ^ 64 ≤ Nat.card (Rq ⧸ I) := by
  obtain ⟨f, h0, hf, hd⟩ := factor_pow q 128 (by norm_num) 7 rfl I hI
  have key : ∀ g < 64, 0 < g → ¬ 2 ^ (7 + 1) ∣ q ^ g - 1 := by decide +kernel
  rw [hf]
  exact Nat.pow_le_pow_right (by norm_num) (not_lt.1 fun h => key f h h0 hd)

/-- the vector over R_q with the given integer coefficients -/
noncomputable def red {n : ℕ} (x : Fin n × Fin 128 → ℤ) : Fin n → Rq :=
  fun i => ∑ t : Fin 128, x (i, t) • AdjoinRoot.root _ ^ (t : ℕ)
/-- z has integer coefficients of Euclidean norm at most B -/
def Short {n : ℕ} (B : ℝ) (z : Fin n → Rq) : Prop := ∃ x, red x = z ∧ l2 x ≤ B

/-- Short B and Short (2B) meet the hypothesis on the two predicates of a protocol. -/
theorem Short.sub {n : ℕ} (B : ℝ) (z z' : Fin n → Rq) (h : Short B z) (h' : Short B z') :
    Short (2 * B) (z - z') := by
  obtain ⟨x, rfl, hx⟩ := h
  obtain ⟨x', rfl, hx'⟩ := h'
  exact ⟨x - x', by ext i; simp [red, sub_smul, sub_mul], by linarith [l2_sub x x']⟩

variable {Y V C Ω Mid : Type*} [AddCommGroup Y] [Module Rq Y] [AddCommGroup V] [Module Rq V]
  [Fintype C] [Fintype Ω] [Fintype Mid] (P : Proto Rq (Fin 390 → Rq) Y Rq V (Fin 10) C Ω Mid)

/-- With the norm as second predicate, what the reduction finds is a 2B-solution for A. -/
theorem solves_iff (B : ℝ) (h : P.short2 = Short (2 * B)) (v : Fin 390 → Rq) :
    P.Solves v ↔ v ≠ 0 ∧ ∃ x, red x = v ∧ x ≠ 0 ∧ P.A (red x) = 0 ∧ l2 x ≤ 2 * B := by
  unfold Proto.Solves; rw [h]
  constructor
  · rintro ⟨h0, hA, x, rfl, hx⟩
    exact ⟨h0, x, rfl, fun e => h0 (by rw [e]; ext i; simp [red]), hA, hx⟩
  · rintro ⟨h0, x, rfl, -, hA, hx⟩
    exact ⟨h0, hA, x, rfl, hx⟩

set_option exponentiation.threshold 3000 in
/-- Theorem 2 in the ring of Section E, for ten columns of 390 rows and the pin map of Lemma 4(i). -/
theorem slope_bound_ringE (ζ : Ω → Rq) (hζ : ∀ r, P.LΩ.P (fun ω => ζ ω = r) ≤ 1 / Fintype.card Rq)
    (hφ : ∀ ω u, P.φ ω u = ∑ i : Fin 390, ζ ω ^ (i:ℕ) * u i) (μ e : ℝ)
    (hμ : ∀ j y, (P.Ls j).P (fun x => ¬ IsUnit (P.cv x - P.cv y)) ≤ μ) (he : P.MidErr e) (he0 : 0 ≤ e) :
    P.err ≤ e + 10 * μ + 1 / 2 ^ 630 + 11 * P.adv := by
  have h := P.slope_bound_pow_pin (q ^ 64) (by positivity) factor_card ζ hζ hφ μ e hμ he he0
  have h2 : √(√(((390 - 1 : ℕ) : ℝ) / (q ^ 64 : ℕ))) ≤ 1 / 2 ^ 634 := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩⟩
    rw [← pow_mul, div_pow, one_pow, ← pow_mul, div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast (by decide +kernel : (390 - 1) * 2 ^ (634 * (2 * 2)) ≤ 1 * q ^ 64)
  simp only [Fintype.card_fin, Nat.cast_ofNat] at h
  have : (10 : ℝ) * (1 / 2 ^ 634) ≤ 1 / 2 ^ 630 := by
    rw [show (2:ℝ) ^ 634 = 2 ^ 630 * 16 by norm_num [← pow_add]]
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [pow_pos (two_pos : (0:ℝ) < 2) 630]
  linarith

/-- the uniform law -/
noncomputable def unif (X : Type*) [Fintype X] [Nonempty X] : Law X :=
  ⟨fun _ => 1 / Fintype.card X, fun _ => by positivity, by simp⟩

lemma unif_pt {X : Type*} [Fintype X] [Nonempty X] (r : X) : (unif X).P (· = r) = 1 / Fintype.card X := by
  simp [Law.P, Law.E, unif, ind]

/-- An honest prover with integer columns xs. The challenges are the integers below m, and the middle
checks the first row of each column against t. -/
noncomputable def honest (m : ℕ) [NeZero m] (A : (Fin 390 → Rq) →ₗ[Rq] Y) (xs : Fin 10 → Fin 390 × Fin 128 → ℤ)
    (t : Fin 10 → Rq) (B : ℝ) : Proto Rq (Fin 390 → Rq) Y Rq Rq (Fin 10) (Fin m) Rq Unit where
  cv c := (c : ℕ)
  Ls _ := unif _
  short := Short B
  short2 := Short (2 * B)
  short_sub := Short.sub B
  A := A
  U0 := 0
  U j := A (red (xs j))
  LΩ := unif _
  φ ζ := ∑ i : Fin 390, ζ ^ (i : ℕ) • LinearMap.proj i
  F0 _ := 0
  F ζ j := ∑ i : Fin 390, ζ ^ (i : ℕ) * red (xs j) i
  LM _ := unif _
  Ev _ := LinearMap.proj 0
  V0 _ := 0
  Vv _ j := red (xs j) 0
  midOK _ := ∀ j, red (xs j) 0 = t j
  Rel w := ∀ j, w j 0 = t j
  z _ c := ∑ j, ((c j : ℕ) : Rq) • red (xs j)

/-- The hypotheses of slope_bound_ringE hold for it, with μ = 1/m and e = 0, and it is always accepted
if its claim is true and B is at least 10 m times the norm of every column. -/
theorem honest_bound (m : ℕ) [NeZero m] (hm : m ≤ q) (A : (Fin 390 → Rq) →ₗ[Rq] Y) (xs : Fin 10 → Fin 390 × Fin 128 → ℤ)
    (t : Fin 10 → Rq) (B : ℝ) :
    (honest m A xs t B).err ≤ 0 + 10 * (1 / m) + 1 / 2 ^ 630 + 11 * (honest m A xs t B).adv ∧
    ((∀ j, red (xs j) 0 = t j) → (∀ j, 10 * m * l2 (xs j) ≤ B) → ∀ σ c, (honest m A xs t B).acc σ c) := by
  have hφ : ∀ ω u, (honest m A xs t B).φ ω u = ∑ i : Fin 390, ω ^ (i:ℕ) * u i := fun ω u => by
    simp only [honest, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]
  refine ⟨slope_bound_ringE _ id (fun r => (unif_pt r).le) hφ _ _ (fun j y => ?_) (fun ω w _ h => ?_) le_rfl,
    fun ht hB σ c => ?_⟩
  · refine le_trans (Law.P_mono _ fun x hx => ?_) ((unif_pt y).le.trans (by rw [Fintype.card_fin]))
    by_contra hne
    have h0 : ((x : ℕ) : ZMod q) - (y : ℕ) ≠ 0 := fun e => hne (Fin.ext
      (Nat.ModEq.eq_of_lt_of_lt ((ZMod.natCast_eq_natCast_iff _ _ _).1 (sub_eq_zero.1 e))
        (x.2.trans_le hm) (y.2.trans_le hm)))
    have := unit_of_ne q 128 _ _ h0
    exact hx this
  · have : ∀ u, ind ((honest m A xs t B).midOK (ω, u) ∧
        ∀ j, (honest m A xs t B).Vv (ω, u) j = (honest m A xs t B).Ev (ω, u) (w j)) = 0 := fun u =>
      if_neg fun ⟨a, b⟩ => h fun j => (b j).symm.trans (a j)
    simp only [Law.P, this, Law.E_const, le_refl]
  · refine Proto.acc_honest _ 0 (fun j => red (xs j)) σ c ht (zero_add _).symm
      ⟨∑ j, ((c j : ℕ) : ℤ) • xs j, ?_, ?_⟩ ⟨(map_zero _).symm, fun _ => rfl⟩
      ⟨(map_zero _).symm, fun _ => (hφ _ _).symm⟩ ⟨(map_zero _).symm, fun _ => rfl⟩
    · ext i
      simp only [honest, red, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sum_smul, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun j _ => sum_congr rfl fun t _ => by simp only [zsmul_eq_mul]; push_cast; ring
    · have e : (WithLp.toLp 2 (fun i => ((∑ j, ((c j : ℕ) : ℤ) • xs j) i : ℝ)) : EuclideanSpace ℝ _) =
          ∑ j, ((c j : ℕ) : ℝ) • WithLp.toLp 2 (fun i => (xs j i : ℝ)) := by
        ext i; simp
      rw [l2, e]
      refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ (B / 10) fun j _ => ?_).trans (by simp; linarith))
      have h1 : ((c j : ℕ) : ℝ) ≤ m := by exact_mod_cast (c j).2.le
      have h2 := hB j
      have h3 : 0 ≤ l2 (xs j) := norm_nonneg _
      rw [norm_smul, Real.norm_natCast]
      show _ * l2 (xs j) ≤ _
      nlinarith

set_option exponentiation.threshold 700 in
/-- With 16 challenges and coefficients in {-1, 0, 1}, every B of at least 35,840 serves, the page's
β = 2^15.54 among them: a true claim is always accepted, the reduction finds nothing, and the bound is below 1. -/
theorem honest_page (A : (Fin 390 → Rq) →ₗ[Rq] Y) (xs : Fin 10 → Fin 390 × Fin 128 → ℤ) (B : ℝ)
    (hx : ∀ j i, |xs j i| ≤ 1) (hB : 35840 ≤ B) :
    (∀ σ c, (honest 16 A xs (fun j => red (xs j) 0) B).acc σ c) ∧
    (honest 16 A xs (fun j => red (xs j) 0) B).adv = 0 ∧
    (honest 16 A xs (fun j => red (xs j) 0) B).err ≤ 10 / 16 + 1 / 2 ^ 630 := by
  obtain ⟨h1, h2⟩ := honest_bound 16 (by norm_num) A xs (fun j => red (xs j) 0) B
  have h0 : (honest 16 A xs (fun j => red (xs j) 0) B).adv = 0 :=
    Proto.adv_zero _ fun _ _ _ _ _ => rfl
  refine ⟨h2 (fun _ => rfl) fun j => ?_, h0, ?_⟩
  · have : l2 (xs j) ≤ 224 := by
      rw [l2, EuclideanSpace.norm_eq]
      refine Real.sqrt_le_iff.2 ⟨by norm_num, (sum_le_card_nsmul _ _ 1 fun i _ => ?_).trans (by simp; norm_num)⟩
      have : |(xs j i : ℝ)| ≤ 1 := by exact_mod_cast hx j i
      exact pow_le_one₀ (norm_nonneg _) this
    push_cast; linarith
  · rw [h0] at h1; push_cast at h1; linarith
end ringE

/-! ### an instance of SlotPin -/
section slot
open NumberField
lemma rms_one (F : Type*) [Field F] [NumberField F] : rms (1 : 𝓞 F) = 1 := by
  have hd : (0:ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  rw [rms, EuclideanSpace.norm_eq]
  simp only [emb, map_one, norm_one, one_pow, sum_const, card_univ, AlgHom.card, nsmul_eq_mul, mul_one]
  exact div_self (Real.sqrt_pos.2 hd).ne'

noncomputable def ρq : 𝓞 ℚ →+* ZMod q := (Int.castRingHom _).comp Rat.ringOfIntegersEquiv.toRingHom

/-- one column of n integers of size at most B modulo q, challenges 0 and 1, one factor -/
noncomputable def slotProto (n : ℕ) (B : ℝ) : Proto (ZMod q) (Fin n → ZMod q) PUnit (ZMod q) PUnit Unit Bool
    (Unit → ZMod q) Unit where
  cv c := if c then 1 else 0
  Ls _ := unif _
  short z := ∀ i, ∃ a, ρq a = z i ∧ rms a ≤ B
  short2 z := ∀ i, ∃ a, ρq a = z i ∧ rms a ≤ 2 * B
  short_sub x y hx hy i := by
    obtain ⟨a, ha, h⟩ := hx i
    obtain ⟨b, hb, h'⟩ := hy i
    exact ⟨a - b, by simp [ha, hb], by linarith [sub_nf a b]⟩
  A := 0
  U0 := 0
  U _ := 0
  LΩ := unif _
  φ ζ := ∑ i : Fin n, ζ () ^ (i : ℕ) • LinearMap.proj i
  F0 _ := 0
  F _ _ := 0
  LM _ := unif _
  Ev _ := 0
  V0 _ := 0
  Vv _ _ := 0
  midOK _ := True
  Rel _ := True
  z _ _ := 0

/-- SlotPin over the rationals, with Γ = 1 -/
noncomputable def slotPin (n : ℕ) (B : ℝ) : (slotProto n B).SlotPin ℚ (ZMod q) Unit where
  ρ := ρq
  π _ := RingHom.id _
  onto _ := (ZMod.intCast_surjective).comp Rat.ringOfIntegersEquiv.surjective
  distinct := Function.injective_of_subsingleton _
  ζ := id
  unif r := (unif_pt r).le
  pin ω u := by simp [slotProto, Unique.forall_iff]
  Γ := 1
  B := B
  cl c := if c then 1 else 0
  cl_eq c := by cases c <;> simp [slotProto]
  diff c c' := by
    have h0 : rms (0 : 𝓞 ℚ) = 0 := by simp [rms, emb, EuclideanSpace.norm_eq]
    have := sub_nf (0 : 𝓞 ℚ) 1
    cases c <;> cases c' <;> simp_all [rms_one]
  lift _ h := h
end slot

end RadiusPins
#print axioms RadiusPins.Proto.power_pin_delta
#print axioms RadiusPins.Proto.slot_pin_delta
#print axioms RadiusPins.Proto.slope_bound_pow_pin
#print axioms RadiusPins.Proto.slope_bound_slot_pin
#print axioms RadiusPins.pinMap_ker
#print axioms RadiusPins.Short.sub
#print axioms RadiusPins.solves_iff
#print axioms RadiusPins.slope_bound_ringE
#print axioms RadiusPins.honest_bound
#print axioms RadiusPins.honest_page
#print axioms RadiusPins.slotPin
