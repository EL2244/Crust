import Ring256
import OracleSearch
/-! Lemma D2(i) and (ii): few vectors are short, so a uniform matrix sends none of them to zero. -/
open Finset Counting Ring256 Real
namespace ShortVectorCount

/-- θ(s) = Σ_k exp(-2π²s²k²) -/
noncomputable def θ (s : ℝ) : ℝ := ∑' k : ℤ, exp (-2 * π ^ 2 * s ^ 2 * k ^ 2)
/-- n(Y, D) = (√(2πe) Y θ(Y))^D -/
noncomputable def n (Y : ℝ) (D : ℕ) : ℝ := (√(2 * π * exp 1) * Y * θ Y) ^ D

/-- the vectors with l entries in R and root mean square at most Y -/
def ball (l : ℕ) (Y : ℝ) : Set (Fin l → R) := {v | rms v ≤ Y}

/-- R_q = R/qR -/
abbrev Rq (q : ℕ) := R ⧸ Ideal.span {(q : R)}
noncomputable abbrev red (q : ℕ) : R →+* Rq q := Ideal.Quotient.mk _
/-- a matrix [b | A] over R_q, by rows -/
abbrev Mat (q μ l : ℕ) := Fin μ → Rq q × (Fin l → Rq q)
/-- b u + A s + e modulo q -/
noncomputable def com {q μ l : ℕ} (M : Mat q μ l) (u : R) (s : Fin l → R) (e : Fin μ → R) : Fin μ → Rq q :=
  fun i => (M i).1 * red q u + ∑ j, (M i).2 j * red q (s j) + red q (e i)

/-- every kernel vector (u, s, e) within the radii Y₁, Y₂, Y₃ has u = 0 -/
def Binds {q μ l : ℕ} (M : Mat q μ l) (Y₁ Y₂ Y₃ : ℝ) : Prop :=
  ∀ u s e, rms ![u] ≤ Y₁ → rms s ≤ Y₂ → rms e ≤ Y₃ → com M u s e = 0 → u = 0

/-! ## Part (i) -/
theorem gauss {a : ℝ} (ha : 0 < a) : (Summable fun k : ℤ => exp (-a * k ^ 2)) ∧
    ∑' k : ℤ, exp (-a * k ^ 2) ≤ 1 + 2 / (exp a - 1) := by
  have h1 : exp (-a) < 1 := by simpa using ha
  have g := hasSum_geometric_of_lt_one (exp_pos (-a)).le h1
  have h : HasSum (fun k : ℤ => exp (-a) ^ k.natAbs) ((1 - exp (-a))⁻¹ + exp (-a) * (1 - exp (-a))⁻¹) :=
    HasSum.of_nat_of_neg_add_one (by simpa using g) (by
      convert g.mul_left (exp (-a)) using 2 with k
      rw [show (-((k : ℤ) + 1)).natAbs = k + 1 by omega, pow_succ'])
  have le : ∀ k : ℤ, exp (-a * k ^ 2) ≤ exp (-a) ^ k.natAbs := fun k => by
    rw [← exp_nat_mul, exp_le_exp]
    have : (k.natAbs : ℝ) ≤ (k : ℝ) ^ 2 := by
      have : ((k.natAbs : ℤ) : ℝ) ≤ ((k ^ 2 : ℤ) : ℝ) := Int.cast_le.2 (Int.natAbs_le_self_sq k)
      simpa using this
    nlinarith
  have hs := Summable.of_nonneg_of_le (fun _ => (exp_pos _).le) le h.summable
  refine ⟨hs, (hs.tsum_le_tsum le h.summable).trans (le_of_eq ?_)⟩
  have : exp a - 1 ≠ 0 := sub_ne_zero.2 (by simpa using ha.ne')
  rw [h.tsum_eq, exp_neg]; have := exp_pos a; field_simp; ring

/-- ρ_Y(Z) = √(2π) Y θ(Y), by Poisson summation -/
theorem rho_eq {Y : ℝ} (hY : 0 < Y) : ∑' k : ℤ, exp (-(1 / (2 * Y ^ 2)) * k ^ 2) = √(2 * π) * Y * θ Y := by
  have h := Real.tsum_exp_neg_mul_int_sq (a := 1 / (2 * π * Y ^ 2)) (by positivity)
  have hp := pi_pos
  rw [← sqrt_eq_rpow, one_div (2 * π * Y ^ 2), sqrt_inv, one_div, inv_inv, sqrt_mul (by positivity), sqrt_sq hY.le] at h
  rw [θ]; convert h using 4
  · field_simp
  · congr 1; field_simp

theorem n_eq {Y : ℝ} (hY : 0 < Y) (D : ℕ) :
    n Y D = (exp (1 / 2) * ∑' k : ℤ, exp (-(1 / (2 * Y ^ 2)) * k ^ 2)) ^ D := by
  rw [rho_eq hY, n, sqrt_mul (by positivity), show √(exp 1) = exp (1 / 2) by rw [exp_half]]; ring

theorem count_int {κ : Type} [Fintype κ] [DecidableEq κ] {Y : ℝ} (hY : 0 < Y) (S : Finset (κ → ℤ))
    (h : ∀ z ∈ S, (∑ i, (z i : ℝ) ^ 2) ≤ Y ^ 2 * Fintype.card κ) : (#S : ℝ) ≤ n Y (Fintype.card κ) := by
  set T : Finset ℤ := S.biUnion fun z => univ.image z
  have hs := (gauss (a := 1 / (2 * Y ^ 2)) (by positivity)).1
  calc (#S : ℝ) = ∑ z ∈ S, 1 := by simp
    _ ≤ ∑ z ∈ S, ∏ i, exp (1 / 2) * exp (-(1 / (2 * Y ^ 2)) * (z i) ^ 2) := by
      refine sum_le_sum fun z hz => ?_
      simp only [← exp_add, ← exp_sum, sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul]
      refine one_le_exp ?_
      have := div_le_div_of_nonneg_right (h z hz) (show 0 ≤ 2 * Y ^ 2 by positivity)
      rw [show Y ^ 2 * Fintype.card κ / (2 * Y ^ 2) = Fintype.card κ * (1 / 2) by field_simp] at this
      rw [div_eq_mul_one_div] at this; linarith
    _ ≤ ∑ z ∈ Fintype.piFinset fun _ => T, ∏ i, exp (1 / 2) * exp (-(1 / (2 * Y ^ 2)) * (z i) ^ 2) :=
      sum_le_sum_of_subset_of_nonneg (fun z hz => Fintype.mem_piFinset.2 fun i =>
        mem_biUnion.2 ⟨z, hz, mem_image_of_mem _ (mem_univ i)⟩) fun _ _ _ => by positivity
    _ = (exp (1 / 2) * ∑ k ∈ T, exp (-(1 / (2 * Y ^ 2)) * k ^ 2)) ^ Fintype.card κ := by
      rw [← prod_univ_sum (fun _ => T) fun _ (k : ℤ) => exp (1 / 2) * exp (-(1 / (2 * Y ^ 2)) * k ^ 2)]
      simp [mul_sum]
    _ ≤ _ := by rw [n_eq hY]; gcongr; exact hs.sum_le_tsum _ fun _ _ => by positivity

theorem rms_le_iff {l : ℕ} {Y : ℝ} (hY : 0 ≤ Y) (v : Fin l → R) :
    rms v ≤ Y ↔ ((∑ j, nsq (v j) : ℤ) : ℝ) ≤ Y ^ 2 * (256 * l) := by
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · simp [rms, hY]
  rw [rms, len, Fintype.card_fin, div_le_iff₀ (by positivity), sqrt_le_iff, mul_pow, sq_sqrt (by positivity)]
  push_cast
  exact and_iff_right (mul_nonneg hY (sqrt_nonneg _))

theorem card_le {l : ℕ} {Y : ℝ} (hY : 0 < Y) (S : Finset (Fin l → R)) (h : ∀ v ∈ S, rms v ≤ Y) :
    (#S : ℝ) ≤ n Y (256 * l) := by
  classical
  have inj : Function.Injective fun (v : Fin l → R) (p : Fin l × Fin 256) => coef (v p.1) p.2 :=
    fun v w e => funext fun j => basis.repr.injective (Finsupp.ext fun i => congrFun e (j, i))
  rw [← card_image_of_injective S inj, show 256 * l = Fintype.card (Fin l × Fin 256) by simp [mul_comm]]
  refine count_int hY _ fun z hz => ?_
  obtain ⟨v, hv, rfl⟩ := mem_image.1 hz
  have := (rms_le_iff hY.le v).1 (h v hv)
  simpa [Fintype.sum_prod_type, nsq, mul_comm (l : ℝ)] using this

/-- Lemma D2(i), for one block -/
theorem count_ball (l : ℕ) {Y : ℝ} (hY : 0 < Y) : (ball l Y).Finite ∧ ((ball l Y).ncard : ℝ) ≤ n Y (256 * l) := by
  have hf : (ball l Y).Finite := by
    by_contra hi
    obtain ⟨S, hS, hc⟩ := Set.Infinite.exists_subset_card_eq hi (⌈n Y (256 * l)⌉₊ + 1)
    have := card_le hY S fun v hv => hS hv
    rw [hc] at this; push_cast at this; linarith [Nat.le_ceil (n Y (256 * l))]
  exact ⟨hf, by rw [Set.ncard_eq_toFinset_card _ hf]; exact card_le hY _ fun v hv => hf.mem_toFinset.1 hv⟩

/-! ## The two primes over q -/
theorem card_quot {g : R} (hg : g ≠ 0) : Nat.card (R ⧸ Ideal.span {g}) = (Algebra.norm ℤ g).natAbs :=
  NegacyclicNormBound.card_quot basis hg

theorem norm_nat (q : ℕ) : Algebra.norm ℤ (q : R) = q ^ 256 := by
  simpa using Algebra.norm_algebraMap_of_basis basis (q : ℤ)

theorem card_Rq {q : ℕ} (hq : q ≠ 0) : Nat.card (Rq q) = q ^ 256 := by
  have : (q : R) ≠ 0 := fun h => by
    have := norm_nat q
    have := Module.Free.of_basis basis
    have := Module.Finite.of_basis basis
    simp_all [eq_comm (a := (0 : ℤ))]
  rw [card_quot this, norm_nat]; simp

/-- a factor of q that acts as √q times an isometry, generates a maximal ideal, and has norm q^128 -/
structure Half (q : ℕ) (p : R) : Prop where
  iso : ∀ w, (nsq (p * w) : ℝ) = q * nsq w
  card : Nat.card (R ⧸ Ideal.span {p}) = q ^ 128
  max : (Ideal.span {p}).IsMaximal

theorem order_aux : ∀ a : ZMod 512, a.val % 8 = 5 → a ^ 64 ≠ 1 ∧ a ^ 128 = 1 := by decide +kernel

theorem max_of_card {q : ℕ} (hq : q.Prime) (h5 : q % 8 = 5) {p : R} (hd : p ∣ q)
    (hc : Nat.card (R ⧸ Ideal.span {p}) = q ^ 128) : (Ideal.span {p}).IsMaximal := by
  have hfin : Finite (R ⧸ Ideal.span {p}) := Nat.finite_of_card_ne_zero (by rw [hc]; have := hq.pos; positivity)
  have hne : Ideal.span {p} ≠ ⊤ := fun e => by
    rw [e, Nat.card_unique] at hc; exact (Nat.one_lt_pow (by norm_num) hq.one_lt).ne hc
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hne
  have hs := Ideal.Quotient.factor_surjective hle
  have : Finite (R ⧸ M) := Finite.of_surjective _ hs
  letI := Ideal.Quotient.field M
  have := Fintype.ofFinite (R ⧸ M)
  have := Fact.mk hq
  have hq0 : (q : R ⧸ M) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk M), Ideal.Quotient.eq_zero_iff_mem]
    exact hle (Ideal.mem_span_singleton.2 hd)
  have : CharP (R ⧸ M) q := (CharP.charP_iff_prime_eq_zero hq).2 hq0
  obtain ⟨f, -, hf⟩ := FiniteField.card (R ⧸ M) q
  set z := Ideal.Quotient.mk M x
  have hz : z ^ 2 ^ 8 = -1 := by rw [← map_pow, show 2 ^ 8 = 256 from rfl, x_pow, map_neg, map_one]
  have h2 : (-1 : R ⧸ M) ≠ 1 := fun e => by
    have : ((2 : ℕ) : R ⧸ M) = 0 := by push_cast; linear_combination -e
    have := Nat.le_of_dvd two_pos ((CharP.cast_eq_zero_iff _ q 2).1 this); omega
  have ho : orderOf z = 2 ^ 9 := orderOf_eq_prime_pow (n := 8) (hz ▸ h2) (by rw [pow_succ, pow_mul, hz]; simp)
  have hz0 : z ≠ 0 := fun e => by rw [e] at hz; simp at hz
  have hdvd : 512 ∣ q ^ (f : ℕ) - 1 := by
    have := orderOf_dvd_of_pow_eq_one (FiniteField.pow_card_sub_one_eq_one z hz0)
    rwa [ho, hf] at this
  have h1 : (q : ZMod 512) ^ (f : ℕ) = 1 := by
    have := (ZMod.natCast_eq_zero_iff _ _).2 hdvd
    rw [Nat.cast_sub (Nat.one_le_pow _ _ hq.pos)] at this; push_cast at this; exact sub_eq_zero.1 this
  obtain ⟨a1, a2⟩ := order_aux q (by rw [ZMod.val_natCast]; omega)
  have hoq : orderOf (q : ZMod 512) = 2 ^ 7 := orderOf_eq_prime_pow (n := 6) a1 a2
  have hf128 : 128 ≤ (f : ℕ) := Nat.le_of_dvd f.2 (by simpa [hoq] using orderOf_dvd_of_pow_eq_one h1)
  have hcard : Nat.card (R ⧸ Ideal.span {p}) ≤ Nat.card (R ⧸ M) := by
    rw [hc, Nat.card_eq_fintype_card, hf]; exact Nat.pow_le_pow_right hq.pos hf128
  have hb := (Nat.bijective_iff_surjective_and_card _).2 ⟨hs, le_antisymm hcard (Nat.card_le_card_of_surjective _ hs)⟩
  have : M ≤ Ideal.span {p} := fun a ha => by
    rw [← Ideal.Quotient.eq_zero_iff_mem]; apply hb.1; simpa using Ideal.Quotient.eq_zero_iff_mem.2 ha
  exact le_antisymm this hle ▸ hM

theorem eq_of_mul (a b c : ℕ) (ha : a ≤ c) (hb : b ≤ c) (h : a * b = c * c) : a = c ∧ b = c := by
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · omega
  · constructor <;> nlinarith

theorem halves {q : ℕ} (hq : q.Prime) (h5 : q % 8 = 5) : ∃ p p' : R, p * p' = q ∧ Half q p ∧ Half q p' := by
  have := Fact.mk hq
  obtain ⟨a, b, hab⟩ := Nat.Prime.sq_add_sq (p := q) (by omega)
  have iso : ∀ b : ℤ, (a : ℤ) ^ 2 + b ^ 2 = q → ∀ w, (nsq ((a + b * x ^ 128) * w) : ℝ) = q * nsq w := by
    intro b hb
    refine nsq_mul_eq fun ζ h => ?_
    have hI : (ζ ^ 128 - Complex.I) * (ζ ^ 128 + Complex.I) = 0 := by
      linear_combination h - Complex.I_sq
    have hb' : (a : ℝ) ^ 2 + (b : ℝ) ^ 2 = q := by exact_mod_cast hb
    have e : ev ζ h (a + b * x ^ 128) = a + b * ζ ^ 128 := by simp [ev]
    rw [e, Complex.sq_norm, Complex.normSq_apply]
    rcases mul_eq_zero.1 hI with e | e
    · rw [sub_eq_zero.1 e]; simp; linarith
    · rw [eq_neg_of_add_eq_zero_left e]; simp; linarith
  have hb : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 = q := by exact_mod_cast hab
  have i1 := iso b hb
  have i2 := iso (-b) (by rw [neg_sq, hb])
  have hm : ((a : R) + (b : ℤ) * x ^ 128) * (a + (-b : ℤ) * x ^ 128) = q := by
    rw [← hab]; push_cast; linear_combination -(b : R) ^ 2 * x_pow
  generalize (a : R) + (b : ℤ) * x ^ 128 = p at *
  generalize (a : R) + (-b : ℤ) * x ^ 128 = p' at *
  have key : ∀ p : R, (∀ w, (nsq (p * w) : ℝ) = q * nsq w) → p ≠ 0 ∧ (Algebra.norm ℤ p).natAbs ≤ q ^ 128 := by
    intro p h
    have h1 : nsq p = q := by have := h 1; rw [mul_one, nsq_one, Int.cast_one, mul_one] at this; exact_mod_cast this
    refine ⟨fun e => ?_, ?_⟩
    · rw [e] at h1; simp [nsq, coef] at h1; exact hq.ne_zero (by exact_mod_cast h1.symm)
    · have := norm_sq_le p
      rw [h1, show 256 = 128 * 2 from rfl, pow_mul, sq_le_sq] at this
      zify; simpa using this
  have hn : (Algebra.norm ℤ p).natAbs * (Algebra.norm ℤ p').natAbs = q ^ 128 * q ^ 128 := by
    rw [← Int.natAbs_mul, ← map_mul, hm, norm_nat, ← pow_add]; simp
  obtain ⟨n1, l1⟩ := key p i1
  obtain ⟨n2, l2⟩ := key p' i2
  have c1 : Nat.card (R ⧸ Ideal.span {p}) = q ^ 128 := by rw [card_quot n1]; exact (eq_of_mul _ _ _ l1 l2 hn).1
  have c2 : Nat.card (R ⧸ Ideal.span {p'}) = q ^ 128 := by rw [card_quot n2]; exact (eq_of_mul _ _ _ l1 l2 hn).2
  exact ⟨p, p', hm, ⟨i1, c1, max_of_card hq h5 ⟨p', hm.symm⟩ c1⟩,
    ⟨i2, c2, max_of_card hq h5 ⟨p, by rw [← hm, mul_comm]⟩ c2⟩⟩

/-- an ideal of R_q is everything, or lies in (p) or in (p') -/
theorem ideal_cases {q : ℕ} {p p' : R} (hm : p * p' = q) (h : Half q p) (h' : Half q p') (J : Ideal (Rq q)) :
    J = ⊤ ∨ (∀ w, red q w ∈ J → p ∣ w) ∨ ∀ w, red q w ∈ J → p' ∣ w := by
  by_cases e : J = ⊤
  · exact Or.inl e
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal J e
  have hp := (Ideal.comap_isMaximal_of_surjective (red q) Ideal.Quotient.mk_surjective (K := M)).isPrime
  have : p * p' ∈ M.comap (red q) := by
    rw [hm, Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)]; exact M.zero_mem
  have key : ∀ p, Half q p → p ∈ M.comap (red q) → ∀ w, red q w ∈ J → p ∣ w := fun p h hp' w hw => by
    rw [← Ideal.mem_span_singleton, h.max.eq_of_le hp.ne_top ((Ideal.span_singleton_le_iff_mem _).2 hp')]
    exact hle hw
  exact Or.inr ((hp.mem_or_mem this).imp (key p h) (key p' h'))

/-- an ideal of R_q with a nonzero multiple of p has at least q^128 elements -/
theorem card_ideal {q : ℕ} (hq : q ≠ 0) {p p' : R} (hm : p * p' = q) (h' : Half q p') (J : Ideal (Rq q)) {u : R}
    (hu : red q u ∈ J) (h0 : red q u ≠ 0) (hd : p ∣ u) : q ^ 128 ≤ Nat.card J := by
  have : Finite (Rq q) := Nat.finite_of_card_ne_zero (by rw [card_Rq hq]; positivity)
  let f : R →ₗ[R] Rq q := LinearMap.toSpanSingleton R _ (red q u)
  have hf : ∀ r, f r = red q r * red q u := fun r => rfl
  have hk : Ideal.span {p'} = LinearMap.ker f := by
    refine h'.max.eq_of_le (fun e => h0 ?_) ((Ideal.span_singleton_le_iff_mem _).2 ?_)
    · have : (1 : R) ∈ LinearMap.ker f := e ▸ trivial
      simpa [hf] using this
    · obtain ⟨w, rfl⟩ := hd
      rw [LinearMap.mem_ker, hf, ← map_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      exact ⟨w, by rw [← hm]; ring⟩
  rw [← h'.card, hk, Nat.card_congr f.quotKerEquivRange.toEquiv]
  refine Nat.card_le_card_of_injective (fun a => ⟨a.1, ?_⟩) fun a b e => Subtype.ext (Subtype.mk.inj e)
  obtain ⟨r, hr⟩ := a.2
  rw [← hr, hf]; exact J.mul_mem_left _ hu

/-! ## Part (ii) -/
/-- the triples within three radii -/
noncomputable def box (l μ : ℕ) (Y₁ Y₂ Y₃ : ℝ) (h : 0 < Y₁ ∧ 0 < Y₂ ∧ 0 < Y₃) :
    Finset ((Fin 1 → R) × (Fin l → R) × (Fin μ → R)) :=
  (count_ball 1 h.1).1.toFinset ×ˢ (count_ball l h.2.1).1.toFinset ×ˢ (count_ball μ h.2.2).1.toFinset

theorem mem_box {l μ Y₁ Y₂ Y₃ h z} : z ∈ box l μ Y₁ Y₂ Y₃ h ↔ rms z.1 ≤ Y₁ ∧ rms z.2.1 ≤ Y₂ ∧ rms z.2.2 ≤ Y₃ := by
  simp [box, ball]

theorem n_nonneg {Y : ℝ} (hY : 0 < Y) (D) : 0 ≤ n Y D := by
  rw [n_eq hY]; exact pow_nonneg (mul_nonneg (exp_pos _).le (tsum_nonneg fun _ => (exp_pos _).le)) _

/-- Lemma D2(i) -/
theorem card_box {l μ Y₁ Y₂ Y₃ h} : (#(box l μ Y₁ Y₂ Y₃ h) : ℝ) ≤ n Y₁ 256 * n Y₂ (256 * l) * n Y₃ (256 * μ) := by
  rw [box, card_product, card_product, mul_assoc]; push_cast
  have := n_nonneg h.1 256; have := n_nonneg h.2.1 (256 * l)
  gcongr
  · exact card_le (l := 1) h.1 _ fun v hv => by simpa [ball] using hv
  · exact card_le h.2.1 _ fun v hv => by simpa [ball] using hv
  · exact card_le h.2.2 _ fun v hv => by simpa [ball] using hv

theorem rms_half {q l : ℕ} (hq : 0 < q) {p : R} (h : Half q p) {v : Fin l → R} {Y : ℝ} (hY : 0 < Y)
    (hv : rms v ≤ Y) (hd : ∀ j, p ∣ v j) : ∃ w, rms w ≤ Y / √q ∧ p • w = v := by
  choose w hw using hd
  obtain rfl : v = p • w := funext hw
  refine ⟨w, ?_, rfl⟩
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  rw [rms_le_iff hY.le] at hv
  rw [rms_le_iff (by positivity), div_pow, sq_sqrt hq'.le, div_mul_eq_mul_div, le_div_iff₀ hq']
  simpa [h.iso, ← mul_sum, mul_comm] using hv

/-- a nonzero element shorter than q is nonzero modulo q -/
theorem red_ne_zero {q : ℕ} {u : R} (h0 : u ≠ 0) (h : (nsq u : ℝ) < q ^ 2) : red q u ≠ 0 := by
  rw [Ne, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  rintro ⟨w, rfl⟩
  rw [nsq_mul_eq (t := q ^ 2) fun ζ h => by simp] at h
  have : (1 : ℝ) ≤ nsq w := by
    exact_mod_cast lt_of_le_of_ne (nsq_nonneg w) fun e => h0 (by rw [nsq_eq_zero e.symm, mul_zero])
  nlinarith [sq_nonneg (q : ℝ)]

/-- Lemma D2(ii) -/
theorem binds_prob {q : ℕ} (hq : q.Prime) (h5 : q % 8 = 5) (μ l : ℕ) {Y₁ Y₂ Y₃ : ℝ}
    (hY : 0 < Y₁ ∧ 0 < Y₂ ∧ 0 < Y₃) (h16 : 16 * Y₁ < q) :
    prob (fun M : Mat q μ l => ¬ Binds M Y₁ Y₂ Y₃) ≤
      n Y₁ 256 * n Y₂ (256 * l) * n Y₃ (256 * μ) / q ^ (256 * μ)
      + 2 * (n (Y₁ / √q) 256 * n (Y₂ / √q) (256 * l) * n (Y₃ / √q) (256 * μ)) / q ^ (128 * μ) := by
  classical
  have : Finite (Rq q) := Nat.finite_of_card_ne_zero (by rw [card_Rq hq.ne_zero]; have := hq.pos; positivity)
  obtain ⟨p, p', hm, hp, hp'⟩ := halves hq h5
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq.pos
  have hY' : 0 < Y₁ / √q ∧ 0 < Y₂ / √q ∧ 0 < Y₃ / √q := by
    obtain ⟨_, _, _⟩ := hY; refine ⟨?_, ?_, ?_⟩ <;> positivity
  let f : (Fin 1 → R) × (Fin l → R) × (Fin μ → R) → (Rq q × (Fin l → Rq q)) →ₗ[Rq q] Rq q := fun z =>
    { toFun := fun c => c.1 * red q (z.1 0) + ∑ j, c.2 j * red q (z.2.1 j)
      map_add' := fun a b => by simp [add_mul, sum_add_distrib]; ring
      map_smul' := fun a b => by simp [mul_add, mul_sum, mul_assoc] }
  let K := fun z (M : Mat q μ l) => ∀ i, f z (M i) = -red q (z.2.2 i)
  let P := fun z (M : Mat q μ l) => z.1 0 ≠ 0 ∧ K z M
  have hu : ∀ z, red q (z.1 0) ∈ LinearMap.range (f z) := fun z => ⟨(1, 0), by simp [f]⟩
  have hs : ∀ z j, red q (z.2.1 j) ∈ LinearMap.range (f z) := fun z j => ⟨(0, Pi.single j 1), by simp [f, Pi.single_apply]⟩
  let B := box l μ Y₁ Y₂ Y₃ hY
  let B' := box l μ _ _ _ hY'
  have small : ∀ p p' : R, p * p' = q → Half q p → Half q p' → ∀ z ∈ B, (∀ w, red q w ∈ LinearMap.range (f z) → p ∣ w) →
      prob (P z) ≤ if z ∈ B'.image (p • ·) then 1 / (q : ℝ) ^ (128 * μ) else 0 := by
    intro p p' hm hp hp' z hz hd
    obtain ⟨z1, z2, z3⟩ := mem_box.1 hz
    by_cases hne : ∃ M, P z M
    swap
    · refine le_trans (le_of_eq ?_) (by split_ifs <;> positivity)
      have : IsEmpty {M // P z M} := ⟨fun a => hne ⟨_, a.2⟩⟩
      simp [prob]
    obtain ⟨M, h0, hK⟩ := hne
    obtain ⟨w1, a1, b1⟩ := rms_half hq.pos hp hY.1 z1 fun j => by rw [Subsingleton.elim j 0]; exact hd _ (hu z)
    obtain ⟨w2, a2, b2⟩ := rms_half hq.pos hp hY.2.1 z2 fun j => hd _ (hs z j)
    obtain ⟨w3, a3, b3⟩ := rms_half hq.pos hp hY.2.2 z3 fun i => hd _ (neg_mem_iff.1 ⟨M i, hK i⟩)
    rw [if_pos (mem_image.2 ⟨(w1, w2, w3), mem_box.2 ⟨a1, a2, a3⟩, by simp [b1, b2, b3]⟩)]
    have hr : red q (z.1 0) ≠ 0 := red_ne_zero h0 (by
      have := (rms_le_iff hY.1.le _).1 z1
      simp at this; nlinarith [hY.1])
    have hc := card_ideal hq.ne_zero hm hp' _ (hu z) hr (hd _ (hu z))
    refine (prob_mono fun M h => h.2).trans ((prob_rows (f z) μ _ (pow_pos hq.pos 128) hc).trans (le_of_eq ?_))
    rw [pow_mul, Nat.cast_pow]
  have each : ∀ z ∈ B, prob (P z) ≤ 1 / (q : ℝ) ^ (256 * μ) + ((if z ∈ B'.image (p • ·) then 1 / (q : ℝ) ^ (128 * μ) else 0)
      + if z ∈ B'.image (p' • ·) then 1 / (q : ℝ) ^ (128 * μ) else 0) := by
    intro z hz
    have n0 : (0 : ℝ) ≤ 1 / (q : ℝ) ^ (256 * μ) := by positivity
    have n1 : ∀ (c : Prop) [Decidable c], (0 : ℝ) ≤ if c then 1 / (q : ℝ) ^ (128 * μ) else 0 := fun c _ => by
      split_ifs <;> positivity
    rcases ideal_cases hm hp hp' (LinearMap.range (f z)) with h | h | h
    · refine le_add_of_le_of_nonneg ?_ (add_nonneg (n1 _) (n1 _))
      have hc : q ^ 256 ≤ Nat.card (LinearMap.range (f z)) := by
        rw [← card_Rq hq.ne_zero]
        exact Nat.card_le_card_of_surjective Subtype.val fun y => ⟨⟨y, LinearMap.range_eq_top.1 h y⟩, rfl⟩
      refine (prob_mono fun M h => h.2).trans ((prob_rows (f z) μ _ (pow_pos hq.pos 256) hc).trans (le_of_eq ?_))
      rw [pow_mul, Nat.cast_pow]
    · linarith [small p p' hm hp hp' z hz h, n1 (z ∈ B'.image (p' • ·))]
    · linarith [small p' p (mul_comm p p' ▸ hm) hp' hp z hz h, n1 (z ∈ B'.image (p • ·))]
  have tail : ∀ p : R, ∑ z ∈ B, (if z ∈ B'.image (p • ·) then 1 / (q : ℝ) ^ (128 * μ) else 0)
      ≤ n (Y₁ / √q) 256 * n (Y₂ / √q) (256 * l) * n (Y₃ / √q) (256 * μ) / q ^ (128 * μ) := by
    intro p
    rw [sum_ite_mem, sum_const, nsmul_eq_mul, mul_one_div]
    gcongr
    exact le_trans (by exact_mod_cast (card_le_card inter_subset_right).trans card_image_le) card_box
  calc _ ≤ prob fun M => ∃ z ∈ B, P z M := prob_mono fun M h => by
        simp only [Binds, not_forall] at h
        obtain ⟨u, s, e, h1, h2, h3, h4, h5⟩ := h
        exact ⟨(![u], s, e), mem_box.2 ⟨h1, h2, h3⟩, h5, fun i => eq_neg_of_add_eq_zero_left (congrFun h4 i)⟩
    _ ≤ _ := (prob_union B P).trans (sum_le_sum each)
    _ ≤ _ := by
      rw [sum_add_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one_div, mul_div_assoc 2, two_mul]
      gcongr
      exacts [card_box, tail p, tail p']

/-- Without 16 Y₁ < q no matrix binds, because (q, 0, 0) is in the kernel. -/
theorem not_binds {q μ l : ℕ} (hq : q ≠ 0) (M : Mat q μ l) {Y₁ Y₂ Y₃ : ℝ} (h : q ≤ 16 * Y₁) (h₂ : 0 ≤ Y₂) (h₃ : 0 ≤ Y₃) :
    ¬ Binds M Y₁ Y₂ Y₃ := fun hb => by
  have hs : (nsq (q : R) : ℝ) = q ^ 2 := by simpa [nsq_one] using nsq_mul_eq (c := q) (t := q ^ 2) (fun ζ h => by simp) 1
  have h0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have := hb q 0 0 ((rms_le_iff (by linarith) _).2 (by simp [hs]; nlinarith)) (by simpa [rms, len, nsq, coef])
    (by simpa [rms, len, nsq, coef]) (by funext i; simp [com, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self (q : R))])
  rw [this] at hs
  exact hq (by simpa [nsq, coef] using hs.symm)

/-- Lemma D2(iii), second half: a nonzero element with |c|² < q is invertible modulo q -/
theorem isUnit_red {q : ℕ} (hq : q.Prime) (h5 : q % 8 = 5) {c : R} (h0 : c ≠ 0) (h : nsq c < q) :
    IsUnit (red q c) := by
  obtain ⟨p, p', hm, hp, hp'⟩ := halves hq h5
  have key : ∀ p, Half q p → ¬ p ∣ c := by
    rintro p hp ⟨w, rfl⟩
    have h1 : nsq (p * w) = q * nsq w := by exact_mod_cast hp.iso w
    have : 1 ≤ nsq w := lt_of_le_of_ne (nsq_nonneg w) fun e => h0 (by rw [nsq_eq_zero e.symm, mul_zero])
    nlinarith
  rcases ideal_cases hm hp hp' (Ideal.span {red q c}) with e | e | e
  · exact Ideal.span_singleton_eq_top.1 e
  · exact absurd (e c (Ideal.mem_span_singleton_self _)) (key p hp)
  · exact absurd (e c (Ideal.mem_span_singleton_self _)) (key p' hp')
end ShortVectorCount
#print axioms ShortVectorCount.count_ball
#print axioms ShortVectorCount.card_box
#print axioms ShortVectorCount.binds_prob
#print axioms ShortVectorCount.not_binds
#print axioms ShortVectorCount.isUnit_red
