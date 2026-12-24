import Mathlib
/-! Perfect special honest-verifier zero knowledge of the four-round protocol: each step, then the assembly. -/
open Polynomial Module Finset
set_option linter.deprecated false
namespace RowLeafHiding

/-- two-block triangular step. -/
theorem step {A B : Type*} [Finite A] [Finite B] (p : A → Prop) (q : A → B → Prop) (N M : ℕ)
    (h1 : Nat.card {a // p a} = N) (h2 : ∀ a, p a → Nat.card {b // q a b} = M) :
    Nat.card {c : A × B // p c.1 ∧ q c.1 c.2} = N * M := by
  let e : {c : A × B // p c.1 ∧ q c.1 c.2} ≃ Σ a : {a // p a}, {b // q a.1 b} :=
    ⟨fun c => ⟨⟨c.1.1, c.2.1⟩, ⟨c.1.2, c.2.2⟩⟩, fun s => ⟨(s.1.1, s.2.1), s.1.2, s.2.2⟩,
      fun _ => rfl, fun _ => rfl⟩
  have := Fintype.ofFinite {a // p a}
  rw [Nat.card_congr e, Nat.card_sigma, sum_congr rfl fun a _ => h2 a.1 a.2, ← h1]
  simp

/-- a translate of an additive map has fibres of size |ker| on its image. -/
theorem transl {A G : Type*} [AddCommGroup A] [AddCommGroup G] (φ : A →+ G) (p : A → Prop) (w : G)
    (hp : ∀ a, p a ↔ φ a = w) (h : ∃ a, p a) : Nat.card {a // p a} = Nat.card φ.ker := by
  obtain ⟨a0, h0⟩ := h
  refine Nat.card_congr ((Equiv.subRight a0).subtypeEquiv fun a => ?_)
  simp [hp, (hp a0).1 h0, sub_eq_zero]

variable {k0 B τ : Type*} [Field k0] [Field B] [Algebra k0 B] [Fintype τ]

/-- **CRT step.** Points of full degree s=[B:k0], pairwise non-conjugate, s t ≤ k: polynomials
over k0 (binary g) of degree < k take every tuple of values in B^t. -/
theorem crt [FiniteDimensional k0 B] (x : τ → B) (k : ℕ)
    (hd : ∀ q, (minpoly k0 (x q)).natDegree = finrank k0 B)
    (hn : Function.Injective fun q => minpoly k0 (x q))
    (hk : finrank k0 B * Fintype.card τ ≤ k) (o : τ → B) :
    ∃ g : k0[X], g.degree < k ∧ ∀ q, aeval (x q) g = o q := by
  classical
  set n := finrank k0 B * Fintype.card τ with hn'
  have : FiniteDimensional k0 (degreeLT k0 n) := (degreeLTEquiv k0 n).symm.finiteDimensional
  let φ : degreeLT k0 n →ₗ[k0] (τ → B) :=
    (LinearMap.pi fun q => (aeval (x q)).toLinearMap) ∘ₗ (degreeLT k0 n).subtype
  have hi : ∀ q, IsIntegral k0 (x q) := fun q => Algebra.IsIntegral.isIntegral _
  have inj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro g hg
    have hdvd : ∏ q, minpoly k0 (x q) ∣ g.1 := by
      refine Fintype.prod_dvd_of_coprime (fun a b hab => ?_) fun q => minpoly.dvd _ _ (congrFun hg q)
      refine (minpoly.irreducible (hi a)).coprime_iff_not_dvd.2 fun h => hab (hn ?_)
      exact eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic (hi a)) (minpoly.monic (hi b)) h
        (by rw [hd, hd]) |>.symm
    refine Subtype.ext (eq_zero_of_dvd_of_degree_lt hdvd ?_)
    rw [degree_eq_natDegree (monic_prod_of_monic _ _ fun q _ => minpoly.monic (hi q)).ne_zero,
      natDegree_prod_of_monic _ _ fun q _ => minpoly.monic (hi q)]
    simp only [hd, sum_const, card_univ, smul_eq_mul, mul_comm (Fintype.card τ)]
    exact mem_degreeLT.1 g.2
  have sur := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := φ) (by
    rw [(degreeLTEquiv k0 n).finrank_eq, Module.finrank_pi_fintype k0 (M := fun _ : τ => B)]
    simp [hn', mul_comm])).1 inj
  obtain ⟨g, hg⟩ := sur o
  exact ⟨g, (mem_degreeLT.1 g.2).trans_le (by exact_mod_cast hk), fun q => congrFun hg q⟩

lemma deg_mul_lt {R : Type*} [Field R] {p g : R[X]} {a b : ℕ} (hp : p.degree < a)
    (hg : g.natDegree ≤ b) : (g * p).degree < (a + b : ℕ) := by
  by_cases h0 : g * p = 0
  · rw [h0, degree_zero]; exact WithBot.bot_lt_coe _
  · rw [← natDegree_lt_iff_degree_lt (right_ne_zero_of_mul h0)] at hp
    rw [← natDegree_lt_iff_degree_lt h0]
    have := natDegree_mul_le (p := g) (q := p)
    omega

lemma deg_of_mul {m p : B[X]} {k : ℕ} (hm : m ≠ 0) (h : (m * p).degree < (k + m.natDegree : ℕ)) :
    p.degree < k := by
  by_cases hp : p = 0
  · rw [hp, degree_zero]; exact WithBot.bot_lt_coe _
  · rw [← natDegree_lt_iff_degree_lt (mul_ne_zero hm hp), natDegree_mul hm hp] at h
    rw [← natDegree_lt_iff_degree_lt hp]; omega

lemma interp (x : τ → B) (hx : Function.Injective x) (o : τ → B) :
    ∃ I : B[X], I.degree < Fintype.card τ ∧ ∀ q, I.eval (x q) = o q := by
  classical
  exact ⟨Lagrange.interpolate univ x o, Lagrange.degree_interpolate_lt _ hx.injOn,
    fun q => Lagrange.eval_interpolate_at_node _ hx.injOn (mem_univ q)⟩

/-- **Side step.** (N,M) ↦ (uN + mM, openings of N) is onto. -/
theorem side (x : τ → B) (hx : Function.Injective x) (k : ℕ) (u m : B[X]) (hm : m.Monic)
    (hu : u.natDegree ≤ m.natDegree) (hc : IsCoprime u m) (h0 : ∀ q, m.eval (x q) ≠ 0)
    (hk : Fintype.card τ + m.natDegree ≤ k) (z : B[X]) (hz : z.degree < (k + m.natDegree : ℕ))
    (o : τ → B) : ∃ N M : B[X], N.degree < k ∧ M.degree < k ∧ u * N + m * M = z ∧
      ∀ q, N.eval (x q) = o q := by
  obtain ⟨a, b, hab⟩ := hc
  obtain ⟨I, hI, hIo⟩ := interp x hx fun q => (o q - ((a * z) %ₘ m).eval (x q)) / m.eval (x q)
  have hN : ((a * z) %ₘ m + m * I).degree < k := by
    refine (degree_add_le _ _).trans_lt (max_lt ((degree_modByMonic_lt _ hm).trans_le ?_)
      ((deg_mul_lt hI le_rfl).trans_le (by exact_mod_cast hk)))
    rw [degree_eq_natDegree hm.ne_zero]; exact_mod_cast (by omega)
  have e : m * (b * z + u * ((a * z) /ₘ m) - u * I) = z - u * ((a * z) %ₘ m + m * I) := by
    linear_combination z * hab + u * modByMonic_add_div (a * z) m
  refine ⟨_, _, hN, deg_of_mul hm.ne_zero ?_, by rw [e]; ring, fun q => ?_⟩
  · rw [e]; exact (degree_sub_le _ _).trans_lt (max_lt hz (deg_mul_lt hN hu))
  · rw [eval_add, eval_mul, hIo, mul_div_cancel₀ _ (h0 q)]; ring

/-- h(T) with T = X^μ, as an element of B[X]. -/
noncomputable def up (B : Type*) [Field B] [Algebra k0 B] (μ : ℕ) : k0[X] →ₐ[k0] B[X] :=
  aeval (X ^ μ)

lemma up_eq (μ : ℕ) (h : k0[X]) : up B μ h = expand B μ (h.map (algebraMap k0 B)) := by
  rw [up, expand_eq_comp_X_pow, comp_eq_aeval, aeval_map_algebraMap]

lemma up_natDegree (μ : ℕ) (h : k0[X]) : (up B μ h).natDegree = h.natDegree * μ := by
  rw [up_eq, natDegree_expand, natDegree_map]

lemma up_monic {μ : ℕ} (hμ : 0 < μ) {h : k0[X]} (hm : h.Monic) : (up B μ h).Monic := by
  rw [up_eq]; exact (hm.map _).expand hμ

/-- **[Z(ζ)] is a unit mod m_t(T).** -/
theorem unit {F : Type*} [Field F] [Algebra k0 F] {t : F} (ht : IsIntegral k0 t) (μ : ℕ)
    (y : k0[X]) (hy : aeval t y ≠ 0) : IsCoprime (up B μ y) (up B μ (minpoly k0 t)) :=
  (((minpoly.irreducible ht).coprime_iff_not_dvd.2 fun h =>
    hy (minpoly.dvd_iff.1 h)).symm).map (up B μ).toRingHom

/-- **m_t(x^μ) ≠ 0** on B when deg t > [B:k0]. -/
theorem noroot [FiniteDimensional k0 B] {F : Type*} [Field F] [Algebra k0 F] {t : F}
    (ht : IsIntegral k0 t) (hd : finrank k0 B < (minpoly k0 t).natDegree) (μ : ℕ) (a : B) :
    (up B μ (minpoly k0 t)).eval a ≠ 0 := by
  rw [up_eq, expand_eval, eval_map_algebraMap]
  intro h
  have := minpoly.eq_of_irreducible_of_monic (minpoly.irreducible ht) h (minpoly.monic ht)
  have h2 := minpoly.natDegree_le (A := k0) (a ^ μ)
  rw [← this] at h2; omega

/-- rd(e X^p g(T)) = λ(e)[p=μ-1] g, μ = ν+1, λ = Tr: coefficient j is λ(coeff (μ j + μ-1)). -/
noncomputable def rd (l : B →ₗ[k0] k0) (ν : ℕ) : B[X] →ₗ[k0] k0[X] :=
  lsum fun n => if n % (ν + 1) = ν then monomial (n / (ν + 1)) ∘ₗ l else 0

lemma rd_coeff (l : B →ₗ[k0] k0) (ν : ℕ) (p : B[X]) (j : ℕ) :
    (rd l ν p).coeff j = l (p.coeff ((ν + 1) * j + ν)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n a =>
    rw [rd, lsum_apply, sum_monomial_index _ _ (by simp), coeff_monomial]
    have h1 := Nat.div_add_mod n (ν + 1)
    by_cases h : n = (ν + 1) * j + ν
    · have a1 : n % (ν + 1) = ν := by rw [h, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      have a2 : n / (ν + 1) = j := Nat.eq_of_mul_eq_mul_left (Nat.add_one_pos ν) (by omega)
      rw [if_pos a1, if_pos h, a2]; simp
    · rw [if_neg h, map_zero]
      split_ifs with a1
      · rw [LinearMap.comp_apply, coeff_monomial, if_neg]
        rintro rfl; omega
      · simp

/-- rd is k0[T]-linear. -/
lemma rd_up (l : B →ₗ[k0] k0) (ν : ℕ) (h : k0[X]) (p : B[X]) :
    rd l ν (up B (ν + 1) h * p) = h * rd l ν p := by
  induction h using Polynomial.induction_on with
  | C a => rw [up, aeval_C, ← Algebra.smul_def, map_smul, smul_eq_C_mul]
  | add a b ha hb => rw [map_add, add_mul, map_add, ha, hb, add_mul]
  | monomial n a ih =>
    have : ∀ s : B[X], rd l ν (X ^ (ν + 1) * s) = X * rd l ν s := fun s => by
      ext j
      rw [rd_coeff, coeff_X_pow_mul']
      rcases j with _ | j
      · simp
      · rw [coeff_X_mul, rd_coeff, if_pos (by rw [mul_add]; omega)]
        congr 2; rw [mul_add]; omega
    rw [pow_succ', mul_left_comm, map_mul (up B (ν + 1)), mul_assoc, mul_assoc X, ← ih, ← this, up, aeval_X]

/-- **M3', M3 steps** (μ = ν+1 ≥ 2, x^μ distinct, t ≤ m - f): (M3',M3) ↦ (m M3 + M3', openings of
M3'), M3' ∈ ker rd, is onto {z : m | rd z} × B^t. -/
theorem m3_step (l : B →ₗ[k0] k0) (ν : ℕ) (hν : 1 ≤ ν) (x : τ → B)
    (hx : Function.Injective fun q => x q ^ (ν + 1)) (n : ℕ) (m : k0[X]) (hm : m.Monic)
    (h0 : ∀ q, (up B (ν + 1) m).eval (x q) ≠ 0) (hn : Fintype.card τ + m.natDegree ≤ n) (z : B[X])
    (hz : z.degree < (n * (ν + 1) + m.natDegree * (ν + 1) : ℕ)) (hr : m ∣ rd l ν z) (o : τ → B) :
    ∃ M' M : B[X], M'.degree < (n * (ν + 1) : ℕ) ∧ rd l ν M' = 0 ∧ M.degree < (n * (ν + 1) : ℕ) ∧
      up B (ν + 1) m * M + M' = z ∧ ∀ q, M'.eval (x q) = o q := by
  set mm := up B (ν + 1) m with hmm
  have hM : mm.Monic := up_monic (by omega) hm
  have hd : mm.natDegree = m.natDegree * (ν + 1) := up_natDegree _ _
  obtain ⟨I, hI, hIo⟩ := interp _ hx fun q => (o q - (z %ₘ mm).eval (x q)) / mm.eval (x q)
  have hJ : (expand B (ν + 1) I).degree < (Fintype.card τ * (ν + 1) : ℕ) := by
    by_cases h : I = 0
    · rw [h, map_zero, degree_zero]; exact WithBot.bot_lt_coe _
    · rw [← natDegree_lt_iff_degree_lt h] at hI
      rw [← natDegree_lt_iff_degree_lt ((expand_ne_zero (by omega)).2 h), natDegree_expand]
      exact Nat.mul_lt_mul_of_pos_right hI (by omega)
  have hR : (z %ₘ mm).degree < (m.natDegree * (ν + 1) : ℕ) := by
    rw [← hd, ← degree_eq_natDegree hM.ne_zero]; exact degree_modByMonic_lt _ hM
  have hle := Nat.mul_le_mul_right (ν + 1) hn
  rw [add_mul] at hle
  have e := modByMonic_add_div z mm
  have hN : (z %ₘ mm + mm * expand B (ν + 1) I).degree < (n * (ν + 1) : ℕ) :=
    (degree_add_le _ _).trans_lt (max_lt (hR.trans_le (by exact_mod_cast (by omega)))
      ((deg_mul_lt hJ hd.le).trans_le (by exact_mod_cast hle)))
  have e2 : mm * (z /ₘ mm - expand B (ν + 1) I) = z - (z %ₘ mm + mm * expand B (ν + 1) I) := by
    linear_combination e
  refine ⟨_, _, hN, ?_, deg_of_mul hM.ne_zero ?_, by rw [e2]; ring, fun q => ?_⟩
  · have r1 : rd l ν (z %ₘ mm) = 0 := by
      rw [← e, map_add, hmm, rd_up, dvd_add_left (dvd_mul_right _ _)] at hr
      refine eq_zero_of_dvd_of_degree_lt hr ?_
      rw [degree_eq_natDegree hm.ne_zero, degree_lt_iff_coeff_zero]
      intro j hj
      rw [rd_coeff, (degree_lt_iff_coeff_zero _ _).1 hR _ (by nlinarith), map_zero]
    have r2 : rd l ν (expand B (ν + 1) I) = 0 := by
      ext j
      rw [rd_coeff, coeff_expand (by omega), if_neg, map_zero, coeff_zero]
      rw [Nat.dvd_add_right (dvd_mul_right _ _)]
      exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
    rw [map_add, r1, hmm, rd_up, r2, mul_zero, add_zero]
  · rw [e2, hd]
    exact (degree_sub_le _ _).trans_lt (max_lt hz (hN.trans_le (by exact_mod_cast (by omega))))
  · rw [eval_add, eval_mul, expand_eval, hIo, mul_div_cancel₀ _ (h0 q)]; ring

/-! ### Assembly: the view of the four-round protocol is uniform on accepting transcripts -/
instance finLT {R : Type*} [Field R] [Finite R] (k : ℕ) : Finite (degreeLT R k) :=
  Finite.of_equiv _ (degreeLTEquiv R k).symm.toEquiv

/-- Public data (parameters and valid coins). k0 = F2, μ = ν+1, k = nμ; ℓ = lane and
port rows, ϱ = quotient and pad rows; y1,y2,y3,y3' multipliers in B[X]; u_i = [Z(ζ)]_(t_i);
zl,zr,zm pin multipliers; σ = pad bits ↦ pad part of P; V0 = the value V0 demands of rd(z3)(t2). -/
structure Pub (k0 B K F τ ℓ ϱ Pad PP : Type*) [Field k0] [Field B] [Algebra k0 B] [Field K]
    [Field F] [Algebra k0 F] [Fintype τ] [AddCommGroup Pad] [AddCommGroup PP] where
  (ν n f r : ℕ) (l : B →ₗ[k0] k0) (e : B) (x : τ → B) (t1 t2 : F)
  (y1 y2 y3 : ℓ → B[X]) (y3' : ϱ → B[X]) (u1 u2 : k0[X])
  (zl : ℓ → K[X]) (zr : ϱ → K[X]) (zm : Fin 6 → K[X])
  (σ : Pad →+ PP) (V0 : B[X] → B[X] → PP → F)
  hν : 1 ≤ ν
  he : e ≠ 0
  hxd : ∀ q, (minpoly k0 (x q)).natDegree = finrank k0 B
  hxn : Function.Injective fun q => minpoly k0 (x q)
  hxμ : Function.Injective fun q => x q ^ (ν + 1)
  hk : finrank k0 B * Fintype.card τ ≤ n * (ν + 1)
  ht : Fintype.card τ + f ≤ n
  hf : finrank k0 B < f
  h1 : (minpoly k0 t1).natDegree = f
  h2 : (minpoly k0 t2).natDegree = f
  hu1 : aeval t1 u1 ≠ 0 ∧ u1.natDegree ≤ f
  hu2 : aeval t2 u2 ≠ 0 ∧ u2.natDegree ≤ f
  hy : ∀ i, (y1 i).natDegree ≤ f * (ν + 1) ∧ (y2 i).natDegree ≤ f * (ν + 1) ∧
    (y3 i).natDegree ≤ f * (ν + 1)
  hy' : ∀ i, (y3' i).natDegree ≤ f * (ν + 1)
  hz : (∀ i, (zl i).natDegree ≤ r) ∧ (∀ i, (zr i).natDegree ≤ r) ∧ ∀ i, (zm i).natDegree ≤ r
  hσ : Function.Surjective σ

/-- at μ = 2 in characteristic 2 the hypothesis hxμ is automatic. -/
lemma sq_inj [CharP B 2] {τ : Type*} (x : τ → B) (hx : Function.Injective x) :
    Function.Injective fun q => x q ^ (1 + 1) := fun _ _ h => hx (CharTwo.sq_injective h)

variable {K F ℓ ϱ Pad PP : Type*} [Field K] [Algebra B K] [Field F] [Algebra k0 F]
  [AddCommGroup Pad] [AddCommGroup PP] [Fintype ℓ] [Fintype ϱ] (p : Pub k0 B K F τ ℓ ϱ Pad PP)

namespace Pub
abbrev k := p.n * (p.ν + 1)
abbrev d := p.f * (p.ν + 1)
noncomputable abbrev Tl := degreeLT k0 p.k
noncomputable abbrev Rw := degreeLT B p.k
noncomputable abbrev Kr := ((rd p.l p.ν).toAddMonoidHom.comp p.Rw.subtype.toAddMonoidHom).ker
noncomputable abbrev m1 := up B (p.ν + 1) (minpoly k0 p.t1)
noncomputable abbrev m2 := up B (p.ν + 1) (minpoly k0 p.t2)
/-- data part plus tail e g(X), g binary. -/
noncomputable def row (a : p.Rw) (g : p.Tl) : B[X] := a.1 + C p.e * g.1.map (algebraMap k0 B)
/-- prover coins: lane tails, (N1,M1), (N2,M2), pads, late tails, (M3',M3), U_0. -/
abbrev Coins := (ℓ → p.Tl) × (p.Rw × p.Rw) × (p.Rw × p.Rw) × Pad × (ϱ → p.Tl) × (p.Kr × p.Rw) ×
  degreeLT K (p.k + p.r)
end Pub

/-- Witness-dependent data, ARBITRARY subject to what each part may read: data of lane rows;
data of Q and pad rows (read N1,N2, pads); the pad-free part of P (reads lane tails, N1,N2). -/
structure Wit where
  data : ℓ → p.Rw
  late : p.Rw → p.Rw → Pad → ϱ → p.Rw
  P0 : (ℓ → p.Tl) → p.Rw → p.Rw → PP

@[ext] structure View (B K τ ℓ ϱ PP : Type*) [Field B] [Field K] where
  (ol : ℓ → τ → B) (or : ϱ → τ → B) (oN1 oN2 oM1 oM2 oM3 oM3' : τ → B) (oU : τ → K)
  (g : K[X]) (P : PP) (z1 z2 z3 : B[X])

variable {p}
noncomputable def view (W : Wit p) : p.Coins → View B K τ ℓ ϱ PP
  | (tl, (N1, M1), (N2, M2), s, tr, (M3', M3), U0) =>
  { ol := fun i q => (p.row (W.data i) (tl i)).eval (p.x q)
    or := fun i q => (p.row (W.late N1 N2 s i) (tr i)).eval (p.x q)
    oN1 := fun q => N1.1.eval (p.x q), oN2 := fun q => N2.1.eval (p.x q)
    oM1 := fun q => M1.1.eval (p.x q), oM2 := fun q => M2.1.eval (p.x q)
    oM3 := fun q => M3.1.eval (p.x q), oM3' := fun q => M3'.1.1.eval (p.x q)
    oU := fun q => U0.1.eval (algebraMap B K (p.x q))
    g := (∑ i, p.zl i * (p.row (W.data i) (tl i)).map (algebraMap B K)
      + ∑ i, p.zr i * (p.row (W.late N1 N2 s i) (tr i)).map (algebraMap B K)
      + ∑ i, p.zm i * (![N1, N2, M1, M2, M3, M3'.1] i).1.map (algebraMap B K)) + U0.1
    P := W.P0 tl N1 N2 + p.σ s
    z1 := ∑ i, p.y1 i * p.row (W.data i) (tl i) + (up B (p.ν + 1) p.u1 * N1 + p.m1 * M1)
    z2 := ∑ i, p.y2 i * p.row (W.data i) (tl i) + (up B (p.ν + 1) p.u2 * N2 + p.m2 * M2)
    z3 := (∑ i, p.y3 i * p.row (W.data i) (tl i) + ∑ i, p.y3' i * p.row (W.late N1 N2 s i) (tr i))
      + (p.m2 * M3 + M3'.1.1) }

variable (p) in
/-- the four identities at every x_q. -/
def Ids (v : View B K τ ℓ ϱ PP) : Prop := ∀ q,
  v.z1.eval (p.x q) = ∑ i, (p.y1 i).eval (p.x q) * v.ol i q
    + ((up B (p.ν + 1) p.u1).eval (p.x q) * v.oN1 q + p.m1.eval (p.x q) * v.oM1 q) ∧
  v.z2.eval (p.x q) = ∑ i, (p.y2 i).eval (p.x q) * v.ol i q
    + ((up B (p.ν + 1) p.u2).eval (p.x q) * v.oN2 q + p.m2.eval (p.x q) * v.oM2 q) ∧
  v.z3.eval (p.x q) = (∑ i, (p.y3 i).eval (p.x q) * v.ol i q
    + ∑ i, (p.y3' i).eval (p.x q) * v.or i q) + (p.m2.eval (p.x q) * v.oM3 q + v.oM3' q) ∧
  v.g.eval (algebraMap B K (p.x q)) =
    (∑ i, (p.zl i).eval (algebraMap B K (p.x q)) * algebraMap B K (v.ol i q)
    + ∑ i, (p.zr i).eval (algebraMap B K (p.x q)) * algebraMap B K (v.or i q)
    + ∑ i, (p.zm i).eval (algebraMap B K (p.x q)) *
      algebraMap B K (![v.oN1, v.oN2, v.oM1, v.oM2, v.oM3, v.oM3'] i q)) + v.oU q

variable (p) in
def Degs (v : View B K τ ℓ ϱ PP) : Prop := v.z1 ∈ degreeLT B (p.k + p.d) ∧
  v.z2 ∈ degreeLT B (p.k + p.d) ∧ v.z3 ∈ degreeLT B (p.k + p.d) ∧ v.g ∈ degreeLT K (p.k + p.r)

variable (p) in
def V0ok (v : View B K τ ℓ ϱ PP) : Prop := aeval p.t2 (rd p.l p.ν v.z3) = p.V0 v.z1 v.z2 v.P

variable (p) in
/-- the verifier's decision. -/
def Accept (v : View B K τ ℓ ϱ PP) : Prop := Degs p v ∧ V0ok p v ∧ Ids p v

lemma view_ids (W : Wit p) (c : p.Coins) : Ids p (view W c) := by
  obtain ⟨tl, ⟨N1, M1⟩, ⟨N2, M2⟩, s, tr, ⟨M3', M3⟩, U0⟩ := c
  intro q
  simp [view, eval_finsetSum, Fin.sum_univ_succ, eval_map_algebraMap, aeval_algebraMap_apply]

omit [Algebra B K] [Fintype ℓ] [Fintype ϱ] in
lemma row_deg (a : p.Rw) (g : p.Tl) : (p.row a g).degree < p.k :=
  (degree_add_le _ _).trans_lt (max_lt (mem_degreeLT.1 a.2) (by
    rw [degree_C_mul p.he, degree_map]; exact mem_degreeLT.1 g.2))

lemma view_degs (W : Wit p) (c : p.Coins) : Degs p (view W c) := by
  obtain ⟨tl, ⟨N1, M1⟩, ⟨N2, M2⟩, s, tr, ⟨M3', M3⟩, U0⟩ := c
  have a : ∀ {h : k0[X]} (N : p.Rw), h.natDegree ≤ p.f → up B (p.ν + 1) h * N ∈ degreeLT B (p.k + p.d) :=
    fun N hh => mem_degreeLT.2 (deg_mul_lt (mem_degreeLT.1 N.2)
      (by rw [up_natDegree]; exact Nat.mul_le_mul_right _ hh))
  have b : ∀ {z : K[X]} {N : B[X]}, z.natDegree ≤ p.r → N.degree < p.k →
      z * N.map (algebraMap B K) ∈ degreeLT K (p.k + p.r) :=
    fun hz hN => mem_degreeLT.2 (deg_mul_lt (by rwa [degree_map]) hz)
  refine ⟨add_mem (sum_mem fun i _ => mem_degreeLT.2 (deg_mul_lt (row_deg _ _) (p.hy i).1))
      (add_mem (a _ p.hu1.2) (a _ p.h1.le)),
    add_mem (sum_mem fun i _ => mem_degreeLT.2 (deg_mul_lt (row_deg _ _) (p.hy i).2.1))
      (add_mem (a _ p.hu2.2) (a _ p.h2.le)),
    add_mem (add_mem (sum_mem fun i _ => mem_degreeLT.2 (deg_mul_lt (row_deg _ _) (p.hy i).2.2))
      (sum_mem fun i _ => mem_degreeLT.2 (deg_mul_lt (row_deg _ _) (p.hy' i))))
      (add_mem (a _ p.h2.le) (degreeLT_mono (Nat.le_add_right _ _) M3'.1.2)),
    add_mem (add_mem (add_mem (sum_mem fun i _ => b (p.hz.1 i) (row_deg _ _))
      (sum_mem fun i _ => b (p.hz.2.1 i) (row_deg _ _)))
      (sum_mem fun i _ => b (p.hz.2.2 i) (mem_degreeLT.1 (Subtype.prop _)))) U0.2⟩

omit [Algebra B K] [Fintype ℓ] [Fintype ϱ] in
lemma tails [Finite B] (ι : Type*) [Finite ι] : ∃ N > 0, ∀ (a : ι → p.Rw) (o : ι → τ → B),
    Nat.card {t : ι → p.Tl // (fun i q => (p.row (a i) (t i)).eval (p.x q)) = o} = N := by
  have : Finite k0 := Finite.of_injective _ (algebraMap k0 B).injective
  let φ : (ι → p.Tl) →+ (ι → τ → B) := AddMonoidHom.mk' (fun t i q => p.e * aeval (p.x q) (t i).1)
    fun a b => by ext; simp [mul_add]
  refine ⟨Nat.card φ.ker, Nat.card_pos, fun a o => transl φ _ (fun i q => o i q - (a i).1.eval (p.x q))
    (fun t => by simp [φ, Pub.row, funext_iff, eval_map_algebraMap, eq_sub_iff_add_eq']) ?_⟩
  choose g hg using fun i => crt p.x _ p.hxd p.hxn p.hk fun q => (o i q - (a i).1.eval (p.x q)) / p.e
  refine ⟨fun i => ⟨g i, mem_degreeLT.2 (hg i).1⟩, ?_⟩
  ext i q
  simp [Pub.row, eval_map_algebraMap, (hg i).2, mul_div_cancel₀ _ p.he]

omit [Algebra B K] [Fintype ℓ] [Fintype ϱ] in
lemma integral {t : F} (h : (minpoly k0 t).natDegree = p.f) : IsIntegral k0 t := by
  by_contra hn
  have := p.hf
  rw [minpoly.eq_zero hn, natDegree_zero] at h; omega

omit [Algebra B K] [Fintype ℓ] [Fintype ϱ] in
lemma sides [Finite B] {t : F} (h : (minpoly k0 t).natDegree = p.f) {u : k0[X]}
    (hu : aeval t u ≠ 0 ∧ u.natDegree ≤ p.f) : ∃ N > 0, ∀ (c z : B[X]) (o : τ → B),
    z - c ∈ degreeLT B (p.k + p.d) → Nat.card {a : p.Rw × p.Rw //
      c + (up B (p.ν + 1) u * a.1 + up B (p.ν + 1) (minpoly k0 t) * a.2) = z ∧
      (fun q => a.1.1.eval (p.x q)) = o} = N := by
  let φ : (p.Rw × p.Rw) →+ B[X] × (τ → B) := AddMonoidHom.mk' (fun a =>
    (up B (p.ν + 1) u * a.1 + up B (p.ν + 1) (minpoly k0 t) * a.2, fun q => a.1.1.eval (p.x q)))
    fun a b => Prod.ext (by simp; ring) (by ext; simp)
  refine ⟨Nat.card φ.ker, Nat.card_pos, fun c z o hz => transl φ _ (z - c, o)
    (fun t => by simp [φ, eq_sub_iff_add_eq']) ?_⟩
  have ht := integral h
  have hd : (up B (p.ν + 1) (minpoly k0 t)).natDegree = p.d := by rw [up_natDegree, h]
  obtain ⟨N, M, a, b, c, d⟩ := side p.x (fun _ _ e => p.hxn (by simp [e])) p.k _ _
    (up_monic (Nat.add_one_pos _) (minpoly.monic ht))
    (by rw [hd, up_natDegree]; exact Nat.mul_le_mul_right _ hu.2) (unit ht _ u hu.1)
    (fun q => noroot ht (h ▸ p.hf) _ _) (by rw [hd]; have := p.ht; unfold Pub.k Pub.d; nlinarith)
    (z - c) (by rw [hd]; exact mem_degreeLT.1 hz) o
  exact ⟨(⟨N, mem_degreeLT.2 a⟩, ⟨M, mem_degreeLT.2 b⟩), by simp [c], funext d⟩

omit [Algebra B K] [Fintype ℓ] [Fintype ϱ] in
lemma m3_fibre [Finite B] : ∃ N > 0, ∀ (c z : B[X]) (o : τ → B), z - c ∈ degreeLT B (p.k + p.d) →
    aeval p.t2 (rd p.l p.ν z) = aeval p.t2 (rd p.l p.ν c) → Nat.card {a : p.Kr × p.Rw //
      c + (p.m2 * a.2 + a.1.1.1) = z ∧ (fun q => a.1.1.1.eval (p.x q)) = o} = N := by
  let φ : (p.Kr × p.Rw) →+ B[X] × (τ → B) := AddMonoidHom.mk' (fun a =>
    (p.m2 * a.2 + a.1.1.1, fun q => a.1.1.1.eval (p.x q)))
    fun a b => Prod.ext (by simp; ring) (by ext; simp)
  refine ⟨Nat.card φ.ker, Nat.card_pos, fun c z o hz hr => transl φ _ (z - c, o)
    (fun t => by simp [φ, eq_sub_iff_add_eq']) ?_⟩
  have ht := integral p.h2
  obtain ⟨M', M, a, a', b, c, d⟩ := m3_step p.l p.ν p.hν p.x p.hxμ p.n _ (minpoly.monic ht)
    (fun q => noroot ht (p.h2 ▸ p.hf) _ _) (p.h2 ▸ p.ht) (z - c)
    (by rw [p.h2]; exact mem_degreeLT.1 hz)
    (minpoly.dvd _ _ (by rw [map_sub, map_sub, hr, sub_self])) o
  exact ⟨(⟨⟨M', mem_degreeLT.2 a⟩, a'⟩, ⟨M, mem_degreeLT.2 b⟩), by simp [c], funext d⟩

lemma step' {A B : Type*} [Finite A] [Finite B] {P Q : A × B → Prop} (p : A → Prop)
    (hp : ∀ a b, P (a, b) ↔ p a) (N M : ℕ) (h1 : Nat.card {a // p a} = N)
    (h2 : ∀ a, p a → Nat.card {b // Q (a, b)} = M) : Nat.card {c // P c ∧ Q c} = N * M := by
  rw [← step p (fun a b => Q (a, b)) N M h1 h2]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun c => by rw [← hp c.1 c.2])

open Classical in
/-- **Uniform view.** There is N > 0, depending on the public data only, such that for EVERY witness
data whose honest run satisfies V0 (completeness), every accepting view arises from exactly N
coins and no other view arises: the view is uniform on accepting transcripts. -/
theorem uniform_view [Finite B] [Finite K] [Finite Pad] : ∃ N > 0, ∀ W : Wit p,
    (∀ c, V0ok p (view W c)) → ∀ v, Nat.card {c // view W c = v} = if Accept p v then N else 0 := by
  have : Finite k0 := Finite.of_injective _ (algebraMap k0 B).injective
  obtain ⟨n1, p1, h1⟩ := tails (p := p) ℓ
  obtain ⟨n2, p2, h2⟩ := sides p.h1 p.hu1
  obtain ⟨n3, p3, h3⟩ := sides p.h2 p.hu2
  obtain ⟨n5, p5, h5⟩ := tails (p := p) ϱ
  obtain ⟨n6, p6, h6⟩ := m3_fibre (p := p)
  have p4 : 0 < Nat.card p.σ.ker := Nat.card_pos
  refine ⟨n1 * (n2 * (n3 * (Nat.card p.σ.ker * (n5 * (n6 * 1))))), by positivity, fun W hW v => ?_⟩
  split_ifs with hv
  swap
  · have : IsEmpty {c // view W c = v} :=
      ⟨fun c => hv (c.2 ▸ ⟨view_degs W c.1, hW c.1, view_ids W c.1⟩)⟩
    simp
  obtain ⟨hd, h0, hi⟩ := hv
  have core : ∀ c, view W c = v ↔ (view W c).ol = v.ol ∧
      ((view W c).z1 = v.z1 ∧ (view W c).oN1 = v.oN1) ∧
      ((view W c).z2 = v.z2 ∧ (view W c).oN2 = v.oN2) ∧ (view W c).P = v.P ∧
      (view W c).or = v.or ∧ ((view W c).z3 = v.z3 ∧ (view W c).oM3' = v.oM3') ∧
      (view W c).g = v.g := fun c => by
    refine ⟨fun h => by simp [h], fun ⟨a, ⟨b, b'⟩, ⟨d, d'⟩, e, f, ⟨g, g'⟩, h⟩ => ?_⟩
    have hj := view_ids W c
    have r1 := fun q => noroot (integral p.h1) (p.h1 ▸ p.hf) (p.ν + 1) (p.x q)
    have r2 := fun q => noroot (integral p.h2) (p.h2 ▸ p.hf) (p.ν + 1) (p.x q)
    have e1 : (view W c).oM1 = v.oM1 := funext fun q => mul_left_cancel₀ (r1 q) (by
      have := (hj q).1; rw [a, b, b', (hi q).1] at this; linear_combination -this)
    have e2 : (view W c).oM2 = v.oM2 := funext fun q => mul_left_cancel₀ (r2 q) (by
      have := (hj q).2.1; rw [a, d, d', (hi q).2.1] at this; linear_combination -this)
    have e3 : (view W c).oM3 = v.oM3 := funext fun q => mul_left_cancel₀ (r2 q) (by
      have := (hj q).2.2.1; rw [a, f, g, g', (hi q).2.2.1] at this; linear_combination -this)
    have e4 : (view W c).oU = v.oU := funext fun q => by
      have := (hj q).2.2.2
      rw [a, f, h, b', d', e1, e2, e3, g', (hi q).2.2.2] at this; linear_combination -this
    exact View.ext a f b' d' e1 e2 e3 g' e4 h e b d g
  simp only [core]
  refine step' (fun tl => (view W (tl, 0)).ol = v.ol) (fun _ _ => Iff.rfl) _ _ (h1 _ _) fun tl _ => ?_
  have D := fun c => view_degs W (tl, c)
  refine step' (fun a => (view W (tl, a, 0)).z1 = v.z1 ∧ (view W (tl, a, 0)).oN1 = v.oN1)
    (fun _ _ => Iff.rfl) _ _ (h2 _ _ _ (sub_mem hd.1 (by simpa [view] using (D 0).1))) fun a ha => ?_
  refine step' (fun b => (view W (tl, a, b, 0)).z2 = v.z2 ∧ (view W (tl, a, b, 0)).oN2 = v.oN2)
    (fun _ _ => Iff.rfl) _ _ (h3 _ _ _ (sub_mem hd.2.1 (by simpa [view] using (D 0).2.1))) fun b hb => ?_
  refine step' (fun s => (view W (tl, a, b, s, 0)).P = v.P) (fun _ _ => Iff.rfl) _ _
    (transl p.σ _ (v.P - W.P0 tl a.1 b.1) (fun s => by simp [view, eq_sub_iff_add_eq'])
      ((p.hσ (v.P - W.P0 tl a.1 b.1)).imp fun s hs => by simp [view, hs])) fun s hs => ?_
  refine step' (fun tr => (view W (tl, a, b, s, tr, 0)).or = v.or) (fun _ _ => Iff.rfl) _ _
    (h5 _ _) fun tr _ => ?_
  refine step' (fun m => (view W (tl, a, b, s, tr, m, 0)).z3 = v.z3 ∧
      (view W (tl, a, b, s, tr, m, 0)).oM3' = v.oM3')
    (fun _ _ => Iff.rfl) _ _
    (h6 _ _ _ (sub_mem hd.2.2.1 (by simpa [view] using (D (a, b, s, tr, 0)).2.2.1)) ?_) fun m _ => ?_
  · have := hW (tl, a, b, s, tr, 0)
    rw [h0, ← ha.1, ← hb.1, ← hs]
    simpa [V0ok, view] using this.symm
  · rw [Nat.card_eq_one_iff_exists]
    refine ⟨⟨⟨v.g - (view W (tl, a, b, s, tr, m, 0)).g, sub_mem hd.2.2.2 (D _).2.2.2⟩,
      by simp [view]⟩, fun U => Subtype.ext (Subtype.ext ?_)⟩
    simp [← U.2, view]

/-! ### The concrete P message: P, pads, z3 and V0 (P is stored as Y^(m-1) P, m = m0+1) -/
noncomputable def rf (F : Type*) [Field F] (N : ℕ) : F[X] →+ F[X] :=
  AddMonoidHom.mk' (reflect N) fun a b => reflect_add a b N

lemma rf_deg {N : ℕ} {q : F[X]} (h : q.natDegree ≤ N) : (rf F N q).natDegree ≤ N :=
  natDegree_reflect_le.trans (max_le le_rfl h)

lemma rf_C_mul (N : ℕ) (a : F) (q : F[X]) : rf F N (C a * q) = C a * rf F N q := reflect_C_mul q a N

lemma rf_eval {N : ℕ} {q : F[X]} (h : q.natDegree ≤ N) {ξ : F} (hξ : ξ ≠ 0) :
    (rf F N q).eval ξ = ξ ^ N * q.eval ξ⁻¹ := by
  have := invertibleOfNonzero (inv_ne_zero hξ)
  have e := eval₂_reflect_mul_pow (RingHom.id F) ξ⁻¹ N q h
  rw [invOf_eq_inv, inv_inv, eval₂_id, eval₂_id] at e
  rw [← e, inv_pow]; change eval ξ (reflect N q) = _; field_simp

/-- Cm = components, D = non-tail components (ι), ε c = X^p e_u, κ c = X^(μ-1-p) e*_u (see
comps); br1, br2 = [·]_(t1), [·]_(t2); L i = L_l(ζ) (0 on ports), Z = Z(ζ). -/
structure Conc (k0 B K F τ ℓ ϱQ ϱS Cm D α G : Type*) [Field k0] [Field B] [Algebra k0 B] [Field K]
    [Field F] [Algebra k0 F] [Fintype τ] [DecidableEq D] where
  (ν m0 f r : ℕ) (l : B →ₗ[k0] k0) (e : B) (x : τ → B) (τ' ξ Z pub : F)
  (ε κ : Cm → B[X]) (ι : D → Cm) (br1 br2 : F → k0[X]) (L : ℓ → F) (kb : G → F)
  (A Bg : G → Cm → F) (γ : Cm → F) (Om : ℓ → D → F[X]) (OmQ : ϱQ → D → F[X])
  (eps : Basis α k0 F) (pos : Bool × α → ϱS × D)
  (zl : ℓ → K[X]) (zr : ϱQ ⊕ ϱS → K[X]) (zm : Fin 6 → K[X])
  hν : 1 ≤ ν
  he : e ≠ 0
  hxd : ∀ q, (minpoly k0 (x q)).natDegree = finrank k0 B
  hxn : Function.Injective fun q => minpoly k0 (x q)
  hxμ : Function.Injective fun q => x q ^ (ν + 1)
  hk : finrank k0 B * Fintype.card τ ≤ (m0 + 1) * (ν + 1)
  ht : Fintype.card τ + f ≤ m0 + 1
  hf : finrank k0 B < f
  h1 : (minpoly k0 (τ' * ξ)).natDegree = f
  h2 : (minpoly k0 ξ⁻¹).natDegree = f
  hξ : ξ ≠ 0
  hZ : Z ≠ 0
  hb1 : ∀ y, aeval (τ' * ξ) (br1 y) = y ∧ (br1 y).natDegree < f
  hb2 : ∀ y, aeval ξ⁻¹ (br2 y) = y ∧ (br2 y).natDegree < f
  hε : ∀ c, (ε c).natDegree ≤ ν
  hκ : ∀ c, (κ c).natDegree ≤ ν
  dual : ∀ d d', rd l ν (κ (ι d) * ε (ι d')) = if d' = d then 1 else 0
  tail : ∀ d (g : k0[X]), rd l ν (κ (ι d) * (C e * g.map (algebraMap k0 B))) = 0
  hOm : ∀ i d, (Om i d).natDegree ≤ m0
  hOmQ : ∀ i d, (OmQ i d).natDegree ≤ m0
  hpos : Function.Injective pos
  hz : (∀ i, (zl i).natDegree ≤ r) ∧ (∀ i, (zr i).natDegree ≤ r) ∧ ∀ i, (zm i).natDegree ≤ r

/-- the hypotheses dual and tail hold for these components. -/
theorem comps (l : B →ₗ[k0] k0) (ν : ℕ) (p p' : Fin (ν + 1)) (es e' : B) :
    rd l ν (X ^ (ν - p) * C es * (X ^ (p' : ℕ) * C e')) = (if p' = p then C (l (es * e')) else 0) ∧
    (l (es * e') = 0 → ∀ g : k0[X],
      rd l ν (X ^ (ν - p) * C es * (C e' * g.map (algebraMap k0 B))) = 0) := by
  have hp := p.2
  have hp' := p'.2
  constructor
  · ext j
    rw [rd_coeff, mul_mul_mul_comm, ← pow_add, ← C_mul, mul_comm, coeff_C_mul_X_pow]
    rcases j with _ | j
    · by_cases h : p' = p
      · rw [if_pos h, if_pos (by rw [h]; omega), coeff_C_zero]
      · rw [if_neg h, if_neg (fun e => h (Fin.ext (by omega))), map_zero, coeff_zero]
    · rw [if_neg (by rw [mul_add]; omega), map_zero]
      split_ifs <;> simp
  · intro h g
    ext j
    rw [rd_coeff, mul_assoc, coeff_X_pow_mul', ← mul_assoc, ← C_mul, coeff_C_mul, coeff_map,
      mul_comm (es * e'), ← Algebra.smul_def]
    split_ifs <;> simp [h]

namespace Conc
variable {ϱQ ϱS Cm D α G : Type*} [Fintype ϱQ] [Fintype ϱS] [Fintype Cm] [Fintype D] [Fintype α]
  [Fintype G] [DecidableEq D] [DecidableEq ϱS] (c : Conc k0 B K F τ ℓ ϱQ ϱS Cm D α G)
set_option linter.unusedSectionVars false

/-- component j of a row, as a polynomial in T over F. -/
noncomputable def cF (j : Cm) (φ : B[X]) : F[X] := (rd c.l c.ν (c.κ j * φ)).map (algebraMap k0 F)
/-- Σ_j w_j a_j(T), a_j = Σ L_l(ζ) (row l)_j + Z(ζ) N_j. -/
noncomputable def lin (w : Cm → F) (R : ℓ → B[X]) (N : B[X]) : F[X] :=
  ∑ j, C (w j) * (∑ i, C (c.L i) * c.cF j (R i) + C c.Z * c.cF j N)
noncomputable def rows {ι : Type*} [Fintype ι] (Ω : ι → D → F[X]) (R : ι → B[X]) : F[X] :=
  ∑ i, ∑ d, Ω i d * rf F c.m0 (c.cF (c.ι d) (R i))
/-- Y^(m-1) × (the formula for P without pads). -/
noncomputable def Pfree (R : ℓ → B[X]) (N1 N2 : B[X]) (Q : ϱQ → B[X]) : F[X] :=
  ∑ g, C (c.kb g) * ((c.lin (c.A g) R N1).comp (C c.τ' * X) * rf F c.m0 (c.lin (c.Bg g) R N2))
    + X ^ (c.m0 + 1) * (c.lin c.γ R N1).comp (C c.τ' * X) + c.rows c.Om R + c.rows c.OmQ Q
/-- pad weights eps_a, Y^m eps_a. -/
noncomputable def Pd (i : ϱS) (d : D) : F[X] := ∑ ba, if c.pos ba = (i, d) then
  (if ba.1 then X ^ (c.m0 + 1) else 1) * C (c.eps ba.2) else 0
/-- pad bits, ct S1 = 0. -/
def Pads : AddSubgroup (Bool × α → degreeLT k0 (c.m0 + 1)) where
  carrier := {s | ∀ a, (s (false, a)).1.coeff 0 = 0}
  zero_mem' a := by simp
  add_mem' h h' a := by simp [h a, h' a]
  neg_mem' h a := by simp [h a]
/-- what is sent: exponents -(m-1)..m without the constant term. -/
noncomputable abbrev Sent := degreeLT F (2 * c.m0 + 2) ⊓ LinearMap.ker (lcoeff F c.m0)
noncomputable def S (s : c.Pads) (b : Bool) : F[X] :=
  ∑ a, C (c.eps a) * (s.1 (b, a)).1.map (algebraMap k0 F)
noncomputable def padrow (s : c.Pads) (i : ϱS) : B[X] := ∑ ba, if (c.pos ba).1 = i then
  up B (c.ν + 1) (s.1 ba).1 * c.ε (c.ι (c.pos ba).2) else 0

lemma nd {R : Type*} [Field R] {n : ℕ} (g : degreeLT R (n + 1)) : g.1.natDegree ≤ n :=
  natDegree_le_iff_coeff_eq_zero.2 ((degree_lt_iff_coeff_zero _ _).1 (mem_degreeLT.1 g.2))
lemma md {R : Type*} [Field R] {n : ℕ} {g : R[X]} (h : g.natDegree < n) : g ∈ degreeLT R n :=
  mem_degreeLT.2 (degree_le_natDegree.trans_lt (by exact_mod_cast h))

lemma S_deg (s : c.Pads) (b : Bool) : (c.S s b).natDegree ≤ c.m0 :=
  natDegree_sum_le_of_forall_le _ _ fun _ _ => (natDegree_C_mul_le _ _).trans
    (natDegree_map_le.trans (nd _))

noncomputable def σ : c.Pads →+ c.Sent := AddMonoidHom.mk' (fun s =>
  ⟨rf F c.m0 (c.S s false) + X ^ (c.m0 + 1) * rf F c.m0 (c.S s true), md (by
    have h1 := rf_deg (c.S_deg s false)
    have h2 := rf_deg (c.S_deg s true)
    have h3 := natDegree_mul_le (p := (X : F[X]) ^ (c.m0 + 1)) (q := rf F c.m0 (c.S s true))
    rw [natDegree_X_pow] at h3
    exact (natDegree_add_le _ _).trans_lt (max_lt (by omega) (by omega))), by
    simp [rf, coeff_X_pow_mul', S, s.2 _]⟩) fun a b => Subtype.ext (by
    simp only [S, AddSubgroup.coe_add, Pi.add_apply, Submodule.coe_add, Polynomial.map_add, mul_add,
      sum_add_distrib, map_add]; ring)

lemma σ_onto : Function.Surjective c.σ := by
  have lift : ∀ R : F[X], R.natDegree ≤ c.m0 → ∃ s : α → degreeLT k0 (c.m0 + 1),
      (∀ a j, (s a).1.coeff j = c.eps.repr (R.coeff j) a) := fun R hR => by
    have hc : ∀ a j, (∑ n ∈ R.support, monomial n (c.eps.repr (R.coeff n) a)).coeff j
        = c.eps.repr (R.coeff j) a := fun a j => by
      simp only [finsetSum_coeff, coeff_monomial, sum_ite_eq']
      split_ifs with h
      · rfl
      · rw [Polynomial.notMem_support_iff.1 h, map_zero]; rfl
    exact ⟨fun a => ⟨∑ n ∈ R.support, monomial n (c.eps.repr (R.coeff n) a), mem_degreeLT.2 ((degree_lt_iff_coeff_zero _ _).2 fun j hj => by
      rw [hc a j, coeff_eq_zero_of_natDegree_lt (by omega), map_zero]; rfl)⟩, hc⟩
  rintro ⟨P, hP, h0⟩
  have hM : (X ^ (c.m0 + 1) : F[X]).Monic := monic_X_pow _
  have e := modByMonic_add_div P (X ^ (c.m0 + 1))
  have d1 : (P %ₘ X ^ (c.m0 + 1)).natDegree ≤ c.m0 :=
    nd ⟨P %ₘ X ^ (c.m0 + 1), mem_degreeLT.2 (by simpa using degree_modByMonic_lt P hM)⟩
  have d2 : (P /ₘ X ^ (c.m0 + 1)).natDegree ≤ c.m0 := by
    have := nd (n := 2 * c.m0 + 1) ⟨P, hP⟩
    rw [natDegree_divByMonic _ hM, natDegree_X_pow]; simp only at this; omega
  obtain ⟨s1, h1⟩ := lift _ (rf_deg d1)
  obtain ⟨s2, h2⟩ := lift _ (rf_deg d2)
  have hS : ∀ (s : α → degreeLT k0 (c.m0 + 1)) (R : F[X]),
      (∀ a j, (s a).1.coeff j = c.eps.repr (R.coeff j) a) →
      ∑ a, C (c.eps a) * (s a).1.map (algebraMap k0 F) = R := fun s R h => by
    ext j
    simp only [finsetSum_coeff, coeff_C_mul, coeff_map, h, mul_comm (c.eps _), ← Algebra.smul_def,
      Basis.sum_repr]
  refine ⟨⟨fun ba => if ba.1 then s2 ba.2 else s1 ba.2, fun a => ?_⟩, Subtype.ext ?_⟩
  · have := congrArg (coeff · c.m0) e
    have h0' : P.coeff c.m0 = 0 := h0
    simp [coeff_X_pow_mul', h0'] at this
    simp [h1, rf, this]
  · simp only [σ, S, AddMonoidHom.mk'_apply, Bool.false_eq_true, if_false, if_true, hS _ _ h1,
      hS _ _ h2]
    simpa [rf] using e

noncomputable def y3 (Ω : D → F[X]) : B[X] :=
  ∑ d, up B (c.ν + 1) (c.br2 ((Ω d).eval c.ξ)) * c.κ (c.ι d)

lemma up_deg {g : k0[X]} {n : ℕ} (h : g.natDegree < n) {q : B[X]} (hq : q.natDegree ≤ c.ν) :
    (up B (c.ν + 1) g * q).natDegree < n * (c.ν + 1) := by
  have := natDegree_mul_le (p := up B (c.ν + 1) g) (q := q)
  rw [up_natDegree] at this
  nlinarith

lemma y3_deg (Ω : D → F[X]) : (c.y3 Ω).natDegree ≤ c.f * (c.ν + 1) :=
  natDegree_sum_le_of_forall_le _ _ fun _ _ => (c.up_deg (c.hb2 _).2 (c.hκ _)).le

/-- the public data; V0 is the verifier's check solved for rd(z3)(t2), with ct := pub. -/
noncomputable def pb : Pub k0 B K F τ ℓ (ϱQ ⊕ ϱS) c.Pads c.Sent where
  ν := c.ν; n := c.m0 + 1; f := c.f; r := c.r; l := c.l; e := c.e; x := c.x
  t1 := c.τ' * c.ξ; t2 := c.ξ⁻¹
  y1 i := up B (c.ν + 1) (c.br1 (c.L i))
  y2 i := up B (c.ν + 1) (c.br2 (c.L i))
  y3 i := c.y3 (c.Om i)
  y3' i := c.y3 (Sum.elim c.OmQ c.Pd i)
  u1 := c.br1 c.Z; u2 := c.br2 c.Z; zl := c.zl; zr := c.zr; zm := c.zm; σ := c.σ
  V0 z1 z2 P := (P.1.eval c.ξ / c.ξ ^ c.m0 + c.pub)
    - ∑ g, c.kb g * ((∑ j, c.A g j * (c.cF j z1).eval (c.τ' * c.ξ)) *
        ∑ j, c.Bg g j * (c.cF j z2).eval c.ξ⁻¹)
    - c.ξ * ∑ j, c.γ j * (c.cF j z1).eval (c.τ' * c.ξ)
  hν := c.hν; he := c.he; hxd := c.hxd; hxn := c.hxn; hxμ := c.hxμ; hk := c.hk; ht := c.ht
  hf := c.hf; h1 := c.h1; h2 := c.h2
  hu1 := ⟨by rw [(c.hb1 _).1]; exact c.hZ, (c.hb1 _).2.le⟩
  hu2 := ⟨by rw [(c.hb2 _).1]; exact c.hZ, (c.hb2 _).2.le⟩
  hy i := ⟨by rw [up_natDegree]; exact Nat.mul_le_mul_right _ (c.hb1 _).2.le,
    by rw [up_natDegree]; exact Nat.mul_le_mul_right _ (c.hb2 _).2.le, c.y3_deg _⟩
  hy' i := c.y3_deg _
  hz := c.hz; hσ := c.σ_onto

lemma cF_deg (j : Cm) {φ : B[X]} (h : φ.degree < ((c.m0 + 1) * (c.ν + 1) : ℕ)) :
    (c.cF j φ).natDegree ≤ c.m0 := by
  refine natDegree_map_le.trans (natDegree_le_iff_coeff_eq_zero.2 fun n hn => ?_)
  rw [rd_coeff, (degree_lt_iff_coeff_zero _ _).1 (deg_mul_lt h (c.hκ j)) _ (by nlinarith), map_zero]

lemma lin_deg (w : Cm → F) {R : ℓ → B[X]} {N : B[X]}
    (hR : ∀ i, (R i).degree < ((c.m0 + 1) * (c.ν + 1) : ℕ))
    (hN : N.degree < ((c.m0 + 1) * (c.ν + 1) : ℕ)) : (c.lin w R N).natDegree ≤ c.m0 :=
  natDegree_sum_le_of_forall_le _ _ fun _ _ => (natDegree_C_mul_le _ _).trans
    (natDegree_add_le_of_degree_le (natDegree_sum_le_of_forall_le _ _ fun _ _ =>
      (natDegree_C_mul_le _ _).trans (c.cF_deg _ (hR _)))
      ((natDegree_C_mul_le _ _).trans (c.cF_deg _ hN)))

lemma Pfree_deg {R : ℓ → B[X]} {N1 N2 : B[X]} {Q : ϱQ → B[X]}
    (hR : ∀ i, (R i).degree < ((c.m0 + 1) * (c.ν + 1) : ℕ))
    (h1 : N1.degree < ((c.m0 + 1) * (c.ν + 1) : ℕ)) (h2 : N2.degree < ((c.m0 + 1) * (c.ν + 1) : ℕ))
    (hQ : ∀ i, (Q i).degree < ((c.m0 + 1) * (c.ν + 1) : ℕ)) :
    c.Pfree R N1 N2 Q ∈ degreeLT F (2 * c.m0 + 2) := by
  have a : ∀ w, ((c.lin w R N1).comp (C c.τ' * X)).natDegree ≤ c.m0 := fun w =>
    natDegree_comp_le.trans (by
      simpa using Nat.mul_le_mul (c.lin_deg w hR h1) ((natDegree_C_mul_le c.τ' X).trans natDegree_X_le))
  have b : ∀ {s t : F[X]}, s.natDegree ≤ c.m0 + 1 → t.natDegree ≤ c.m0 →
      (s * t).natDegree < 2 * c.m0 + 2 := fun hs ht => natDegree_mul_le.trans_lt (by omega)
  exact add_mem (add_mem (add_mem (sum_mem fun g _ => md ((natDegree_C_mul_le _ _).trans_lt
      (b ((a _).trans (Nat.le_succ _)) (rf_deg (c.lin_deg _ hR h2)))))
      (md (b (natDegree_X_pow_le _) (a _))))
    (sum_mem fun i _ => sum_mem fun d _ => md
      (b ((c.hOm i d).trans (Nat.le_succ _)) (rf_deg (c.cF_deg _ (hR i))))))
    (sum_mem fun i _ => sum_mem fun d _ => md
      (b ((c.hOmQ i d).trans (Nat.le_succ _)) (rf_deg (c.cF_deg _ (hQ i)))))

/-- the honest prover: lane data, stored quotient rows Qd(N1,N2), hct = 'ct P = pub'. -/
noncomputable def wit (data : ℓ → c.pb.Rw) (Qd : c.pb.Rw → c.pb.Rw → ϱQ → c.pb.Rw)
    (hct : ∀ (tl : ℓ → c.pb.Tl) (N1 N2 : c.pb.Rw), (c.Pfree (fun i => c.pb.row (data i) (tl i))
      N1 N2 fun i => Qd N1 N2 i).coeff c.m0 = c.pub) : Wit c.pb where
  data := data
  late N1 N2 s := Sum.elim (Qd N1 N2) fun i => ⟨c.padrow s i, sum_mem fun ba _ => by
    split_ifs
    · exact md (c.up_deg (Nat.lt_succ_of_le (nd _)) (c.hε _))
    · exact zero_mem _⟩
  P0 tl N1 N2 := ⟨c.Pfree (fun i => c.pb.row (data i) (tl i)) N1 N2 (fun i => Qd N1 N2 i)
    - monomial c.m0 c.pub, sub_mem (c.Pfree_deg (fun _ => row_deg (p := c.pb) _ _) (mem_degreeLT.1 N1.2)
      (mem_degreeLT.1 N2.2) fun i => mem_degreeLT.1 (Qd N1 N2 i).2)
      (md ((natDegree_monomial_le _).trans_lt (by omega))), by simp [hct]⟩

lemma cF_row (d : D) (a : c.pb.Rw) (g : c.pb.Tl) : c.cF (c.ι d) (c.pb.row a g) = c.cF (c.ι d) a := by
  have := c.tail d g.1
  rw [cF, Pub.row, mul_add, map_add]
  erw [this, add_zero]; rfl

lemma pad_rows (s : c.Pads) : c.rows c.Pd (c.padrow s) = (c.σ s).1 := by
  classical
  have h : ∀ ba, c.cF (c.ι (c.pos ba).2) (c.padrow s (c.pos ba).1)
      = (s.1 ba).1.map (algebraMap k0 F) := fun ba => by
    rw [cF, padrow, mul_sum, map_sum, sum_eq_single ba]
    · rw [if_pos rfl, mul_left_comm, rd_up, c.dual, if_pos rfl, mul_one]
    · intro b _ hb
      split_ifs with h
      · rw [mul_left_comm, rd_up, c.dual, if_neg fun e => hb (c.hpos (Prod.ext h e)), mul_zero]
      · simp
    · simp
  rw [rows, ← Fintype.sum_prod_type' (fun i d => c.Pd i d * rf F c.m0 (c.cF (c.ι d) (c.padrow s i)))]
  simp only [Pd, sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  simp only [Prod.mk.eta, sum_ite_eq, mem_univ, if_true, h]
  change _ = rf F c.m0 (c.S s false) + X ^ (c.m0 + 1) * rf F c.m0 (c.S s true)
  rw [Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
  simp only [S, map_sum, rf_C_mul, mul_sum, mul_assoc, Bool.false_eq_true, if_false, if_true, one_mul]

/-- the P of the model is the formula for P on the FULL rows (tails included). -/
theorem P_true (data Qd hct) (tl a b s tr rest) :
    (view (c.wit data Qd hct) (tl, a, b, s, tr, rest)).P.1 + monomial c.m0 c.pub =
      c.Pfree (fun i => c.pb.row (data i) (tl i)) a.1 b.1
        (fun i => c.pb.row (Qd a.1 b.1 i) (tr (.inl i)))
      + c.rows c.Pd fun i => c.pb.row ((c.wit data Qd hct).late a.1 b.1 s (.inr i)) (tr (.inr i)) := by
  have := c.pad_rows s
  simp only [rows] at this
  simp only [view, wit, Pfree, rows, cF_row, Sum.elim_inr, this, Submodule.coe_add]
  change _ - _ + (c.σ s).1 + _ = _
  ring

lemma ev_cF (t : F) (j : Cm) (φ : B[X]) : (c.cF j φ).eval t = aeval t (rd c.l c.ν (c.κ j * φ)) :=
  eval_map_algebraMap _ _

lemma side_eval (t : F) (br : F → k0[X]) (h : ∀ y, aeval t (br y) = y) (w : Cm → F)
    (R : ℓ → B[X]) (N M : B[X]) :
    ∑ j, w j * (c.cF j (∑ i, up B (c.ν + 1) (br (c.L i)) * R i + (up B (c.ν + 1) (br c.Z) * N
      + up B (c.ν + 1) (minpoly k0 t) * M))).eval t = (c.lin w R N).eval t := by
  simp only [lin, eval_finsetSum, eval_mul, eval_add, eval_C, ev_cF, mul_add (c.κ _),
    mul_left_comm (c.κ _), map_add, map_sum, rd_up, map_mul, h, minpoly.aeval, zero_mul, add_zero,
    Finset.mul_sum _ _ (c.κ _)]

lemma rows_eval {ι : Type*} [Fintype ι] (Ω : ι → D → F[X]) {R : ι → B[X]}
    (hR : ∀ i, (R i).degree < ((c.m0 + 1) * (c.ν + 1) : ℕ)) :
    (c.rows Ω R).eval c.ξ = c.ξ ^ c.m0 * aeval c.ξ⁻¹ (rd c.l c.ν (∑ i, c.y3 (Ω i) * R i)) := by
  simp only [rows, y3, eval_finsetSum, eval_mul, rf_eval (c.cF_deg _ (hR _)) c.hξ, ev_cF, sum_mul,
    mul_assoc, map_sum, rd_up, map_mul, (c.hb2 _).1, mul_sum, mul_left_comm (c.ξ ^ c.m0)]

lemma V0_pure (R : ℓ → B[X]) (Lt : ϱQ ⊕ ϱS → B[X]) (N1 N2 M1 M2 M3 M3' : B[X]) (P : c.Sent)
    (hR : ∀ i, (R i).degree < ((c.m0 + 1) * (c.ν + 1) : ℕ))
    (hL : ∀ i, (Lt i).degree < ((c.m0 + 1) * (c.ν + 1) : ℕ))
    (h2 : N2.degree < ((c.m0 + 1) * (c.ν + 1) : ℕ)) (rd0 : rd c.l c.ν M3' = 0)
    (hP : P.1 + monomial c.m0 c.pub = c.Pfree R N1 N2 (fun i => Lt (.inl i))
      + c.rows c.Pd fun i => Lt (.inr i)) :
    aeval c.ξ⁻¹ (rd c.l c.ν (∑ i, c.y3 (c.Om i) * R i + ∑ i, c.y3 (Sum.elim c.OmQ c.Pd i) * Lt i
      + (up B (c.ν + 1) (minpoly k0 c.ξ⁻¹) * M3 + M3'))) = c.pb.V0
      (∑ i, up B (c.ν + 1) (c.br1 (c.L i)) * R i + (up B (c.ν + 1) (c.br1 c.Z) * N1
        + up B (c.ν + 1) (minpoly k0 (c.τ' * c.ξ)) * M1))
      (∑ i, up B (c.ν + 1) (c.br2 (c.L i)) * R i + (up B (c.ν + 1) (c.br2 c.Z) * N2
        + up B (c.ν + 1) (minpoly k0 c.ξ⁻¹) * M2)) P := by
  have h := congrArg (eval c.ξ) hP
  simp only [Pfree, eval_add, eval_mul, eval_finsetSum, eval_C, eval_comp, eval_X, eval_pow,
    eval_monomial, rf_eval (c.lin_deg _ hR h2) c.hξ,
    mul_left_comm _ (c.ξ ^ c.m0), ← mul_sum] at h
  rw [c.rows_eval _ hR, c.rows_eval _ (fun _ => hL _), c.rows_eval _ (fun _ => hL _)] at h
  have hx : c.ξ ^ c.m0 ≠ 0 := pow_ne_zero _ c.hξ
  simp only [pb, c.side_eval _ c.br1 (fun y => (c.hb1 y).1), c.side_eval _ c.br2 (fun y => (c.hb2 y).1),
    Fintype.sum_sum_type, map_add, rd_up, rd0, map_mul, minpoly.aeval, zero_mul, add_zero,
    Sum.elim_inl, Sum.elim_inr]
  rw [eq_sub_iff_add_eq, eq_sub_iff_add_eq, ← sub_eq_iff_eq_add, eq_div_iff hx]
  linear_combination -h

/-- **V0 holds in every honest run** once ct P = pub. -/
theorem V0_honest (data Qd hct) (co : c.pb.Coins) : V0ok c.pb (view (c.wit data Qd hct) co) := by
  obtain ⟨tl, ⟨N1, M1⟩, ⟨N2, M2⟩, s, tr, ⟨M3', M3⟩, U0⟩ := co
  exact c.V0_pure (fun i => c.pb.row (data i) (tl i))
    (fun i => c.pb.row ((c.wit data Qd hct).late N1 N2 s i) (tr i)) N1 N2 M1 M2 M3 M3'.1 _
    (fun _ => row_deg (p := c.pb) _ _) (fun _ => row_deg (p := c.pb) _ _) (mem_degreeLT.1 N2.2) M3'.2
    (c.P_true data Qd hct tl (N1, M1) (N2, M2) s tr ((M3', M3), U0))

open Classical in
/-- **Uniform view for the concrete protocol**: the only hypothesis on the witness is ct P = pub. -/
theorem uniform_view_concrete [Finite B] [Finite K] : ∃ N > 0, ∀ data Qd hct v,
    Nat.card {co // view (c.wit data Qd hct) co = v} = if Accept c.pb v then N else 0 := by
  have : Finite k0 := Finite.of_injective _ (algebraMap k0 B).injective
  obtain ⟨N, hN, h⟩ := uniform_view (p := c.pb)
  exact ⟨N, hN, fun data Qd hct => h _ (c.V0_honest data Qd hct)⟩
end Conc

lemma ct_mul (N : ℕ) (p q : F[X]) : (p * rf F N q).coeff N = ∑ j ∈ range (N + 1), p.coeff j * q.coeff j := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ fun i j => p.coeff i * (rf F N q).coeff j]
  refine sum_congr rfl fun j hj => ?_
  have := mem_range.1 hj
  change _ * (reflect N q).coeff _ = _
  rw [coeff_reflect, revAt_le (Nat.sub_le _ _), Nat.sub_sub_self (by omega)]

/-- One lane with the gate w·w + w = 0 at every position: two stored rows of quotient bits make ct P = 0, for all masks and tails. -/
lemma one_gate {B F : Type*} [Field B] [Algebra (ZMod 2) B] [Field F] [Algebra (ZMod 2) F] [Algebra B K]
    {ϱS α : Type*} [Fintype ϱS] [Fintype α] [DecidableEq ϱS]
    (c : Conc (ZMod 2) B K F τ Unit Bool ϱS Unit Unit α Unit) (h1 : c.kb = 1) (h2 : c.A = 1) (h3 : c.Bg = 1)
    (h4 : c.L = 1) (h5 : ∀ j ≤ c.m0, (c.Om () ()).coeff j = c.τ' ^ j)
    (h6 : ∀ b, ∀ j ≤ c.m0, (c.OmQ b ()).coeff j = (if b then c.Z ^ 2 else c.Z) * c.τ' ^ j) (h7 : c.pub = 0)
    (data : Unit → c.pb.Rw) : ∃ Qd : c.pb.Rw → c.pb.Rw → Bool → c.pb.Rw,
      ∀ (tl : Unit → c.pb.Tl) (N1 N2 : c.pb.Rw), (c.Pfree (fun i => c.pb.row (data i) (tl i))
        N1 N2 fun i => Qd N1 N2 i).coeff c.m0 = c.pub := by
  let bit : c.pb.Rw → ℕ → ZMod 2 := fun a j => (rd c.l c.ν (c.κ () * a.1)).coeff j
  let q : c.pb.Rw → c.pb.Rw → Bool → (ZMod 2)[X] := fun N1 N2 b => ∑ j ∈ range (c.m0 + 1), monomial j
    (if b then bit N1 j * bit N2 j else bit (data ()) j * (bit N1 j + bit N2 j))
  have dq : ∀ N1 N2 b, (q N1 N2 b).natDegree < c.m0 + 1 := fun _ _ _ => Nat.lt_succ_of_le
    (natDegree_sum_le_of_forall_le _ _ fun j hj => (natDegree_monomial_le _).trans (Nat.lt_succ_iff.1 (mem_range.1 hj)))
  refine ⟨fun N1 N2 b => ⟨up B (c.ν + 1) (q N1 N2 b) * c.ε (), Conc.md (c.up_deg (dq N1 N2 b) (c.hε _))⟩,
    fun tl N1 N2 => ?_⟩
  have hq : ∀ b, c.cF () (up B (c.ν + 1) (q N1 N2 b) * c.ε ()) = (q N1 N2 b).map (algebraMap _ F) := fun b => by
    have := c.dual () ()
    rw [Conc.cF, mul_left_comm, rd_up, this, if_pos rfl, mul_one]
  have hr : c.cF () (c.pb.row (data ()) (tl ())) = c.cF () (data ()) := c.cF_row () _ _
  have hb : ∀ (a : c.pb.Rw) j, (c.cF () a).coeff j = algebraMap _ F (bit a j) := fun a j => coeff_map _ _
  have two : (2 : F) = 0 := by rw [← map_ofNat (algebraMap (ZMod 2) F) 2]; exact (congrArg _ (by decide)).trans (map_zero _)
  simp only [Conc.Pfree, Conc.rows, Conc.lin, Fintype.sum_unique, Fintype.sum_bool, coeff_add, h1, h2, h3, h4, h7,
    Pi.one_apply, map_one, one_mul, ct_mul, comp_C_mul_X_coeff, coeff_C_mul, PUnit.default_eq_unit, hq, hr, hb]
  rw [coeff_X_pow_mul', if_neg (by omega), add_zero, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_eq_zero fun j hj => ?_
  have hj' := Nat.lt_succ_iff.1 (mem_range.1 hj)
  have sq : algebraMap _ F (bit (data ()) j) * algebraMap _ F (bit (data ()) j) = algebraMap _ F (bit (data ()) j) := by
    rw [← map_mul]; congr 1; generalize bit (data ()) j = x; revert x; decide
  simp only [h5 j hj', h6 _ j hj', q, coeff_map, finset_sum_coeff, coeff_monomial, sum_ite_eq', hj, if_true,
    Bool.false_eq_true, if_false, map_mul, map_add]
  linear_combination c.τ' ^ j * sq + c.τ' ^ j * (algebraMap _ F (bit (data ()) j) * (1 + c.Z *
    (algebraMap _ F (bit N1 j) + algebraMap _ F (bit N2 j))) +
    c.Z ^ 2 * algebraMap _ F (bit N1 j) * algebraMap _ F (bit N2 j)) * two

/-- sixteen points of GF(2^16) of degree 16, no two conjugate. -/
theorem points16 : ∃ x : Fin 16 → GaloisField 2 16, (∀ q, (minpoly (ZMod 2) (x q)).natDegree = 16) ∧
    Function.Injective fun q => minpoly (ZMod 2) (x q) := by
  classical
  letI := Fintype.ofFinite (GaloisField 2 16)
  have hB := GaloisField.finrank 2 (n := 16) (by norm_num)
  have hc : Fintype.card (GaloisField 2 16) = 65536 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 16 (by norm_num)]; norm_num
  have int : ∀ y : GaloisField 2 16, IsIntegral (ZMod 2) y := fun y => .of_finite _ y
  let p : (GaloisField 2 16)[X] := X ^ 256 - X
  have hp : p.natDegree = 256 := by simp only [p]; compute_degree!
  have hp0 : p ≠ 0 := fun h => by simp [h] at hp
  let S := univ.filter fun y : GaloisField 2 16 => (minpoly (ZMod 2) y).natDegree = 16
  have small : Sᶜ ⊆ p.roots.toFinset := fun y hy => by
    have h16 : (minpoly (ZMod 2) y).natDegree ≠ 16 := by simpa [S] using hy
    have hd : (minpoly (ZMod 2) y).natDegree ∣ 2 ^ 4 := by simpa [hB] using minpoly.degree_dvd (int y)
    have h8 : (minpoly (ZMod 2) y).natDegree ∣ 8 := by
      obtain ⟨i, hi, e⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hd
      rw [e] at h16 ⊢; interval_cases i <;> simp_all
    have := ((minpoly.irreducible (int y)).natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X).1 h8
    have := aeval_eq_zero_of_dvd_aeval_eq_zero this (minpoly.aeval _ y)
    simpa [p, hp0, Nat.card_zmod] using And.intro hp0 this
  have c1 : #Sᶜ ≤ 256 := (card_le_card small).trans ((Multiset.toFinset_card_le _).trans (hp ▸ card_roots' p))
  have c2 : 65536 - 256 ≤ #S := by rw [card_compl, hc] at c1; omega
  have c3 : #S ≤ 16 * #(S.image (minpoly (ZMod 2))) := card_le_mul_card_image _ _ fun m hm => by
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hm
    have hy' : (minpoly (ZMod 2) y).natDegree = 16 := (mem_filter.1 hy).2
    refine (card_le_card (t := ((minpoly (ZMod 2) y).aroots (GaloisField 2 16)).toFinset) fun z hz => ?_).trans
      ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans (natDegree_map_le.trans hy'.le)))
    rw [Multiset.mem_toFinset, mem_aroots]
    exact ⟨minpoly.ne_zero (int y), (mem_filter.1 hz).2 ▸ minpoly.aeval _ z⟩
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α := Fin 16) (β := S.image (minpoly (ZMod 2)))
    (by rw [Fintype.card_fin, Fintype.card_coe]; omega)
  choose x hx using fun q => mem_image.1 (f q).2
  exact ⟨x, fun q => (mem_filter.1 (hx q).1).2, fun a b h => f.injective (Subtype.ext (by rw [← (hx a).2, ← (hx b).2]; exact h))⟩

/-- The hypotheses of Conc and hct hold together at the sizes of Section G: B = 2^16, F = 2^128, μ = 2, m = 256, r = 93 and
16 opened points, with one lane, one data component and the gate w·w + w = 0, of which every row is a witness. -/
theorem instance_at_parameters : ∃ c : Conc (ZMod 2) (GaloisField 2 16) (GaloisField 2 16) (GaloisField 2 128)
    (Fin 16) Unit Bool (Bool × Fin 128) Unit Unit (Fin 128) Unit, c.m0 = 255 ∧ c.f = 128 ∧ c.r = 93 ∧
    c.kb = 1 ∧ c.A = 1 ∧ c.Bg = 1 ∧ c.L = 1 ∧ c.γ = 1 ∧ c.ν + 1 = 2 ∧ c.pub = 0 ∧ (minpoly (ZMod 2) c.Z).natDegree = 128 ∧
    (∀ j ≤ c.m0, (c.Om () ()).coeff j = c.τ' ^ j) ∧
    (∀ b, ∀ j ≤ c.m0, (c.OmQ b ()).coeff j = (if b then c.Z ^ 2 else c.Z) * c.τ' ^ j) ∧
    ∀ data : Unit → c.pb.Rw, ∃ Qd : c.pb.Rw → c.pb.Rw → Bool → c.pb.Rw,
      ∀ (tl : Unit → c.pb.Tl) (N1 N2 : c.pb.Rw), (c.Pfree (fun i => c.pb.row (data i) (tl i))
        N1 N2 fun i => Qd N1 N2 i).coeff c.m0 = c.pub := by
  obtain ⟨x, hx, hxn⟩ := points16
  let t := Field.powerBasisOfFiniteOfSeparable (ZMod 2) (GaloisField 2 128)
  have hb := GaloisField.finrank 2 (n := 16) (by norm_num)
  have hF := GaloisField.finrank 2 (n := 128) (by norm_num)
  have hd : t.dim = 128 := by rw [← t.finrank, hF]
  have ht : (minpoly (ZMod 2) t.gen).natDegree = 128 := by rw [t.natDegree_minpoly, hd]
  have h0 : t.gen ≠ 0 := fun h => by rw [h, minpoly.zero, natDegree_X] at ht; omega
  have h1 : t.gen ^ 2 * t.gen⁻¹ = t.gen := by field_simp
  let e := Module.finBasisOfFinrankEq (ZMod 2) _ hb
  choose br hbr using t.exists_eq_aeval
  obtain ⟨T, dT, cT⟩ : ∃ T : (GaloisField 2 128)[X], T.natDegree ≤ 255 ∧ ∀ j ≤ 255, T.coeff j = (t.gen ^ 2) ^ j :=
    ⟨∑ j ∈ range 256, monomial j ((t.gen ^ 2) ^ j), natDegree_sum_le_of_forall_le _ _ fun j hj =>
      (natDegree_monomial_le _).trans (Nat.lt_succ_iff.1 (mem_range.1 hj)), fun j hj => by
      simp only [finset_sum_coeff, coeff_monomial, sum_ite_eq', mem_range, Nat.lt_succ_of_le hj, if_true]⟩
  refine ⟨⟨1, 255, 128, 93, e.coord 0, e 1, x, t.gen ^ 2, t.gen⁻¹, t.gen, 0,
    fun _ => X ^ ((0 : Fin 2) : ℕ) * C (e 0), fun _ => X ^ (1 - ((0 : Fin 2) : ℕ)) * C 1, id, br, br,
    1, 1, 1, 1, 1, fun _ _ => T, fun b _ => C (if b then t.gen ^ 2 else t.gen) * T, Module.finBasisOfFinrankEq (ZMod 2) _ hF, fun a => (a, ()),
    fun _ => X, fun _ => X, fun _ => X, le_rfl, e.ne_zero 1,
    fun q => by rw [hx, hb], hxn, sq_inj x fun _ _ h => hxn (congrArg _ h),
    by simp [hb], by simp, by simp [hb], by rw [h1, ht], by rw [inv_inv, ht], inv_ne_zero h0,
    h0, fun y => by rw [h1]; exact ⟨(hbr y).2.symm, (hbr y).1.trans_eq hd⟩,
    fun y => by rw [inv_inv]; exact ⟨(hbr y).2.symm, (hbr y).1.trans_eq hd⟩, by simp, by simp,
    fun _ _ => by rw [(comps (e.coord 0) 1 0 0 1 (e 0)).1]; simp,
    fun _ g => by rw [(comps (e.coord 0) 1 0 0 1 (e 1)).2 (by simp) g], fun _ _ => dT,
    fun _ _ => (natDegree_C_mul_le _ _).trans dT,
    fun _ _ h => congrArg Prod.fst h, by simp⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ht, cT,
    fun b j hj => (coeff_C_mul T).trans (congrArg _ (cT j hj)), ?_⟩
  exact one_gate _ rfl rfl rfl rfl cT (fun b j hj => (coeff_C_mul T).trans (congrArg _ (cT j hj))) rfl

#print axioms crt
#print axioms side
#print axioms unit
#print axioms noroot
#print axioms m3_step
#print axioms uniform_view
#print axioms comps
#print axioms Conc.P_true
#print axioms Conc.V0_honest
#print axioms Conc.uniform_view_concrete
#print axioms instance_at_parameters
end RowLeafHiding
