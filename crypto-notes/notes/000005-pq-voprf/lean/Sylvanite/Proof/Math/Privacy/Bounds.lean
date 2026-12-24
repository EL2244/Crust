import Sylvanite.Proof.Math.Privacy.Ideal
/-!
# From the key conditions to the operator and Frobenius bounds used for the privacy of one attempt
-/

namespace Sylvanite.Privacy

open scoped BigOperators
open Matrix Params

theorem nsqV_cast {ι : Type} [Fintype ι] {N : ℕ} [NeZero N] (a : ι → Neg ℤ N) :
    (Neg.nsqV a : ℝ) = ∑ i, (Neg.nsq (a i) : ℝ) := by simp [Neg.nsqV]

/-- The triangle inequality for lengths of ring vectors. -/
theorem nsqV_add_le {ι : Type} [Fintype ι] {N : ℕ} [NeZero N] {a b : ι → Neg ℤ N} {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (ha : (Neg.nsqV a : ℝ) ≤ A ^ 2) (hb : (Neg.nsqV b : ℝ) ≤ B ^ 2) :
    (Neg.nsqV (a + b) : ℝ) ≤ (A + B) ^ 2 := by
  rw [← sqNorm_coordV] at ha hb ⊢
  rw [map_add]
  generalize coordV ι N a = x at *
  generalize coordV ι N b = y at *
  simp only [sqNorm] at *
  have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => (x i : ℝ)) fun i => (y i : ℝ)
  have h1 : ∑ i, (x i : ℝ) * y i ≤ A * B := by
    refine le_trans (le_abs_self _) (abs_le_of_sq_le_sq ?_ (mul_nonneg hA hB))
    rw [mul_pow]
    exact cs.trans (mul_le_mul ha hb (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _))
  have e : ∑ i, (((x + y) i : ℤ) : ℝ) ^ 2 =
      ∑ i, (x i : ℝ) ^ 2 + 2 * ∑ i, (x i : ℝ) * y i + ∑ i, (y i : ℝ) ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [Pi.add_apply]; push_cast; ring
  rw [e]; nlinarith

variable {P : Params} {w : P.PkWit}

theorem K_eq_keyMat : w.K = keyMat P.tz (fun b => P.incl (w.kt b)) w.Pv := rfl

theorem K_apply (i c) : w.K i c = w.diag i c + P.tz * w.Pv i c := rfl

theorem sum_diag {M : Type} [AddCommMonoid M] (f : P.Rz → M) (hf : f 0 = 0) (i : Fin P.m) :
    ∑ c, f (w.diag i c) = ∑ b, f (P.incl (w.kt b)) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_eq_single i]
  · simp [PkWit.diag]
  · intro j _ hj; simp [PkWit.diag, hj.symm, hf]
  · simp

/-- (K1) alone gives these bounds. -/
theorem keyBounds_of_K1 {σ₁ σ₂ : ℝ} (h : w.K1 σ₁ σ₂) :
    KeyBounds w (σ₁ ^ 2) (σ₂ ^ 2) (σ₁ ^ 2) (P.m * σ₂ ^ 2) where
  nonneg₁ := sq_nonneg _
  nonneg₂ := sq_nonneg _
  op₁ := k1_op fun ω hω => (h ω hω).1
  op₂ a := by
    rw [K_eq_keyMat]
    exact k1_key_op (k := fun b => P.incl (w.kt b)) (fun ω hω => (h ω hω).2) a
  frob₁ := k1_frob fun ω hω => (h ω hω).1
  frob₂ := by
    have row : ∀ i, ∑ c, (Neg.nsq (P.tz * w.K i c) : ℝ) ≤ σ₂ ^ 2 := fun i => by
      rw [← nsqV_cast]
      refine nsqV_le_of_emb_le (a := fun c => P.tz * w.K i c) fun ω hω => ?_
      have h2 := (h ω hω).2
      have hd := sum_diag (w := w) (fun x => ‖Neg.emb ω hω x‖ ^ 2) (by simp) i
      generalize Neg.emb ω hω = e at h2 hd ⊢
      have m := sqrt_sum_add_le (fun c => e (w.diag i c)) fun c => e P.tz * e (w.Pv i c)
      have p : √(∑ c, ‖e P.tz * e (w.Pv i c)‖ ^ 2) ≤
          ‖e P.tz‖ * √(∑ i, ∑ c, ‖e (w.Pv i c)‖ ^ 2) := by
        simp only [norm_mul, mul_pow, ← Finset.mul_sum]
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
        gcongr
        exact Finset.single_le_sum (f := fun i => ∑ c, ‖e (w.Pv i c)‖ ^ 2)
          (fun _ _ => by positivity) (Finset.mem_univ i)
      simp only [K_apply, map_mul, map_add, norm_mul, mul_pow, ← Finset.mul_sum]
      rw [hd] at m
      have s0 : 0 ≤ ∑ c, ‖e (w.diag i c) + e P.tz * e (w.Pv i c)‖ ^ 2 := by positivity
      rw [← Real.sq_sqrt s0, ← mul_pow]
      refine pow_le_pow_left₀ (by positivity) (le_trans ?_ h2) 2
      gcongr
      linarith
    refine (Finset.sum_le_sum fun i _ => row i).trans (le_of_eq ?_)
    simp

theorem nsq_tz_mul_le {τ2 : ℝ} (hτ : ∀ ω hω, ‖Neg.emb ω hω P.tz‖ ^ 2 ≤ τ2) (a : P.Rz) :
    (Neg.nsq (P.tz * a) : ℝ) ≤ τ2 * Neg.nsq a := by
  simpa [Neg.nsqV] using nsqV_smul_le hτ fun _ : Unit => a

theorem emb_incl_sq_le (hd : Even P.d) (a : P.Rd) (ω : ℂ) (hω : ω ^ P.N = -1) :
    ‖Neg.emb ω hω (P.incl a)‖ ^ 2 ≤ (P.d / 2 : ℝ) * Neg.nsq a := by
  rw [incl, emb_incl]; exact emb_sq_le hd _ _ a

theorem tau_nonneg {τ2 : ℝ} (hτ : ∀ ω hω, ‖Neg.emb ω hω P.tz‖ ^ 2 ≤ τ2) : 0 ≤ τ2 :=
  (sq_nonneg _).trans (hτ _ (root_pow 0))

/-- (K1*) implies (K1) with σ₂ = σv + σk. -/
theorem K1s.k1 {F0 F1 F2 σ₁ σv τ2 σk : ℝ} (hd : Even P.d)
    (hτ : ∀ ω hω, ‖Neg.emb ω hω P.tz‖ ^ 2 ≤ τ2) (h : K1s F0 F1 F2 σ₁ σv w) (hk0 : 0 ≤ σk)
    (hk : τ2 * (P.d / 2) * F2 ≤ σk ^ 2) : w.K1 σ₁ (σv + σk) := fun ω hω => by
  refine ⟨(h.2.2.2 ω hω).1, ?_⟩
  have h1 := (h.2.2.2 ω hω).2
  have h2 : ∑ b, ‖Neg.emb ω hω (P.incl (w.kt b))‖ ^ 2 ≤ (P.d / 2 : ℝ) * F2 :=
    (Finset.sum_le_sum fun b _ => emb_incl_sq_le hd _ ω hω).trans (by
      rw [← Finset.mul_sum]; gcongr; exact h.2.2.1)
  have h3 : ‖Neg.emb ω hω P.tz‖ * √(∑ b, ‖Neg.emb ω hω (P.incl (w.kt b))‖ ^ 2) ≤ σk := by
    refine le_trans (le_abs_self _) (abs_le_of_sq_le_sq ?_ hk0)
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    refine le_trans ?_ hk
    rw [mul_assoc]
    exact mul_le_mul (hτ ω hω) h2 (by positivity) (tau_nonneg hτ)
  rw [mul_add, ← mul_assoc, ← sq]
  linarith

/-- (K1*) gives tighter Frobenius bounds. -/
theorem keyBounds_of_K1s {F0 F1 F2 σ₁ σv τ2 σk v u Φ₁ : ℝ} (hd : Even P.d)
    (hτ : ∀ ω hω, ‖Neg.emb ω hω P.tz‖ ^ 2 ≤ τ2) (h : K1s F0 F1 F2 σ₁ σv w) (hk0 : 0 ≤ σk)
    (hk : τ2 * (P.d / 2) * F2 ≤ σk ^ 2) (hv : σv ≤ v ∨ (0 ≤ v ∧ τ2 ^ 2 * F1 ≤ v ^ 2))
    (hu0 : 0 ≤ u) (hu : P.m * τ2 * F2 ≤ u ^ 2) (hΦ : σ₁ ^ 2 ≤ Φ₁ ∨ τ2 * F0 ≤ Φ₁) :
    KeyBounds w (σ₁ ^ 2) ((σv + σk) ^ 2) Φ₁ ((v + u) ^ 2) := by
  have B := keyBounds_of_K1 (h.k1 hd hτ hk0 hk)
  have t0 := tau_nonneg hτ
  refine ⟨B.nonneg₁, B.nonneg₂, B.op₁, B.op₂, ?_, ?_⟩
  · rcases hΦ with hΦ | hΦ
    · exact B.frob₁.trans hΦ
    · refine le_trans ?_ ((mul_le_mul_of_nonneg_left h.1 t0).trans hΦ)
      simp only [mul_add, Finset.mul_sum]
      gcongr <;> exact nsq_tz_mul_le hτ _
  · have σ0 : 0 ≤ σv := le_trans (by positivity) (h.2.2.2 _ (root_pow 0)).2
    have v0 : 0 ≤ v := hv.elim (σ0.trans ·) And.left
    have a : (Neg.nsqV fun x : Fin P.m × P.Col => P.tz * (P.tz * w.Pv x.1 x.2) : ℝ) ≤ v ^ 2 := by
      rcases hv with hv | hv
      · refine le_trans (nsqV_le_of_emb_le fun ω hω => ?_) (pow_le_pow_left₀ σ0 hv 2)
        have := pow_le_pow_left₀ (by positivity) (h.2.2.2 ω hω).2 2
        rw [mul_pow, Real.sq_sqrt (by positivity)] at this
        refine le_trans (le_of_eq ?_) this
        rw [Fintype.sum_prod_type]
        simp only [map_mul, norm_mul, mul_pow, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      · refine le_trans ?_ ((mul_le_mul_of_nonneg_left h.2.1 (sq_nonneg τ2)).trans hv.2)
        rw [nsqV_cast, Fintype.sum_prod_type]
        simp only [Finset.mul_sum]
        gcongr
        refine (nsq_tz_mul_le hτ _).trans ?_
        rw [sq, mul_assoc]
        exact mul_le_mul_of_nonneg_left (nsq_tz_mul_le hτ _) t0
    have b : (Neg.nsqV fun x : Fin P.m × P.Col => P.tz * w.diag x.1 x.2 : ℝ) ≤ u ^ 2 := by
      refine le_trans ?_ hu
      rw [nsqV_cast, Fintype.sum_prod_type]
      have row : ∀ i, ∑ c, (Neg.nsq (P.tz * w.diag i c) : ℝ) ≤ τ2 * F2 := fun i => by
        rw [sum_diag (fun x => (Neg.nsq (P.tz * x) : ℝ)) (by simp) i]
        refine le_trans ?_ (mul_le_mul_of_nonneg_left h.2.2.1 t0)
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun b _ => (nsq_tz_mul_le hτ _).trans (by rw [P.nsq_incl])
      refine (Finset.sum_le_sum fun i _ => row i).trans (le_of_eq ?_)
      simp [mul_assoc]
    have := nsqV_add_le v0 hu0 a b
    rw [nsqV_cast, Fintype.sum_prod_type] at this
    refine le_trans (le_of_eq ?_) this
    simp only [K_apply, Pi.add_apply, mul_add, add_comm]

variable (h : Fin P.e → P.F)

/-- The matrix of a ↦ a_b - h~_b a_0. -/
noncomputable def tagMat : Matrix (Fin P.e × Fin P.m) P.Col P.Rz :=
  Matrix.of fun r c => Pi.single (M := fun _ => P.Rz) (r.1.succ, r.2) 1 c -
    Pi.single (M := fun _ => P.Rz) (0, r.2) (hz h r.1) c

theorem tagMat_mulVec (a : P.Col → P.Rz) (r) :
    (tagMat h *ᵥ a) r = a (r.1.succ, r.2) - hz h r.1 * a (0, r.2) := by
  simp [tagMat, mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib, Pi.single_apply]

theorem tagMat_row (r) : ∑ c, Neg.nsq (tagMat h r c) = 1 + Neg.nsq (P.short (h r.1)) := by
  have ne : ((r.1.succ, r.2) : P.Col) ≠ (0, r.2) := fun e => Fin.succ_ne_zero _ (congrArg Prod.fst e)
  rw [Finset.sum_eq_add (r.1.succ, r.2) (0, r.2) ne]
  · simp [tagMat, ne, ne.symm, hz, P.nsq_incl]
  · intro c _ hc; simp [tagMat, hc.1, hc.2]
  · simp
  · simp

theorem tagMat_op (hd : Even P.d) (hh : ∀ b, Neg.nsq (P.short (h b)) ≤ P.Fh2) (a : P.Col → P.Rz) :
    (Neg.nsqV (tagMat h *ᵥ a) : ℝ) ≤ P.e * (1 + P.d / 2 * P.Fh2) * Neg.nsqV a := by
  refine nsqV_le_of_emb fun ω hω => ?_
  have hH : ∀ b, ‖Neg.emb ω hω (hz h b)‖ ^ 2 ≤ (P.d / 2 : ℝ) * P.Fh2 := fun b =>
    (emb_incl_sq_le hd _ ω hω).trans (by gcongr; exact_mod_cast hh b)
  generalize Neg.emb ω hω = e at hH ⊢
  rw [Fintype.sum_prod_type]
  have blk : ∀ b, ∑ i, ‖e ((tagMat h *ᵥ a) (b, i))‖ ^ 2 ≤
      (1 + P.d / 2 * P.Fh2) * ∑ c, ‖e (a c)‖ ^ 2 := fun b => by
    have h1 : ∑ i, (‖e (a (b.succ, i))‖ ^ 2 + ‖e (a (0, i))‖ ^ 2) ≤ ∑ c, ‖e (a c)‖ ^ 2 := by
      rw [Fintype.sum_prod_type, Fin.sum_univ_succ, Finset.sum_add_distrib, add_comm]
      gcongr
      exact Finset.single_le_sum (f := fun b : Fin P.e => ∑ i, ‖e (a (b.succ, i))‖ ^ 2)
        (fun _ _ => by positivity) (Finset.mem_univ b)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 (by positivity))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [tagMat_mulVec, map_sub, map_mul]
    have t := pow_le_pow_left₀ (norm_nonneg _)
      (norm_sub_le (e (a (b.succ, i))) (e (hz h b) * e (a (0, i)))) 2
    rw [norm_mul] at t
    refine t.trans (le_trans ?_ (mul_le_mul_of_nonneg_right (add_le_add_right (hH b) 1)
      (by positivity)))
    nlinarith [sq_nonneg (‖e (hz h b)‖ * ‖e (a (b.succ, i))‖ - ‖e (a (0, i))‖)]
  refine (Finset.sum_le_sum fun b _ => blk b).trans (le_of_eq ?_)
  simp [mul_assoc]

variable (w) in
/-- The matrix of a ↦ (-P_r t a, -P_u t a, t a, L t a, e'). -/
noncomputable def xiMat : Matrix (Row P) P.Col P.Rz :=
  fromRows (-(P.tz • w.Pr)) (fromRows (-(P.tz • w.Pu)) (fromRows (P.tz • 1)
    (fromRows (((P.L : P.Rz) * P.tz) • 1) (tagMat h))))

theorem tagged_T (n) : (tagged h).T n = tagT h ((coeffs P _).symm n) := rfl

theorem mulV_eq {ι : Type} (c : P.Rz) (a : Vec P ι) (g) : mulV P ι c a g = c • a g := rfl

theorem xiB_T : ((coeffs P _).toAddMonoidHom.comp (xiB w h)).comp (tagged h).T =
    diagMap (xiMat w h) := by
  refine AddMonoidHom.ext fun n => congrArg (coeffs P _) ?_
  rw [tagged_T]
  generalize (coeffs P P.Col).symm n = a
  funext g i
  simp only [xiB, AddMonoidHom.mk'_apply, blocks_tagT, mulV_eq]
  rcases i with i | i | i | i | i
  · simp [xiMat, neg_mulVec, smul_mulVec, mulVec_smul]
  · simp [xiMat, neg_mulVec, smul_mulVec, mulVec_smul]
  · simp [xiMat, smul_mulVec]
  · simp [xiMat, smul_mulVec, mul_assoc]
  · simp [xiMat, tagMat_mulVec, tagT]

theorem whB_T : ((coeffs P _).toAddMonoidHom.comp (whB w h)).comp (tagged h).T =
    diagMap (-(P.tz • w.K)) := by
  refine AddMonoidHom.ext fun n => congrArg (coeffs P _) ?_
  rw [tagged_T]
  generalize (coeffs P P.Col).symm n = a
  funext g
  simp [whB, blocks_tagT, mulV_eq, neg_mulVec, smul_mulVec, mulVec_smul]

theorem nsqV_neg {ι : Type} [Fintype ι] (a : ι → P.Rz) : Neg.nsqV (-a) = Neg.nsqV a := by
  simp [Neg.nsqV]

theorem sum_nsq_smul_one {ι : Type} [Fintype ι] [DecidableEq ι] (c : P.Rz) :
    ∑ i, ∑ j, (Neg.nsq ((c • (1 : Matrix ι ι P.Rz)) i j) : ℝ) = Fintype.card ι * Neg.nsq c := by
  have : ∀ i : ι, ∑ j, (Neg.nsq ((c • (1 : Matrix ι ι P.Rz)) i j) : ℝ) = Neg.nsq c := fun i => by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [one_apply_ne hj.symm]
    · simp
  simp only [this]; simp

theorem bounded_xiB {a₁ a₂ Φ₁ Φ₂ τ2 : ℝ} (hK : KeyBounds w a₁ a₂ Φ₁ Φ₂) (hd : Even P.d)
    (hτ : ∀ ω hω, ‖Neg.emb ω hω P.tz‖ ^ 2 ≤ τ2) (hh : ∀ b, Neg.nsq (P.short (h b)) ≤ P.Fh2) :
    Bounded (((coeffs P _).toAddMonoidHom.comp (xiB w h)).comp (tagged h).T)
      (a₁ + (1 + P.L ^ 2) * τ2 + P.e * (1 + P.d / 2 * P.Fh2))
      (P.G * P.N * (Φ₁ + (P.e + 1) * P.m * (1 + P.L ^ 2) * Neg.nsq P.t +
        P.e * P.m * (1 + P.Fh2))) := by
  rw [xiB_T]
  have := hK.nonneg₁
  have := tau_nonneg hτ
  refine bounded_diagMap _ (by positivity) (fun a => ?_) ?_
  · have h1 := hK.op₁ a
    have h2 := nsqV_smul_le hτ a
    have h3 := tagMat_op h hd hh a
    have h4 : (Neg.nsqV (((P.L : P.Rz) * P.tz) • a) : ℝ) = P.L ^ 2 * Neg.nsqV (P.tz • a) := by
      simp [Neg.nsqV, mul_assoc, Neg.nsq_natCast_mul, Finset.mul_sum]
    have h5 := mul_le_mul_of_nonneg_left h2 (sq_nonneg (P.L : ℝ))
    simp only [xiMat, fromRows_mulVec, Neg.nsqV_sum_elim, neg_mulVec, nsqV_neg, smul_mulVec,
      one_mulVec, ← mulVec_smul]
    push_cast
    linarith
  · have h1 := hK.frob₁
    have h3 : ∑ r, ∑ c, (Neg.nsq (tagMat h r c) : ℝ) ≤ P.e * P.m * (1 + P.Fh2) := by
      have row : ∀ r, ∑ c, (Neg.nsq (tagMat h r c) : ℝ) ≤ 1 + P.Fh2 := fun r => by
        have := tagMat_row h r
        have := hh r.1
        exact_mod_cast (by linarith : ∑ c, Neg.nsq (tagMat h r c) ≤ 1 + (P.Fh2 : ℤ))
      exact (Finset.sum_le_sum fun r _ => row r).trans (le_of_eq (by simp; ring))
    simp only [xiMat]
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [fromRows_apply_inl, fromRows_apply_inr, sum_nsq_smul_one, Neg.nsq_natCast_mul,
      P.nsq_tz, Matrix.neg_apply, Neg.nsq_neg]
    simp only [Matrix.smul_apply, smul_eq_mul, Fintype.card_prod, Fintype.card_fin]
    push_cast
    linarith

theorem bounded_whB {a₁ a₂ Φ₁ Φ₂ : ℝ} (hK : KeyBounds w a₁ a₂ Φ₁ Φ₂) :
    Bounded (((coeffs P _).toAddMonoidHom.comp (whB w h)).comp (tagged h).T) a₂
      (P.G * P.N * Φ₂) := by
  rw [whB_T]
  refine bounded_diagMap _ hK.nonneg₂ (fun a => ?_) ?_
  · rw [neg_mulVec, nsqV_neg, smul_mulVec, ← mulVec_smul]; exact hK.op₂ a
  · simpa using hK.frob₂

theorem noise_budget {a₁ a₂ Φ₁ Φ₂ sr sw : ℝ} (hK : KeyBounds w a₁ a₂ Φ₁ Φ₂) (n) :
    ∑ i, (coordN P (shiftN w h ((tagged h).T n)) i : ℝ) ^ 2 / widthN P sr sw i ^ 2 ≤
      (a₁ / sr ^ 2 + a₂ / sw ^ 2) * sqNorm n := by
  obtain ⟨a, rfl⟩ := (coeffs P P.Col).surjective n
  have e : ∑ i, (coordN P (shiftN w h ((tagged h).T (coeffs P _ a))) i : ℝ) ^ 2 /
      widthN P sr sw i ^ 2 =
      sqNorm (coeffs P _ (mulM w.K (mulV P _ P.tz a))) / sw ^ 2 +
      (sqNorm (coeffs P _ (mulM w.Pr (mulV P _ P.tz a))) +
        sqNorm (coeffs P _ (mulM w.Pu (mulV P _ P.tz a)))) / sr ^ 2 := by
    rw [tagged_T, AddEquiv.symm_apply_apply, Fintype.sum_sum_type, Fintype.sum_sum_type, add_div]
    simp only [shiftN, AddMonoidHom.comp_apply, blocks_tagT, sqNorm, Finset.sum_div]
    rfl
  rw [e]
  simp only [sqNorm_coeffs, mulM_apply, mulV_eq, ← Finset.sum_add_distrib]
  have h1 := Finset.sum_le_sum fun g (_ : g ∈ Finset.univ) => hK.op₁ (a g)
  have h2 := Finset.sum_le_sum fun g (_ : g ∈ Finset.univ) => hK.op₂ (a g)
  rw [← Finset.mul_sum] at h1 h2
  rw [add_mul, div_mul_eq_mul_div, div_mul_eq_mul_div, add_comm]
  gcongr

end Sylvanite.Privacy
