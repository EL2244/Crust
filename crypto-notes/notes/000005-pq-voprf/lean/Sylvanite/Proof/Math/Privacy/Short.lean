import Sylvanite.Proof.Math.Privacy.Ideal
import Sylvanite.Proof.Math.Privacy.NormTail
import Sylvanite.Proof.Math.Protocol.Honest

/-!
# The client's own norm test fails rarely, under any public key
-/

namespace Sylvanite.Privacy

open scoped ENNReal BigOperators
open Matrix Params

theorem sqNorm_add_le {ι : Type} [Fintype ι] {x y : ι → ℤ} {c a b : ℝ} (hc : 0 ≤ c) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hx : sqNorm x ≤ c * a ^ 2) (hy : sqNorm y ≤ c * b ^ 2) :
    sqNorm (x + y) ≤ c * (a + b) ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => (x i : ℝ)) fun i => (y i : ℝ)
  have hy0 : 0 ≤ sqNorm y := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h2 : (∑ i, (x i : ℝ) * y i) ^ 2 ≤ (c * a * b) ^ 2 :=
    h.trans ((mul_le_mul hx hy hy0 (by positivity)).trans (le_of_eq (by ring)))
  have h3 := (abs_le_of_sq_le_sq' h2 (by positivity)).2
  have e : sqNorm (x + y) = sqNorm x + sqNorm y + 2 * ∑ i, (x i : ℝ) * y i := by
    simp only [sqNorm, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by simp; ring
  nlinarith

theorem sqNorm_nsmul {ι : Type} [Fintype ι] (p : ℕ) (x : ι → ℤ) :
    sqNorm (p • x) = p ^ 2 * sqNorm x := by
  simp only [sqNorm, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [Pi.smul_apply, nsmul_eq_mul]; push_cast; ring

theorem Coset.norm_tail {B Φ D : Type} [AddCommGroup B] [AddCommGroup Φ] [Fintype D]
    (C : Coset B Φ D) {η s b : ℝ} (hη : 0 < η) (hs : η ≤ s) (he : eps1 η ≤ 1 / 1024)
    (hb : 0 ≤ b) (hsb : s ^ 2 ≤ 2 * b ^ 2) {δ : D → ℝ} (hδ : ∀ i, |δ i| ≤ 1 / 2) (μ : Φ) :
    Pr (C.gauss s δ μ)
        (fun β => C.p ^ 2 * (Fintype.card D * (b + 1 / 2) ^ 2) < sqNorm (C.T' β)) ≤
      ENNReal.ofReal ((13 / 20) ^ Fintype.card D) := by
  obtain ⟨β₀, h⟩ := C.surj μ
  have hs0 := hη.trans_le hs
  have hp : (0 : ℝ) < C.p := by exact_mod_cast C.p_pos
  rw [C.gauss_eq_map hs0 δ h, Pr_map]
  refine (Pr_mono _ fun n _ hn => ?_).trans (coset_norm_tail hη hs he _ δ hδ)
  simp only [← C.T'_shift, div_pow, ← Finset.sum_div]
  rw [lt_div_iff₀' (by positivity)]
  refine lt_of_le_of_lt ?_ hn
  have : s / √2 ≤ b := by
    refine (abs_le_of_sq_le_sq' ?_ hb).2
    rw [div_pow, Real.sq_sqrt (by norm_num)]; linarith
  gcongr

theorem gaussOn_tail {G ι : Type} [AddCommGroup G] [Fintype ι] (coord : G ≃+ (ι → ℤ)) {η s b : ℝ}
    (hη : 0 < η) (hs : η ≤ s) (he : eps1 η ≤ 1 / 1024) (hsb : s ^ 2 ≤ 2 * b ^ 2) :
    Pr (gaussOn coord fun _ => s) (fun x => Fintype.card ι * b ^ 2 < sqNorm (coord x)) ≤
      ENNReal.ofReal ((13 / 20) ^ Fintype.card ι) := by
  refine (Pr_mono _ fun x _ hx => lt_of_le_of_lt ?_ hx).trans (gaussOn_norm_tail coord hη hs he)
  have : (0 : ℝ) ≤ Fintype.card ι := by positivity
  nlinarith

theorem Pr_bind_le_add {α β : Type} (p : PMF α) (f : α → PMF β) (E : β → Prop) (bad : α → Prop)
    {δ ε : ℝ≥0∞} (hb : Pr p bad ≤ δ) (h : ∀ a, ¬ bad a → Pr (f a) E ≤ ε) :
    Pr (p.bind f) E ≤ δ + ε := by
  classical
  rw [Pr_bind]
  calc ∑' a, p a * Pr (f a) E ≤ ∑' a, ((if bad a then p a else 0) + p a * ε) :=
        ENNReal.tsum_le_tsum fun a => by
          by_cases ha : bad a
          · simp only [ha, if_true]
            exact le_add_right (mul_le_of_le_one_right' (Pr_le_one _ _))
          · simp only [ha, if_false, zero_add]; gcongr; exact h a ha
    _ = Pr p bad + ε := by
        rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, p.tsum_coe, one_mul, Pr_eq_tsum]
    _ ≤ δ + ε := by gcongr

variable {P : Params} {ι : Type} [Fintype ι]

theorem nsqq_red_le (a : Vec P ι) :
    (nsqq (fun g i => P.red (a g i)) : ℝ) ≤ sqNorm (coeffs P ι a) := by
  rw [sqNorm_coeffs, nsqq]; push_cast
  refine Finset.sum_le_sum fun g _ => ?_
  exact_mod_cast Finset.sum_le_sum fun i _ => Neg.nsq_lift_cast_le (a g i)

theorem sqNorm_le_of_coeff {a : Vec P ι} {c : ℕ} (h : ∀ g i k, |Neg.coeff (a g i) k| ≤ c) :
    sqNorm (coeffs P ι a) ≤ Fintype.card (Idx P ι) * (c : ℝ) ^ 2 := by
  rw [sqNorm, ← nsmul_eq_mul, ← Finset.card_univ]
  refine Finset.sum_le_card_nsmul _ _ _ fun x _ => ?_
  rw [coeffs_apply, ← sq_abs]
  gcongr
  exact_mod_cast h _ _ _

theorem sqNorm_mulV_le {t : P.Rz} {τ2 : ℝ} (hτ : ∀ ω hω, ‖Neg.emb ω hω t‖ ^ 2 ≤ τ2) (a : Vec P ι) :
    sqNorm (coeffs P ι (mulV P ι t a)) ≤ τ2 * sqNorm (coeffs P ι a) := by
  simp only [sqNorm_coeffs, Finset.mul_sum]
  exact Finset.sum_le_sum fun g _ => nsqV_smul_le hτ (a g)

variable (h : Fin P.e → P.F)

theorem sqNorm_blocks_le {τ2 : ℝ} (hτ : ∀ ω hω, ‖Neg.emb ω hω P.tz‖ ^ 2 ≤ τ2) (x : TagB P) :
    (P.p : ℝ) ^ 2 * sqNorm (coeffs P _ (blocks h x)) ≤ τ2 * sqNorm ((tagged h).T' x) := by
  rw [← sqNorm_nsmul, ← map_nsmul, ← mulV_mulV P tz_mul_tz']
  exact sqNorm_mulV_le hτ _

theorem sqNorm_extra_le (hd : Even P.d) (hh : ∀ b, Neg.nsq (P.short (h b)) ≤ P.Fh2) (x : TagB P) :
    (P.p : ℝ) ^ 2 * sqNorm (coeffs P _ x.2) ≤
      P.e * (1 + P.d / 2 * P.Fh2) * sqNorm ((tagged h).T' x) := by
  have e : P.p • x.2 = (tagT h (mulV P _ (tz' P) (blocks h x))).2 := by
    have := congrArg Prod.snd ((tagged h).T_T' x)
    simpa [tagged, full, -nsmul_eq_mul] using this.symm
  have e2 : (tagged h).T' x = coeffs P _ (mulV P _ (tz' P) (blocks h x)) := rfl
  rw [← sqNorm_nsmul, ← map_nsmul, e, e2]
  generalize mulV P _ (tz' P) (blocks h x) = a
  simp only [sqNorm_coeffs, Finset.mul_sum]
  refine Finset.sum_le_sum fun g _ => nsqV_le_of_emb fun ω hω => ?_
  set H : ℝ := P.d / 2 * P.Fh2
  have hH : ∀ b, ‖Neg.emb ω hω (hz h b)‖ ^ 2 ≤ H := fun b => by
    rw [hz, Params.incl, emb_incl]
    refine (emb_sq_le hd _ _ _).trans ?_
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hh b) (by positivity)
  generalize Neg.emb ω hω = φ at hH
  rw [Fintype.sum_prod_type, mul_assoc, ← nsmul_eq_mul]
  refine (Finset.sum_le_card_nsmul _ _ ((1 + H) * ∑ j, ‖φ (a g j)‖ ^ 2) fun b _ => ?_).trans
    (by simp)
  rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have h1 : ‖φ (a g (0, i))‖ ^ 2 + ‖φ (a g (b.succ, i))‖ ^ 2 ≤ ∑ k, ‖φ (a g (k, i))‖ ^ 2 := by
    rw [Fin.sum_univ_succ]
    gcongr
    exact Finset.single_le_sum (f := fun k : Fin P.e => ‖φ (a g (k.succ, i))‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ b)
  have h2 : ‖φ ((tagT h a).2 g (b, i))‖ ≤
      ‖φ (a g (b.succ, i))‖ + ‖φ (hz h b)‖ * ‖φ (a g (0, i))‖ := by
    change ‖φ (a g (b.succ, i) - hz h b * a g (0, i))‖ ≤ _
    rw [map_sub, map_mul, ← norm_mul]; exact norm_sub_le _ _
  have h3 := hH b
  have h0 : 0 ≤ H := (sq_nonneg _).trans h3
  generalize ‖φ (a g (b.succ, i))‖ = u, ‖φ (hz h b)‖ = c, ‖φ (a g (0, i))‖ = v at *
  calc _ ≤ (u + c * v) ^ 2 := by gcongr
    _ ≤ (1 + c ^ 2) * (v ^ 2 + u ^ 2) := by nlinarith [sq_nonneg (c * u - v)]
    _ ≤ _ := by gcongr

/-- The bound on ‖ξ‖² when the squared coordinates average at most br² for r and e₀, and at most (bβ + 1/2)²
for β. -/
noncomputable abbrev xiMax (P : Params) (br bβ τ : ℝ) : ℝ :=
  P.G * P.n * P.N * (br ^ 2 + (br + P.compErr P.du) ^ 2) +
    ((1 + P.L ^ 2) * τ ^ 2 + P.e * (1 + P.d / 2 * P.Fh2)) *
      (P.G * ((P.e + 1) * P.m) * P.N * (bβ + 1 / 2) ^ 2)

/-- The bound on ‖ŵ‖². -/
noncomputable abbrev whMax (P : Params) (bw τ : ℝ) : ℝ :=
  P.G * P.m * P.N * (bw + τ * P.compErr P.dv) ^ 2

/-- Numeric conditions on the test's bounds. br, bw, bβ bound the widths over √2, and τ bounds
the operator norm of t. -/
structure ShortNum (P : Params) (br bw bβ τ : ℝ) : Prop where
  xi : xiMax P br bβ τ ≤ (P.B : ℝ) ^ 2
  wh : whMax P bw τ ≤ (P.W : ℝ) ^ 2

/-- The two norms of the witness, from the norms of the samples; the rounding errors are taken at
their largest. -/
theorem norms_le {br bw bβ τ : ℝ} (hr0 : 0 ≤ br) (hw0 : 0 ≤ bw)
    (hτ0 : 0 ≤ τ) (hd : Even P.d) (hτ : ∀ ω hω, ‖Neg.emb ω hω P.tz‖ ^ 2 ≤ τ ^ 2)
    (hh : ∀ b, Neg.nsq (P.short (h b)) ≤ P.Fh2) (K : P.FullKey)
    {w : Vec P (Fin P.m)} {x : TagB P} {r e₀ : Vec P (Fin P.n)}
    (hw : sqNorm (coeffs P _ w) ≤ Fintype.card (Idx P (Fin P.m)) * bw ^ 2)
    (hx : sqNorm ((tagged h).T' x) ≤
      (P.p : ℝ) ^ 2 * (Fintype.card (Idx P P.Col) * (bβ + 1 / 2) ^ 2))
    (hr : sqNorm (coeffs P _ r) ≤ Fintype.card (Idx P (Fin P.n)) * br ^ 2)
    (he : sqNorm (coeffs P _ e₀) ≤ Fintype.card (Idx P (Fin P.n)) * br ^ 2) :
    let W := witOf r (blocks h x)
    let ct := encrypt K r e₀ (blocks h x) w
    ((nsqq W.r + nsqq (W.e K ct) + nsqq W.β + nsqq (fun γ i => (P.L : P.Rq) * W.β γ i)
      + nsqq (W.e' h) : ℤ) : ℝ) ≤ xiMax P br bβ τ ∧ (nsqq (W.wh K ct) : ℝ) ≤ whMax P bw τ := by
  intro W ct
  have hp : (0 : ℝ) < (P.p : ℝ) ^ 2 := by have := p_pos (P := P); positivity
  choose εu u1 u2 using fun g a => decompressR_compressR P.du
    ((K.Aᵀ *ᵥ (P.red ∘ r g) + K.U *ᵥ (P.red ∘ blocks h x g) + P.red ∘ e₀ g) a)
  choose εv v1 v2 using fun g i => decompressR_compressR P.dv
    ((K.Bᵀ *ᵥ (P.red ∘ r g) + K.V *ᵥ (P.red ∘ blocks h x g) + P.tinv • (P.red ∘ w g)) i)
  have ht := P.tq_mul_tinv
  have ee : (witOf r (blocks h x)).e K (encrypt K r e₀ (blocks h x) w) =
      fun g a => P.red ((e₀ + εu : Vec P _) g a) := by
    funext g a
    simp only [ClWit.e, witOf, encrypt, Ct.u, Pi.sub_apply, u2]
    simp only [Function.comp_def, Pi.add_apply, map_add]
    ring
  have ew : (witOf r (blocks h x)).wh K (encrypt K r e₀ (blocks h x) w) =
      fun g i => P.red ((w + mulV P _ P.tz εv : Vec P _) g i) := by
    funext g i
    simp only [ClWit.wh, witOf, encrypt, Ct.v, Pi.smul_apply, Pi.sub_apply, v2]
    simp only [Function.comp_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_mul,
      mulV_apply]
    rw [show P.red P.tz = P.tq from rfl]
    linear_combination (P.red (w g i)) * ht
  have ex : (witOf r (blocks h x)).e' h = fun g c => P.red (x.2 g c) := by
    funext g ⟨b, c⟩
    simp only [ClWit.e', witOf, blocks_succ, blocks_zero, map_add, map_mul, hz]
    rw [show P.red P.tz = P.tq from rfl]
    linear_combination (P.red (x.2 g (b, c))) * ht
  have eL : (fun g i => (P.L : P.Rq) * (witOf r (blocks h x)).β g i) =
      fun g i => P.red ((P.L • blocks h x : Vec P _) g i) := by
    funext g i; simp [witOf]
  have n1 := (nsqq_red_le r).trans hr
  have n2 := (nsqq_red_le (e₀ + εu : Vec P _)).trans (show _ ≤ (Fintype.card (Idx P (Fin P.n)) : ℝ) *
      (br + P.compErr P.du) ^ 2 by
    rw [map_add]
    exact sqNorm_add_le (by positivity) hr0 (by positivity) he (sqNorm_le_of_coeff u1))
  have b0 : sqNorm (coeffs P _ (blocks h x)) ≤
      τ ^ 2 * (Fintype.card (Idx P P.Col) * (bβ + 1 / 2) ^ 2) := by
    refine le_of_mul_le_mul_left ((sqNorm_blocks_le h hτ x).trans ?_) hp
    rw [mul_left_comm]; gcongr
  have n3 := (nsqq_red_le (blocks h x)).trans b0
  have n4 := (nsqq_red_le (P.L • blocks h x : Vec P _)).trans (show _ ≤ (P.L : ℝ) ^ 2 *
      (τ ^ 2 * (Fintype.card (Idx P P.Col) * (bβ + 1 / 2) ^ 2)) by
    rw [map_nsmul, sqNorm_nsmul]; exact mul_le_mul_of_nonneg_left b0 (sq_nonneg _))
  have n5 : (nsqq (fun g c => P.red (x.2 g c)) : ℝ) ≤ P.e * (1 + P.d / 2 * P.Fh2) *
      (Fintype.card (Idx P P.Col) * (bβ + 1 / 2) ^ 2) := by
    refine (nsqq_red_le x.2).trans
      (le_of_mul_le_mul_left ((sqNorm_extra_le h hd hh x).trans ?_) hp)
    rw [mul_left_comm ((P.p : ℝ) ^ 2)]; gcongr
  have n6 := (nsqq_red_le (w + mulV P _ P.tz εv : Vec P _)).trans (show _ ≤
      (Fintype.card (Idx P (Fin P.m)) : ℝ) * (bw + τ * P.compErr P.dv) ^ 2 by
    rw [map_add]
    refine sqNorm_add_le (b := τ * P.compErr P.dv) (by positivity) hw0 (by positivity) hw
      ((sqNorm_mulV_le hτ εv).trans ?_)
    have := mul_le_mul_of_nonneg_left (sqNorm_le_of_coeff v1) (sq_nonneg τ)
    linarith)
  simp only [Fintype.card_fin, Fintype.card_prod] at n1 n2 n3 n4 n5 n6
  push_cast at n1 n2 n3 n4 n5 n6
  simp only [W, ct]
  rw [ee, ew, ex, eL, whMax]
  constructor
  · have : (nsqq (fun g i => P.red (r g i)) : ℝ) + nsqq (fun g a => P.red ((e₀ + εu : Vec P _) g a))
        + nsqq (fun g i => P.red (blocks h x g i))
        + nsqq (fun g i => P.red ((P.L • blocks h x : Vec P _) g i))
        + nsqq (fun g c => P.red (x.2 g c)) ≤ xiMax P br bβ τ := by
      rw [xiMax]; linarith
    push_cast
    exact this
  · exact n6.trans (le_of_eq (by ring))

theorem short_of_norms {br bw bβ τ : ℝ} (hn : ShortNum P br bw bβ τ) (hr0 : 0 ≤ br) (hw0 : 0 ≤ bw)
    (hτ0 : 0 ≤ τ) (hd : Even P.d) (hτ : ∀ ω hω, ‖Neg.emb ω hω P.tz‖ ^ 2 ≤ τ ^ 2)
    (hh : ∀ b, Neg.nsq (P.short (h b)) ≤ P.Fh2) (K : P.FullKey)
    {w : Vec P (Fin P.m)} {x : TagB P} {r e₀ : Vec P (Fin P.n)}
    (hw : sqNorm (coeffs P _ w) ≤ Fintype.card (Idx P (Fin P.m)) * bw ^ 2)
    (hx : sqNorm ((tagged h).T' x) ≤
      (P.p : ℝ) ^ 2 * (Fintype.card (Idx P P.Col) * (bβ + 1 / 2) ^ 2))
    (hr : sqNorm (coeffs P _ r) ≤ Fintype.card (Idx P (Fin P.n)) * br ^ 2)
    (he : sqNorm (coeffs P _ e₀) ≤ Fintype.card (Idx P (Fin P.n)) * br ^ 2) :
    (witOf r (blocks h x)).Short K h (encrypt K r e₀ (blocks h x) w) := by
  obtain ⟨a, b⟩ := norms_le h hr0 hw0 hτ0 hd hτ hh K hw hx hr he
  exact ⟨by exact_mod_cast a.trans hn.xi, by exact_mod_cast b.trans hn.wh⟩

/-- The four Gaussian norm tails, for w, β, r and e₀. -/
noncomputable def shortTail (P : Params) : ℝ≥0∞ :=
  ENNReal.ofReal ((13 / 20) ^ (P.G * (P.m * P.N))) +
    (ENNReal.ofReal ((13 / 20) ^ (P.G * ((P.e + 1) * P.m * P.N))) +
      (ENNReal.ofReal ((13 / 20) ^ (P.G * (P.n * P.N))) +
        ENNReal.ofReal ((13 / 20) ^ (P.G * (P.n * P.N)))))

theorem shortTail_le (hm : 208 ≤ P.G * (P.m * P.N)) (hn : 208 ≤ P.G * (P.n * P.N)) :
    shortTail P ≤ ENNReal.ofReal ((1 / 2) ^ 126) := by
  have h2 : 208 ≤ P.G * ((P.e + 1) * P.m * P.N) := hm.trans (by
    gcongr; exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  refine (add_le_add (ofReal_tail_le hm) (add_le_add (ofReal_tail_le h2)
    (add_le_add (ofReal_tail_le hn) (ofReal_tail_le hn)))).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_add, ← ENNReal.ofReal_add, ← ENNReal.ofReal_add] <;> norm_num

/-- The norm test of Blind fails with probability at most the samplers' errors plus four
Gaussian tails, whatever the public key. -/
theorem shortWhp {S : Suite} {sβ sr sw η br bw bβ τ : ℝ} {ctr} {εw εβ εr : ℝ≥0∞}
    (hS : Samplers S sβ sr sw ctr εw εβ εr) (hctr : ∀ δ ∈ ctr.support, ∀ i, |δ i| ≤ 1 / 2)
    (hη : 0 < η) (he : eps1 η ≤ 1 / 1024) (h1 : η ≤ sβ) (h2 : η ≤ sr) (h3 : η ≤ sw)
    (hbβ : 0 ≤ bβ) (hbr : 0 ≤ br) (hbw : 0 ≤ bw) (hτ0 : 0 ≤ τ)
    (hsβ : sβ ^ 2 ≤ 2 * bβ ^ 2) (hsr : sr ^ 2 ≤ 2 * br ^ 2) (hsw : sw ^ 2 ≤ 2 * bw ^ 2)
    (hd : Even S.P.d) (hτ : ∀ ω hω, ‖Neg.emb ω hω S.P.tz‖ ^ 2 ≤ τ ^ 2)
    (hn : ShortNum S.P br bw bβ τ) :
    S.ShortWhp (shortTail S.P + (εw + (εβ + (εr + εr)))) := by
  intro K h xs hh
  refine ((encCoins_close hS (hη.trans_le h1) h xs) _).1.trans (add_le_add ?_ le_rfl)
  have tw := gaussOn_tail (coeffs S.P (Fin S.P.m)) hη h3 he hsw
  have tr := gaussOn_tail (coeffs S.P (Fin S.P.n)) hη h2 he hsr
  have cw : Fintype.card (Idx S.P (Fin S.P.m)) = S.P.G * (S.P.m * S.P.N) := by simp
  have cr : Fintype.card (Idx S.P (Fin S.P.n)) = S.P.G * (S.P.n * S.P.N) := by simp
  have cβ : Fintype.card (Idx S.P S.P.Col) = S.P.G * ((S.P.e + 1) * S.P.m * S.P.N) := by simp
  rw [shortTail, ← cw, ← cr, ← cβ, idealCoins]
  refine Pr_bind_le_add _ _ _ _ tw fun w hw => ?_
  split_ifs
  · simp
  refine Pr_bind_le _ _ _ fun δ hδ => ?_
  refine Pr_bind_le_add _ _ _ _ ((tagged h).norm_tail hη h1 he hbβ hsβ (hctr δ hδ) _)
    fun x hx => ?_
  refine Pr_bind_le_add _ _ _ _ tr fun r hr => ?_
  refine (Pr_bind_le_add (ε := 0) _ _ _ _ tr fun e₀ he₀ => ?_).trans (le_of_eq (add_zero _))
  rw [Pr_map, ← Pr_false S.Dmask]
  refine Pr_mono _ fun m _ => ?_
  rintro ⟨c, hc, hs⟩
  obtain rfl := Option.some.inj hc
  exact hs (short_of_norms h hn hbr hbw hτ0 hd hτ hh K (not_lt.1 hw) (not_lt.1 hx) (not_lt.1 hr)
    (not_lt.1 he₀))

end Sylvanite.Privacy
