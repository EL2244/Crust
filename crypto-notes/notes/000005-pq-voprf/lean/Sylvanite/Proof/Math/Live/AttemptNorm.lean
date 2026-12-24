import Sylvanite.Proof.Math.Live.AttemptDefs
import Sylvanite.Proof.Math.Privacy.Concrete
/-! The norms of the secrets of a Blind attempt, under every key. -/
open ENNReal Matrix
namespace Sylvanite.Live
open Params Privacy

/-- Knobs of one Chernoff bound: `b² ≥ x s²`, `θ = 1 - ρ²`, a bound `g / 2^40` on the factor per
coordinate, and the result `e / 10^6`. -/
structure TailKnob where
  (b x ρ : ℚ)
  (g e : ℕ)

namespace TailKnob
variable (k : TailKnob)

/-- A lower bound on `exp (π θ x)`. -/
def expLow : ℚ :=
  let a := 3141592 / 10 ^ 6 * (1 - k.ρ ^ 2) * k.x
  1 + a + a ^ 2 / 2 + a ^ 3 / 6 + a ^ 4 / 24 + a ^ 5 / 120 + a ^ 6 / 720

/-- The check for `n` coordinates of squared width at most `s2`. -/
def ok (n : ℕ) (s2 : ℚ) : Bool :=
  decide (0 ≤ k.b ∧ 0 ≤ k.x ∧ 0 < k.ρ ∧ k.ρ ≤ 1 ∧ k.x * s2 ≤ k.b ^ 2) &&
  decide ((1 + 1 / 2 ^ 56) * 2 ^ 40 ≤ k.g * (k.ρ * k.expLow)) &&
  decide (k.g ^ n * 10 ^ 6 ≤ k.e * 2 ^ (40 * n))

theorem eps_four : eps1 4 ≤ 1 / 2 ^ 58 :=
  (eps1_le_two_pow (by norm_num) (k := 60) (by norm_num) (by norm_num)).trans (by norm_num)

variable {k}

theorem tail {ι : Type} [Fintype ι] {s2 : ℚ} (h : k.ok (Fintype.card ι) s2 = true) {s : ℝ}
    (h4 : 4 ≤ s) (hs : s ^ 2 ≤ s2) (c : ι → ℝ) :
    Pr (dGaussVec (fun _ => s) c)
      (fun x => Fintype.card ι * (k.b : ℝ) ^ 2 < ∑ i, (x i - c i) ^ 2) ≤ k.e / 10 ^ 6 := by
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨-, hx, hρ, hρ1, hb⟩, hg⟩, he⟩ := h
  replace hx : (0 : ℝ) ≤ k.x := by exact_mod_cast hx
  replace hρ : (0 : ℝ) < k.ρ := by exact_mod_cast hρ
  replace hρ1 : (k.ρ : ℝ) ≤ 1 := by exact_mod_cast hρ1
  replace hb : (k.x : ℝ) * s2 ≤ k.b ^ 2 := by exact_mod_cast hb
  replace hg := (Rat.cast_le (K := ℝ)).2 hg
  replace he : (k.g : ℝ) ^ Fintype.card ι * 10 ^ 6 ≤ k.e * 2 ^ (40 * Fintype.card ι) := by
    exact_mod_cast he
  set n := Fintype.card ι
  have hθ : (0 : ℝ) ≤ 1 - k.ρ ^ 2 := by nlinarith
  have e0 := eps1_nonneg 4
  have e1 := eps_four
  have hs0 : 0 < s := by linarith
  refine (Pr_mono _ fun x _ hx' => ?_).trans ((dGaussVec_norm_tail (η := 4) (s := fun _ => s)
    (by norm_num) (fun _ => h4) (by linarith [show (1 : ℝ) / 2 ^ 58 < 1 by norm_num]) hθ
    (by nlinarith) c (n * k.x)).trans ?_)
  · rw [← Finset.sum_div, lt_div_iff₀ (by positivity)]
    refine lt_of_le_of_lt ?_ hx'
    rw [mul_assoc]; gcongr
    exact (mul_le_mul_of_nonneg_left hs hx).trans hb
  · set a : ℝ := 3141592 / 10 ^ 6 * (1 - k.ρ ^ 2) * k.x with ha
    have a0 : 0 ≤ a := by positivity
    have hl : ((k.expLow : ℚ) : ℝ) ≤ Real.exp (Real.pi * (1 - k.ρ ^ 2) * k.x) := by
      have h1 := Real.sum_le_exp_of_nonneg a0 7
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h1
      have h2 : a ≤ Real.pi * (1 - k.ρ ^ 2) * k.x := by
        rw [ha]; gcongr; linarith [Real.pi_gt_d6]
      refine le_trans (le_of_eq ?_) (h1.trans (Real.exp_le_exp.2 h2))
      simp only [expLow]; push_cast; rw [← ha]; norm_num
    have l0 : (0 : ℝ) < (k.expLow : ℚ) := by
      simp only [expLow]; push_cast; rw [← ha]; positivity
    have hf : (1 + eps1 4) / ((1 - eps1 4) * √(1 - (1 - (k.ρ : ℝ) ^ 2))) *
        Real.exp (-(Real.pi * (1 - k.ρ ^ 2) * k.x)) ≤ k.g / 2 ^ 40 := by
      have p1 : 0 < 1 - eps1 4 := by linarith [show (1 : ℝ) / 2 ^ 58 < 1 by norm_num]
      rw [show (1 : ℝ) - (1 - k.ρ ^ 2) = k.ρ ^ 2 by ring, Real.sqrt_sq hρ.le, Real.exp_neg, ← div_eq_mul_inv, div_div,
        div_le_div_iff₀ (by positivity) (by positivity)]
      push_cast at hg
      have p2 : 1 + eps1 4 ≤ (1 + 1 / 2 ^ 56) * (1 - eps1 4) := by nlinarith
      calc _ ≤ (1 + 1 / 2 ^ 56) * (1 - eps1 4) * 2 ^ 40 := by gcongr
        _ = (1 + 1 / 2 ^ 56) * 2 ^ 40 * (1 - eps1 4) := by ring
        _ ≤ k.g * (k.ρ * (k.expLow : ℚ)) * (1 - eps1 4) := by gcongr
        _ ≤ k.g * (k.ρ * Real.exp (Real.pi * (1 - k.ρ ^ 2) * k.x)) * (1 - eps1 4) := by gcongr
        _ = _ := by ring
    have e : Real.exp (-Real.pi * (1 - k.ρ ^ 2) * (n * k.x)) =
        Real.exp (-(Real.pi * (1 - k.ρ ^ 2) * k.x)) ^ n := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    rw [e, ← mul_pow]
    have p1 : 0 < 1 - eps1 4 := by linarith [show (1 : ℝ) / 2 ^ 58 < 1 by norm_num]
    calc _ ≤ ENNReal.ofReal ((k.e : ℝ) / 10 ^ 6) := by
          refine ENNReal.ofReal_le_ofReal ((pow_le_pow_left₀ (by positivity) hf n).trans ?_)
          rw [div_pow, ← pow_mul, div_le_div_iff₀ (by positivity) (by positivity)]
          exact he
      _ = _ := by rw [ENNReal.ofReal_div_of_pos (by positivity)]; simp

theorem b_nonneg {n s2} (h : k.ok n s2 = true) : (0 : ℝ) ≤ k.b := by
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at h
  exact_mod_cast h.1.1.1

theorem gaussOn {G ι : Type} [AddCommGroup G] [Fintype ι] (coord : G ≃+ (ι → ℤ)) {s2 : ℚ}
    (h : k.ok (Fintype.card ι) s2 = true) {s : ℝ} (h4 : 4 ≤ s) (hs : s ^ 2 ≤ s2) :
    Pr (gaussOn coord fun _ => s)
      (fun x => Fintype.card ι * (k.b : ℝ) ^ 2 < sqNorm (coord x)) ≤ k.e / 10 ^ 6 := by
  rw [Privacy.gaussOn, Pr_map]
  simpa [sqNorm] using tail h h4 hs 0

theorem coset {B Φ D : Type} [AddCommGroup B] [AddCommGroup Φ] [Fintype D] (C : Coset B Φ D)
    {s2 : ℚ} (h : k.ok (Fintype.card D) s2 = true) {s : ℝ} (h4 : 4 ≤ s) (hs : s ^ 2 ≤ s2)
    {δ : D → ℝ} (hδ : ∀ i, |δ i| ≤ 1 / 2) (μ : Φ) :
    Pr (C.gauss s δ μ) (fun β =>
      C.p ^ 2 * (Fintype.card D * ((k.b : ℝ) + 1 / 2) ^ 2) < sqNorm (C.T' β)) ≤ k.e / 10 ^ 6 := by
  obtain ⟨β₀, hβ⟩ := C.surj μ
  have hp : (0 : ℝ) < C.p := by exact_mod_cast C.p_pos
  have hb := b_nonneg h
  rw [C.gauss_eq_map (by linarith) δ hβ, Pr_map]
  refine (Pr_mono _ fun n _ hn => ?_).trans (tail h h4 hs _)
  by_contra hc
  refine absurd hn (not_lt.2 ?_)
  set u : D → ℝ := fun i => n i - (δ i - (C.T' β₀ i : ℝ) / C.p)
  have e : sqNorm (C.T' (C.T n + β₀)) = C.p ^ 2 * ∑ i, (u i + δ i) ^ 2 := by
    rw [sqNorm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := C.T'_shift n β₀ i
    rw [div_eq_iff hp.ne'] at this
    rw [this]; simp only [u]; ring
  rw [e]; gcongr
  have h1 : ∑ i, u i ^ 2 ≤ Fintype.card D * (k.b : ℝ) ^ 2 := not_lt.1 hc
  have h2 : ∑ i, δ i ^ 2 ≤ Fintype.card D * (1 / 2 : ℝ) ^ 2 := by
    rw [← nsmul_eq_mul, ← Finset.card_univ]
    exact Finset.sum_le_card_nsmul _ _ _ fun i _ => by
      rw [← sq_abs]; gcongr; exact hδ i
  have h3 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u δ
  have h4 : (∑ i, u i * δ i) ^ 2 ≤ (Fintype.card D * k.b * (1 / 2) : ℝ) ^ 2 :=
    h3.trans ((mul_le_mul h1 h2 (by positivity) (by positivity)).trans (le_of_eq (by ring)))
  have h5 := (abs_le_of_sq_le_sq' h4 (by positivity)).2
  have e2 : ∑ i, (u i + δ i) ^ 2 = ∑ i, u i ^ 2 + ∑ i, δ i ^ 2 + 2 * ∑ i, u i * δ i := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  nlinarith

end TailKnob

/-- An event that is unlikely over coordinate `i` alone, whatever the others are. -/
theorem pr_piPMF_le {ι : Type} [Fintype ι] [DecidableEq ι] {α : Type} (p : ι → PMF α) (i : ι)
    {E : (ι → α) → Prop} {ε : ℝ≥0∞} (h : ∀ x, Pr (p i) (fun a => E (Function.update x i a)) ≤ ε) :
    Pr (piPMF p) E ≤ ε := by
  classical
  have e : piPMF p = (piPMF p).bind fun x => (p i).map (Function.update x i) := by
    have h1 := piPMF_bind p fun j a => if j = i then p j else PMF.pure a
    have h2 : (fun j => (p j).bind fun a => if j = i then p j else PMF.pure a) = p := by
      funext j; split_ifs <;> simp
    rw [h2] at h1
    conv_lhs => rw [← h1]
    congr 1; funext x; ext y
    rw [piPMF_apply, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), if_pos rfl, PMF.map_apply,
      tsum_eq_single (y i)]
    swap
    · exact fun a ha => if_neg fun e => ha (by rw [e, Function.update_self])
    split_ifs with hy
    · rw [Finset.prod_eq_one, mul_one]
      intro j hj
      have hj := (Finset.mem_erase.1 hj).1
      rw [if_neg hj, hy, Function.update_of_ne hj]; simp
    · obtain ⟨j, hj⟩ := Function.ne_iff.1 hy
      have hji : j ≠ i := by rintro rfl; simp at hj
      rw [Function.update_of_ne hji] at hj
      rw [Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hji, Finset.mem_univ j⟩), mul_zero]
      simp [hji, hj]
  rw [e]
  exact Pr_bind_le _ _ _ fun x _ => by rw [Pr_map]; exact h x

theorem dGauss_le {s : ℝ} (h4 : 4 ≤ s) (a : ℤ) : dGauss s 0 a ≤ ENNReal.ofReal (2 / s) := by
  have e1 := TailKnob.eps_four
  rw [dGauss_apply (by linarith)]
  calc _ ≤ 1 * (ENNReal.ofReal (s * (1 - eps1 4)))⁻¹ := by
        gcongr
        · rw [← rho_zero]; exact rho_anti (by positivity)
        · exact (tsum_rho_one_dim (by norm_num) h4 _).1
    _ ≤ _ := by
        have p : 1 / 2 ≤ 1 - eps1 4 := by linarith [show (1 : ℝ) / 2 ^ 58 < 1 / 2 by norm_num]
        rw [one_mul, ← ENNReal.ofReal_inv_of_pos (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith

/-- A slot is zero, with all coefficients small, with probability at most `2 / s`: it vanishes for at most one
small value of its first coefficient. -/
theorem pr_slot_zero {P : Params} {s : ℝ} (h4 : 4 ≤ s) (j : P.Slot) :
    Pr (gaussOn (coeffs P (Fin P.m)) fun _ => s)
      (fun w => P.slots w j = 0 ∧ ∀ x, 2 * |coeffs P _ w x| < P.p) ≤ ENNReal.ofReal (2 / s) := by
  classical
  let i : Idx P (Fin P.m) :=
    ((P.slotPos j).1.1, (P.slotPos j).1.2, Neg.pos P.hN (P.slotPos j).2 0)
  rw [gaussOn, Pr_map, dGaussVec_eq_piPMF fun _ => by linarith]
  refine pr_piPMF_le _ i fun x => ?_
  have key (a : ℤ) : P.slots ((coeffs P _).symm (Function.update x i a)) j =
      a + ∑ k ∈ Finset.univ.erase 0,
        (x (i.1, i.2.1, Neg.pos P.hN (P.slotPos j).2 k) : P.F) * P.y0 ^ (k : ℕ) := by
    rw [Params.slots, Params.pi, Neg.evalAt_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ 0)]
    have e (k) : Neg.coeff (Neg.slot P.hN ((coeffs P _).symm (Function.update x i a)
        (P.slotPos j).1.1 (P.slotPos j).1.2) (P.slotPos j).2) k =
        Function.update x i a (i.1, i.2.1, Neg.pos P.hN (P.slotPos j).2 k) := by
      rw [Neg.coeff_slot]
      generalize Function.update x i a = y
      conv_rhs => rw [← (coeffs P (Fin P.m)).apply_symm_apply y, coeffs_apply]
    simp only [e]
    congr 1
    · simp [i]
    · refine Finset.sum_congr rfl fun k hk => ?_
      rw [Function.update_of_ne]; · simp
      intro h
      have := (Neg.posEquiv P.hN).injective (a₁ := (_, k)) (a₂ := (_, 0)) (congrArg (·.2.2) h)
      exact (Finset.mem_erase.1 hk).1 (congrArg Prod.snd this)
  by_cases hE : ∃ a₀ : ℤ, P.slots ((coeffs P _).symm (Function.update x i a₀)) j = 0 ∧
      2 * |a₀| < P.p
  · obtain ⟨a₀, h0, h1⟩ := hE
    refine (Pr_mono _ (F := (· = a₀)) fun a _ ha => ?_).trans
      ((Pr_eq_apply _ _).trans_le (dGauss_le h4 _))
    have h2 := ha.2 i
    rw [AddEquiv.apply_symm_apply, Function.update_self] at h2
    have h3 : ((a₀ : ℤ) : P.F) = a := by
      have := ha.1.trans h0.symm
      rw [key, key] at this
      exact (add_right_cancel this).symm
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h3
    have := Int.eq_zero_of_abs_lt_dvd h3 (by
      have := abs_sub a a₀; omega)
    omega
  · refine (Pr_mono _ (F := fun _ => False) fun a _ ha => hE ⟨a, ha.1, ?_⟩).trans
      ((Pr_false _).trans_le zero_le)
    simpa using ha.2 i

/-- Tail knobs: `r` serves the secret `r` and the encryption noise, which has the same width, `w` and `β` the
secrets of those names. Further `τ ≥ |t(ω)|` and `sw ≤ s_w`; the field `e₀`, in units of `10^-6`, bounds the
chance that some `γ_j` is zero. -/
structure NormKnobs where
  (r w β : TailKnob)
  τ : ℚ
  (sw e₀ : ℕ)

/-- The total error, in units of `10^-6`. -/
def NormKnobs.e (k : NormKnobs) : ℕ := k.w.e + k.e₀ + (k.β.e + (k.r.e + k.r.e))

/-- The check, for the privacy constants `c`, rounding errors `eu`, `ev` and `ns` slots. -/
def normCheck (c : Privacy.Consts) (N d n m G e L Fh2 eu ev p ns : ℕ) (k : NormKnobs)
    (X₀ X₁ : ℕ) : Bool :=
  k.r.ok (G * (n * N)) (214310 / 100 * c.Wr) && k.w.ok (G * (m * N)) (214310 / 100 * c.Ww) &&
  k.β.ok (G * ((e + 1) * m * N)) (214310 / 100 * c.Wβ / 4 ^ c.κ) &&
  decide (16 * 4 ^ c.κ ≤ 2143 * c.Wβ ∧ 1 ≤ c.Wr ∧ 4 ≤ k.sw ∧ k.sw ^ 2 ≤ 2143 * c.Ww ∧
    ns * 2 * 10 ^ 6 ≤ k.e₀ * k.sw) &&
  decide (0 ≤ k.τ ∧ c.τ ≤ k.τ ^ 2 ∧ 4 * (G * (m * N) * k.w.b ^ 2) < p ^ 2) &&
  decide (G * n * N * (k.r.b ^ 2 + (k.r.b + eu) ^ 2) + ((1 + L ^ 2) * k.τ ^ 2 +
    e * (1 + d / 2 * Fh2)) * (G * ((e + 1) * m) * N * (k.β.b + 1 / 2) ^ 2) ≤ X₀) &&
  decide (G * m * N * (k.w.b + k.τ * ev) ^ 2 ≤ X₁)

/-- `normCheck` on the numbers of `P`. -/
abbrev NormFits (c : Privacy.Consts) (P : Params) (k : NormKnobs) (X₀ X₁ : ℕ) : Prop :=
  normCheck c P.N P.d P.n P.m P.G P.e P.L P.Fh2 (P.compErr P.du) (P.compErr P.dv) P.p
    (P.nMain + P.nChk) k X₀ X₁ = true

theorem normsWhp_of_fits {S : Suite} {c : Privacy.Consts} (hc : c.Fits S.P)
    {sβ sr sw sy sy' : ℝ} (hW : c.Widths sβ sr sw sy sy') {ctr} {εw εβ εr : ℝ≥0∞}
    (hS : Samplers S sβ sr sw ctr εw εβ εr) (hctr : ∀ δ ∈ ctr.support, ∀ i, |δ i| ≤ 1 / 2)
    {k : NormKnobs} {X₀ X₁ : ℕ} (hk : NormFits c S.P k X₀ X₁) :
    NormsWhp S X₀ X₁ (k.e / 10 ^ 6 + (εw + (εβ + (εr + εr)))) := by
  have hd : S.P.d % 2 = 0 := by
    have h := hc.ok
    simp only [Consts.ok, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1.1.1.1.1.1.1.1.1.1.1.1
  simp only [NormFits, normCheck, Bool.and_eq_true, decide_eq_true_eq] at hk
  obtain ⟨⟨⟨⟨⟨⟨kr, kw⟩, kβ⟩, n1, n2, n3, n4, n5⟩, t0, t1, t2⟩, x0⟩, x1⟩ := hk
  obtain ⟨q1, q2, q3, -, -⟩ := hW.pos
  have cw : Fintype.card (Idx S.P (Fin S.P.m)) = S.P.G * (S.P.m * S.P.N) := by simp
  have cr : Fintype.card (Idx S.P (Fin S.P.n)) = S.P.G * (S.P.n * S.P.N) := by simp
  have cβ : Fintype.card (Idx S.P S.P.Col) = S.P.G * ((S.P.e + 1) * S.P.m * S.P.N) := by simp
  rw [← cr] at kr; rw [← cw] at kw; rw [← cβ] at kβ
  replace n1 : (16 : ℝ) * 4 ^ c.κ ≤ 2143 * c.Wβ := by exact_mod_cast n1
  replace n2 : (1 : ℝ) ≤ c.Wr := by exact_mod_cast n2
  replace n3 : (4 : ℝ) ≤ k.sw := by exact_mod_cast n3
  replace n4 : (k.sw : ℝ) ^ 2 ≤ 2143 * c.Ww := by exact_mod_cast n4
  replace n5 : ((S.P.nMain + S.P.nChk : ℕ) : ℝ) * 2 * 10 ^ 6 ≤ k.e₀ * k.sw := by exact_mod_cast n5
  replace t0 : (0 : ℝ) ≤ k.τ := by exact_mod_cast t0
  replace t1 := (Rat.cast_le (K := ℝ)).2 t1
  replace t2 := (Rat.cast_lt (K := ℝ)).2 t2
  replace x0 := (Rat.cast_le (K := ℝ)).2 x0
  replace x1 := (Rat.cast_le (K := ℝ)).2 x1
  simp only [Consts.τ] at t1
  push_cast at t1 t2 x0 x1
  have k0 : (0 : ℝ) < 4 ^ c.κ := by positivity
  have w0 : (0 : ℝ) ≤ c.Wβ := by positivity
  have w1 : (0 : ℝ) ≤ c.Ww := by positivity
  have a1 : 4 ≤ sβ := le_of_sq_le_sq (le_of_mul_le_mul_left (by linarith [hW.β]) k0) q1.le
  have a2 : 4 ≤ sr := le_of_sq_le_sq (by linarith [hW.r]) q2.le
  have a3 : (k.sw : ℝ) ≤ sw := le_of_sq_le_sq (by linarith [hW.w]) q3.le
  have tr := TailKnob.gaussOn (coeffs S.P (Fin S.P.n)) kr a2 (by push_cast; exact hW.r_le)
  have tw := TailKnob.gaussOn (coeffs S.P (Fin S.P.m)) kw (n3.trans a3) (by push_cast; exact hW.w_le)
  have tz : Pr (gaussOn (coeffs S.P (Fin S.P.m)) fun _ => sw) (fun w => ∃ j,
      S.P.slots w j = 0 ∧ ∀ x, 2 * |coeffs S.P _ w x| < S.P.p) ≤ k.e₀ / 10 ^ 6 := by
    refine (Pr_exists_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun j _ =>
      pr_slot_zero (n3.trans a3) j).trans ?_)
    rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (by positivity)]
    calc _ ≤ ENNReal.ofReal ((k.e₀ : ℝ) / 10 ^ 6) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [← mul_div_assoc, div_le_div_iff₀ q3 (by positivity)]
          exact n5.trans (by gcongr)
      _ = _ := by rw [ENNReal.ofReal_div_of_pos (by positivity)]; simp
  intro K h xs hh
  refine ((encCoins_close hS q1 h xs) _).1.trans (add_le_add ?_ le_rfl)
  rw [idealCoins, NormKnobs.e]
  simp only [Nat.cast_add, ENNReal.add_div]
  refine Pr_bind_le_add _ _ _ _ ((Pr_or _ _ _).trans (add_le_add tw tz)) fun w hw => ?_
  obtain ⟨hw, hz⟩ := not_or.1 hw
  rw [not_lt] at hw
  rw [if_neg]
  swap
  · rintro ⟨j, hj⟩
    refine hz ⟨j, hj, fun x => ?_⟩
    have h1 : ((coeffs S.P _ w x : ℤ) : ℝ) ^ 2 ≤ sqNorm (coeffs S.P _ w) :=
      Finset.single_le_sum (f := fun i => ((coeffs S.P _ w i : ℤ) : ℝ) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ x)
    rw [cw] at hw; push_cast at hw
    have h2 : (2 * |((coeffs S.P _ w x : ℤ) : ℝ)|) ^ 2 < (S.P.p : ℝ) ^ 2 := by
      rw [mul_pow, sq_abs]; linarith
    exact_mod_cast lt_of_pow_lt_pow_left₀ 2 (by positivity) h2
  refine Pr_bind_le _ _ _ fun δ hδ => ?_
  refine Pr_bind_le_add _ _ _ _ (TailKnob.coset (tagged h) kβ a1
    (by push_cast; rw [le_div_iff₀' k0]; exact hW.β_le) (hctr δ hδ) _) fun x hx => ?_
  refine Pr_bind_le_add _ _ _ _ tr fun r hr => ?_
  refine (Pr_bind_le_add (ε := 0) _ _ _ _ tr fun e₀ he₀ => ?_).trans (le_of_eq (add_zero _))
  rw [Pr_map, ← Pr_false S.Dmask]
  refine Pr_mono _ fun m _ hm => hm _ rfl ?_
  obtain ⟨a, b⟩ := norms_le h (TailKnob.b_nonneg kr) (TailKnob.b_nonneg kw) t0 (Nat.even_iff.2 hd)
    (fun ω hω => (hc.τ ω hω).trans t1) hh K hw (not_lt.1 hx) (not_lt.1 hr) (not_lt.1 he₀)
  exact ⟨by exact_mod_cast a.trans x0, by exact_mod_cast b.trans x1⟩

/-- **Norms of a Blind attempt**, for the samplers of the specification and every key. -/
theorem normsWhp_concrete {P : Params} {C : Sylvanite.Consts P} {pc : Privacy.Consts}
    (hF : pc.Fits P) (hM : Matches C pc) (N : Proofs P C.hashes) {k : NormKnobs} {X₀ X₁ : ℕ}
    (hk : NormFits pc P k X₀ X₁) :
    NormsWhp (C.suite N) X₀ X₁ (k.e / 10 ^ 6 + encUnits C / 2 ^ 116) := by
  have := normsWhp_of_fits (S := C.suite N) hF hM.widths (Sylvanite.Consts.samplers N hM.blind)
    (P.ctr_support _) hk
  simpa only [encUnits, Nat.cast_add, Nat.cast_mul, ENNReal.add_div] using this

end Sylvanite.Live
