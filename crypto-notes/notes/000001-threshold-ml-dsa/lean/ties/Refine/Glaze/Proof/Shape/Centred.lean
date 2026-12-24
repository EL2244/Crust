import Refine.Glaze.Proof.Shape
import Refine.Glaze.Proof.Errors
import Refine.Glaze.Proof.Pins
import Refine.Glaze.Proof.Wide
import Glaze.Game.Proof.Fixed.CentreKey
/-! # The centres at all rows -/
noncomputable section
namespace Refine.Glaze.Play
open Aeneas Aeneas.Std Aeneas.Std.WP Rust glaze Classical Matrix Finset
open Fips204 (R)
open Mldsa (par)
open _root_.Glaze (Elt times value Checked)
open _root_.Glaze.Proof _root_.Pingo.Scores.Fixed
open Nonce (Rest KeyIn real exactW centres restOf)
open Errors (held ideal From Exact len_head)

/-- The widths of a row: T, N, the signers and the three deviations. -/
def Narrow (t n s d₁ d₂ d₀ : ℤ) : Prop := d₂ ^ 2 ≤ d₁ ^ 2 ∧ d₀ ^ 2 ≤ d₁ ^ 2 ∧
  (n - t ≤ 2 ∧ d₁ ^ 2 ≤ 53670 ^ 2 * s ∨ n - t ≤ 6 ∧ d₁ ^ 2 ≤ 51430 ^ 2 * s ∨ n - t ≤ 8 ∧ d₁ ^ 2 ≤ 40000 ^ 2 * s)
instance (t n s a b c) : Decidable (Narrow t n s a b c) := by unfold Narrow; infer_instance
theorem narrow {r : params.Row} (h : IsRow r ∨ IsListed r) :
    Narrow r.t.val r.n.val r.signers.val r.dev1.val r.dev2.val r.dev0.val := by
  rcases h with h | ⟨a, e, m⟩
  · rw [(rows_plain h).2.2.2]
    have one {N} {x : Result (Std.Array params.Row N)} {a L} (t : x ⦃ a => a.val.map printed = L ⦄) (e : x = .ok a) (m : r ∈ a.val)
        (hL : ∀ c ∈ L, Narrow c.2.2.2[0]! c.2.2.2[1]! c.2.2.2[2]! c.2.2.2[3]! c.2.2.2[4]! 0) :
        Narrow r.t.val r.n.val r.signers.val r.dev1.val r.dev2.val 0 := by
      rw [e, spec_ok] at t
      exact hL _ (t ▸ List.mem_map_of_mem m)
    rcases h with ⟨a, e, m⟩ | ⟨a, e, m⟩ | ⟨a, e, m⟩
    · exact one tabled.1 e m (by decide +kernel)
    · exact one tabled.2.1 e m (by decide +kernel)
    · exact one tabled.2.2 e m (by decide +kernel)
  · have t := Wide.tabled
    rw [Wide.Tabled, e, spec_ok] at t
    have : ∀ c ∈ a.val.map Wide.shown, Narrow c.2[1]! c.2[2]! c.2[3]! c.2[5]! c.2[6]! c.2[7]! := by rw [t]; decide +kernel
    exact this _ (List.mem_map_of_mem m)

theorem close_of {m : ℕ} {t : Rest} {M : Checked m} {τ A D₀ : ℝ} {φ : Elt} (s1 : 1 ≤ t.scale) (hr : M.InRange) (hp : M.Passes τ A D₀)
    (near : Newton M t) (hφ : ∀ j, let x := (value M.kappa j).re; value φ j = ((x ^ 2 * (1 + √(1 - M.load j / x ^ 2)))⁻¹ : ℝ)) :
    Errors.Close t M φ (75100 / 2 ^ 81) := fun j => by
  have s1 : (1 : ℝ) ≤ t.scale := by exact_mod_cast s1
  have ew (w : R) : real w (2 ^ 96 / t.scale) = fun e => (t.scale * (w[e] : ℤ) / 2 ^ 96 : ℝ) := funext fun e => by rw [real]; field_simp
  obtain ⟨n1, -, n2⟩ := near j
  have eφ := hφ j
  have re : value M.kappa j = (value M.kappa j).re := (Complex.conj_eq_iff_re.1 (conj_value hp.1 j)).symm
  have kp : 0 < (value M.kappa j).re := lt_of_lt_of_le (by positivity) (hp.2.1 j)
  have l1 : M.load j ≤ (value M.kappa j).re ^ 2 :=
    ((div_le_iff₀ (sub_pos.2 hr.2.2.1)).1 (hp.2.2.1 j)).trans (mul_le_of_le_one_right (sq_nonneg _) (sub_le_self _ hr.2.1))
  dsimp only at n1 n2 eφ
  refine ⟨?_, ?_⟩
  · rw [ew, re, mul_comm]
    exact n1.trans (by norm_num)
  · generalize (value M.kappa j).re = x at *
    have s := Real.sq_sqrt (sub_nonneg.2 ((div_le_one (pow_pos kp 2)).2 l1))
    have s0 := Real.sqrt_nonneg (1 - M.load j / x ^ 2)
    generalize √(1 - M.load j / x ^ 2) = u at *
    have m0 : 0 < x ^ 2 * (1 + u) := by positivity
    refine le_trans (le_of_eq ?_) (n2.trans_eq (by norm_num))
    rw [show (1 : ℂ) = (x ^ 2 * (1 + u) : ℝ) * value φ j by rw [eφ, ← Complex.ofReal_mul, mul_inv_cancel₀ m0.ne', Complex.ofReal_one],
      ← mul_sub, ← Errors.value_sub, norm_mul, Complex.norm_of_nonneg m0.le, ← mul_assoc, ew,
      show (1 - u) * (x ^ 2 * (1 + u)) = x ^ 2 * (1 - u ^ 2) by ring, s]
    refine congrArg (· * _) ?_
    field_simp; ring

theorem centres_near {l k : ℕ} {t : Rest} {n} {M : Checked (l + k)} {τ A D₀ σ D : ℝ} {c φ : Elt} {z r y rho z'} (h : KeyIn l k t)
    (hn : n.length = l + k) (hm : ∀ j, M.poly j = real t.x[j.val]! t.scale ∧ M.dev j ^ 2 = (t.var l j).1 / (t.var l j).2)
    (hr : M.InRange) (hp : M.Passes τ A D₀) (hd : ∀ j, M.dev j ≤ σ) (hs : (t.scale : ℝ) ≤ D) (near : Newton M t)
    (hφ : ∀ j, let x := (value M.kappa j).re; value φ j = ((x ^ 2 * (1 + √(1 - M.load j / x ^ 2)))⁻¹ : ℝ)) (reg : Regular M n)
    (hf : From z r y) (he : Exact z y rho z') :
    ‖(WithLp.toLp 2 fun p => ((((centres l k t (y.g.take 256) n)[p.divNat.val]!)[p.modNat] : ℤ) : ℝ) / 2 ^ 64 :
        _root_.Glaze.Vec ((l + k) * 256)) - (M.party c).nonce (ideal r rho z') (WithLp.toLp 2 fun p =>
      real n[p.divNat.val]! 1 p.modNat - (M.matrix *ᵥ (times φ *ᵥ exactW l k t n)) p)‖ ≤
      62 * (1 / 2 ^ 55 + D / 2 ^ 65) + σ * (100000 / 2 ^ 80 + 25 / 2 ^ 76 + 75100 / 2 ^ 81 * 30) := by
  obtain ⟨g1, g2⟩ := (Errors.latents z r y hf).2 rho z' he
  generalize ideal r rho z' = G at *
  let g : Elt := fun e => held y.g e.castSucc
  let G₀ : Elt := fun e => G e.castSucc
  have eg : (fun e : Fin 256 => (((y.g.take 256)[e.val]! : ℤ) : ℝ) / 2 ^ 80) = g := funext fun e => by
    have l := hf.range.1.1
    have := e.isLt
    simp only [g, held, Rotation.vec, PiLp.smul_apply, smul_eq_mul, one_div_mul_eq_div, Fin.val_castSucc]
    rw [getElem!_pos _ _ (by rw [List.length_take]; omega), List.getElem_take, getElem!_pos _ _ (by omega)]
  have d1 : size (g - G₀) ≤ 100000 / 2 ^ 80 := (len_head (held y.g - G)).trans g1
  have d2 : size g ≤ 25 :=
    (len_head (held y.g)).trans (by linarith [norm_sub_norm_le (held y.g) G, show (100000 : ℝ) / 2 ^ 80 ≤ 1 by norm_num])
  have s1 : (1 : ℝ) ≤ t.scale := by exact_mod_cast h.scale.1
  have D0 : 0 ≤ D := by linarith
  have hσ (p) : 0 < M.dev p ∧ M.dev p ≤ σ := ⟨hr.1 p, hd p⟩
  have σ0 : 0 ≤ σ := (hr.1 ⟨0, by have := h.fits.2.2.1; omega⟩).le.trans (hd _)
  let kk := fun j => (value M.kappa j).re
  have re (j) : value M.kappa j = kk j := (Complex.conj_eq_iff_re.1 (conj_value hp.1 j)).symm
  have kp (j) : 0 < kk j := lt_of_lt_of_le (by positivity) (hp.2.1 j)
  have l0 (j) : 0 ≤ M.load j := Errors.load_nonneg M j
  have l1 (j) : M.load j ≤ kk j ^ 2 :=
    ((div_le_iff₀ (sub_pos.2 hr.2.2.1)).1 (hp.2.2.1 j)).trans (mul_le_of_le_one_right (sq_nonneg _) (sub_le_self _ hr.2.1))
  obtain ⟨ι₀, -, eι⟩ := Glaze.Game.Fixed.Centre.exists_self (F := fun j => (kk j)⁻¹) fun j => by
    simp only [kk, Glaze.Game.Fixed.Centre.value_rev, Complex.conj_re]
  have inverse : (times M.kappa)⁻¹ = times ι₀ := Matrix.inv_eq_left_inv (matrix_ext fun u j => by
    rw [← mulVec_mulVec, value_times, value_times, one_mulVec, re, eι, ← mul_assoc, ← Complex.ofReal_mul,
      inv_mul_cancel₀ (kp j).ne', Complex.ofReal_one, one_mul])
  let ι := real t.inverse (2 ^ 96 / t.scale)
  let φ' := real t.phi (2 ^ 96 / t.scale)
  have rel (m : ℝ) (a : Elt) (w : R) (j) (m0 : 0 < m) (e : value a j = (m⁻¹ : ℝ)) : m * ‖value (real w (2 ^ 96 / t.scale) - a) j‖ =
      ‖m * value (fun e => t.scale * w[e] / 2 ^ 96) j - 1‖ := by
    rw [show (1 : ℂ) = m * value a j by rw [e, ← Complex.ofReal_mul, mul_inv_cancel₀ m0.ne', Complex.ofReal_one], ← mul_sub,
      ← Errors.value_sub, norm_mul, Complex.norm_of_nonneg m0.le,
      show real w (2 ^ 96 / t.scale) = fun e => (t.scale * (w[e] : ℤ) / 2 ^ 96 : ℝ) from funext fun e => by rw [real]; field_simp]
  have d3 := size_times hσ σ0 (a := ι₀) zero_le_one (fun j => by
    rw [eι, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, ← div_eq_mul_inv, one_pow]
    exact div_le_one_of_le₀ (l1 j) (sq_nonneg _)) (g - G₀)
  have d5 := size_times hσ σ0 (a := ι - ι₀) (c := 2⁻¹ ^ 76) (by positivity) (fun j => by
    refine (mul_le_mul_of_nonneg_right (l1 j) (sq_nonneg _)).trans ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (kp j).le (norm_nonneg _)) ((rel _ _ _ j (kp j) (eι j)).trans_le (near j).1) 2) g
  let ν : Fin ((l + k) * 256) → ℝ := fun i => real n[i.divNat.val]! 1 i.modNat
  have ew : exactW l k t n = M.matrixᵀ *ᵥ (weigh M *ᵥ ν) := by
    rw [transpose_mulVec, exactW, ← Fin.sum_univ_eq_sum_range (fun j => (((t.var l j).2 : ℝ) / (t.var l j).1) •
      (times (real t.x[j]! t.scale))ᵀ *ᵥ real n[j]! 1)]
    refine sum_congr rfl fun p _ => ?_
    have b : block ν p = real n[p.val]! 1 := funext fun e => by simp only [block, ν, (divNat_pair p e).1, (divNat_pair p e).2]
    rw [block_weigh, mulVec_smul, ← times_conj, (hm p).1, (hm p).2, inv_div, b]
  have d6 := Glaze.Game.Fixed.Centre.size_regular hσ σ0 (a := φ' - φ) (c := 75100 * 2⁻¹ ^ 81) (s := 30) (by positivity)
    (by norm_num) (fun j => (close_of h.scale.1 hr hp near hφ j).2.trans_eq (by norm_num)) (v := ν) (fun u => by simpa only [ν, real, div_one] using reg u)
  rw [← ew] at d6
  let code : Fin ((l + k) * 256) → ℝ := fun p => ((((centres l k t (y.g.take 256) n)[p.divNat.val]!)[p.modNat] : ℤ) : ℝ) / 2 ^ 64
  let gap : Fin ((l + k) * 256) → ℝ := fun p => code p - Nonce.exact l k t g n p.divNat p.modNat
  have d4 : size gap ≤ 62 * (1 / 2 ^ 55 + D / 2 ^ 65) := size_le_of_abs (by positivity) (by norm_num) (by
      have : ((l + k : ℕ) : ℝ) ≤ 15 := by exact_mod_cast h.fits.2.2.2.1
      rw [Nat.cast_mul]; norm_num at this ⊢; linarith) fun p => by
    have := Nonce.near l k t (y.g.take 256) n h hn _ p.divNat.isLt p.modNat
    rw [eg] at this
    exact this.trans (by gcongr)
  have split : (WithLp.toLp 2 code : _root_.Glaze.Vec ((l + k) * 256)) - (M.party c).nonce G (WithLp.toLp 2 fun p =>
      ν p - (M.matrix *ᵥ (times φ *ᵥ exactW l k t n)) p) = WithLp.toLp 2 (gap + (M.matrix *ᵥ (times ι₀ *ᵥ (g - G₀)) +
      (M.matrix *ᵥ (times (ι - ι₀) *ᵥ g) + -(M.matrix *ᵥ (times (φ' - φ) *ᵥ exactW l k t n))))) := by
    ext p
    have row (v : Elt) : (M.matrix *ᵥ v) p = (times (real t.x[p.divNat.val]! t.scale) *ᵥ v) p.modNat := by rw [← (hm _).1]; rfl
    have e : (M.party c).nonce G (WithLp.toLp 2 fun p => ν p - (M.matrix *ᵥ (times φ *ᵥ exactW l k t n)) p) p =
      ((M.matrix * (times M.kappa)⁻¹) *ᵥ G₀) p + (ν p - (M.matrix *ᵥ (times φ *ᵥ exactW l k t n)) p) := rfl
    rw [PiLp.sub_apply, e, ← mulVec_mulVec, inverse]
    simp only [gap, ν, Pi.add_apply, Pi.neg_apply]
    rw [Nonce.exact, Pi.add_apply, ← row]
    simp only [ι, φ', Nonce.times_sub, mulVec_sub, sub_mulVec, Pi.sub_apply]
    ring
  refine (congrArg norm split).trans_le ((size_add _ _).trans (add_le_add d4 ((size_add _ _).trans ?_)))
  have d7 := (size_add (M.matrix *ᵥ (times (ι - ι₀) *ᵥ g)) (-(M.matrix *ᵥ (times (φ' - φ) *ᵥ exactW l k t n)))).trans_eq
    (congrArg _ (norm_neg (WithLp.toLp 2 (M.matrix *ᵥ (times (φ' - φ) *ᵥ exactW l k t n)) : _root_.Glaze.Vec _)))
  have a1 := mul_le_mul_of_nonneg_left d1 σ0
  have a2 := mul_le_mul_of_nonneg_left d2 σ0
  change _ ≤ _ + size _ at d7
  linarith

theorem row_reads {reciprocal root row d} {rest : key.Rest} {κ T M} (hrow : IsRow row ∨ IsListed row) (P : Passed row d rest κ M)
    (keeps : Keeps reciprocal root row d rest κ T) :
    let l := (par (setOf d.format)).l; let k := (par (setOf d.format)).k; let t := restOf T
    (∀ j : Fin (l + k), M.poly j = real t.x[j.val]! t.scale ∧ M.dev j ^ 2 = (t.var l j).1 / (t.var l j).2) ∧
      ∀ σ : ℤ, 0 ≤ σ → row.dev1.val ^ 2 ≤ σ ^ 2 * row.signers.val → ∀ j, M.dev j ≤ σ := by
  intro l k t
  obtain ⟨⟨D, S⟩, ⟨len, -, -⟩, -, ⟨-, -, rd⟩, -⟩ := P
  obtain ⟨w2, w0, -⟩ := narrow hrow
  have v := keeps.variances
  obtain ⟨p, p', ap⟩ := List.length_eq_two.1 (show T.variances.val.length = 2 by simp)
  have vs := D.variances
  have vw := D.wide
  have sg := S.signers
  simp only [ap, pairs, List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq, and_true] at v vs vw
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, c1, c2⟩ := v
  have v1 := S.draw.2 (d.var1.1.val, d.var1.2.val) (by simp [pairs])
  have v2 := S.draw.2 (d.var2.1.val, d.var2.2.val) (by simp [pairs])
  obtain ⟨-, u1, -, u3, -⟩ := S.wide
  dsimp only at v1 v2
  have er : T.rest = rest := keeps.copied.1
  have hm (j : Fin (l + k)) : M.poly j = real t.x[j.val]! t.scale ∧ M.dev j ^ 2 = (t.var l j).1 / (t.var l j).2 := by
    refine ⟨by rw [(rd j).1]; simp only [t, restOf, er]; rw [Nonce.map_ip _ _ (j.isLt.trans_eq len.symm)], ?_⟩
    have cast (x : ℤ) (h : 0 < x) : ((x.toNat : ℕ) : ℝ) = x := by exact_mod_cast Int.toNat_of_nonneg h.le
    rw [(rd j).2]
    simp only [t, l, restOf, ap, Nonce.fraction, Nonce.Rest.var, List.getElem!_cons_zero, List.getElem!_cons_succ]
    split_ifs <;> rw [cast _ (by omega), cast _ (by omega)] <;> simp only [a1, a2, b1, b2, c1, c2] <;> push_cast <;> norm_num
  have dev (σ : ℤ) (σ0 : 0 ≤ σ) (h : row.dev1.val ^ 2 ≤ σ ^ 2 * row.signers.val) (j) : M.dev j ≤ σ := by
    have cell := mul_nonneg (Int.natCast_nonneg row.signers.val) (sq_nonneg d.cell.val)
    have w0' : (if row.dev0.val = 0 then row.dev2.val else row.dev0.val) ^ 2 ≤ row.dev1.val ^ 2 := by split_ifs <;> assumption
    have one (x : I64 × I64) (p : 0 < x.2.val) (b : x.1.val ≤ σ ^ 2 * x.2.val) :
        ((x.1.val : ℝ) - 16 ^ 2 * x.2.val) / x.2.val ≤ (σ : ℝ) ^ 2 := by
      have p : (0 : ℝ) < x.2.val := by exact_mod_cast p
      have b : (x.1.val : ℝ) ≤ σ ^ 2 * x.2.val := by exact_mod_cast b
      rw [div_le_iff₀ p]; linarith
    refine (abs_le_of_sq_le_sq' ?_ (by exact_mod_cast σ0)).2
    rw [(rd j).2]
    split_ifs
    · exact one _ v1.1 (by rw [vs.1.1, vs.1.2]; exact h)
    · exact one _ u1 (by rw [vw.1, vw.2]; linarith)
    · exact one _ v2.1 (by rw [vs.2.1, vs.2.2]; linarith)
  exact ⟨hm, dev⟩

theorem centred : Centred := by
  rintro reciprocal root row d rest κ T M c φ n z r y rho z' hrow sc P keeps l k t kin near hφ hn reg hf he noise code
  obtain ⟨hm, dev⟩ := row_reads hrow P keeps
  obtain ⟨rng, -, τ, A, D₀, -, -, pass⟩ := P.passes
  have w3 := (narrow hrow).2.2
  have er : T.rest = rest := keeps.copied.1
  have top (m : ℕ) (D' : ℕ) (hm : row.n.val - row.t.val ≤ m) (e : (Icc 1 (m + 1)).lcm id = D') : (t.scale : ℝ) ≤ D' := by
    have : (Icc 1 (row.n.val - row.t.val + 1)).lcm id ≤ D' := e ▸ Nat.le_of_dvd (by rw [Nat.pos_iff_ne_zero, Finset.lcm_ne_zero_iff]; simp; omega)
      (Finset.lcm_mono (Icc_subset_Icc_right (by omega)))
    have : t.scale ≤ D' := by show T.rest.scale.val ≤ _; rw [er]; omega
    exact_mod_cast this
  rcases w3 with ⟨w, w1⟩ | ⟨w, w1⟩ | ⟨w, w1⟩
  · exact (centres_near kin hn hm rng pass (dev 53670 (by norm_num) w1) (top 2 6 (by omega) (by decide)) near hφ reg hf he).trans (by norm_num)
  · exact (centres_near kin hn hm rng pass (dev 51430 (by norm_num) w1) (top 6 420 (by omega) (by decide)) near hφ reg hf he).trans (by norm_num)
  · exact (centres_near kin hn hm rng pass (dev 40000 (by norm_num) w1) (top 8 2520 (by omega) (by decide)) near hφ reg hf he).trans (by norm_num)

theorem centredAll : CentredAll := by
  rintro reciprocal root row d rest κ T M c φ n z r y rho z' hrow P keeps l k t kin near hφ
  obtain ⟨hm, dev⟩ := row_reads hrow P keeps
  obtain ⟨rng, -, τ, A, D₀, -, -, pass⟩ := P.passes
  have close := close_of kin.scale.1 rng pass near hφ
  refine ⟨close, fun hn hf he => ?_⟩
  have wide : row.dev1.val ^ 2 ≤ (53670 : ℤ) ^ 2 * row.signers.val := by
    have := Int.natCast_nonneg row.signers.val
    rcases (narrow hrow).2.2 with ⟨-, w⟩ | ⟨-, w⟩ | ⟨-, w⟩ <;> linarith
  have hs : t.scale ≤ 2 ^ 12 := by show T.rest.scale.val ≤ _; rw [keeps.copied.1]; exact P.sizes.2.2
  exact (Errors.centred l k t n M τ A D₀ _ c φ z r y rho z' kin hn hs (fun j => ⟨(hm j).1, (hm j).2,
    (dev 53670 (by norm_num) wide j).trans (by norm_num)⟩) rng pass close hf he).trans (by norm_num)

end Refine.Glaze.Play
