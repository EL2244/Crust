import Refine.Glaze.Proof.Errors.Latent
import Refine.Glaze.Proof.KeyCheck.Model
import Refine.Glaze.Proof.Nonce.Near
/-! # The error of the centres -/
noncomputable section
namespace Refine.Glaze.Errors
open Aeneas Aeneas.Std Rust glaze Classical Matrix Finset
open Fips204 (R)
open Mldsa (intProduct par)
open _root_.Glaze (Elt times value Checked avg)
open _root_.Glaze.Proof
open Rotation (Space vec)
open Nonce (Rest KeyIn Drawn real exactW centres)

/-- The Euclidean norm. -/
def len {m : ℕ} (v : Fin m → ℝ) : ℝ := ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin m))‖
theorem len_sq {m : ℕ} (v : Fin m → ℝ) : len v ^ 2 = ∑ i, v i ^ 2 := EuclideanSpace.real_norm_sq_eq _
theorem len_nonneg {m : ℕ} (v : Fin m → ℝ) : 0 ≤ len v := norm_nonneg _
theorem len_le {m : ℕ} {v : Fin m → ℝ} {c : ℝ} (hc : 0 ≤ c) (h : ∑ i, v i ^ 2 ≤ c ^ 2) : len v ≤ c :=
  (pow_le_pow_iff_left₀ (len_nonneg v) hc two_ne_zero).1 (len_sq v ▸ h)
theorem len_add {m : ℕ} (a b : Fin m → ℝ) : len (a + b) ≤ len a + len b := norm_add_le (WithLp.toLp 2 a) (WithLp.toLp 2 b)
theorem len_sub {m : ℕ} (a b : Fin m → ℝ) : len (a - b) ≤ len a + len b := norm_sub_le (WithLp.toLp 2 a) (WithLp.toLp 2 b)
theorem value_sub (a b : Elt) (j) : value (a - b) j = value a j - value b j := by simp [value, sub_mul, sum_sub_distrib]
theorem len_head (g : Space) : len (fun e : Fin 256 => g e.castSucc) ≤ ‖g‖ :=
  len_le (norm_nonneg _) (by rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc (n := 256)]; nlinarith [sq_nonneg (g (Fin.last 256))])
theorem rest_len {n : ℕ} {M : Checked n} (hr : M.InRange) (hd : ∀ j, M.dev j ≤ 2 ^ 16) (u : Elt) (c : ℝ) (hc : 0 ≤ c)
    (h : avg (fun j => M.load j * ‖value u j‖ ^ 2) ≤ c ^ 2) : len (M.matrix *ᵥ u) ≤ 2 ^ 16 * c := by
  refine len_le (by positivity) ?_
  rw [mul_pow]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ((weighted M u).trans_le h) (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  have d := hr.1 i.divNat
  rw [← mul_div_assoc, le_div_iff₀ (by positivity), mul_comm]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ d.le (hd _) 2) (sq_nonneg _)
theorem load_nonneg {n : ℕ} (M : Checked n) (j) : 0 ≤ M.load j := sum_nonneg fun _ _ => by positivity
/-- A value e(ζ) times kappa^-1 v, with e at most ε at each root. -/
theorem lift_len {n : ℕ} {M : Checked n} {τ A D₀ : ℝ} (hr : M.InRange) (hp : M.Passes τ A D₀) (hd : ∀ j, M.dev j ≤ 2 ^ 16)
    (u v : Elt) (ε : ℝ) (hε : 0 ≤ ε) (h : ∀ j, ‖value u j‖ ≤ ε * ‖value ((times M.kappa)⁻¹ *ᵥ v) j‖) :
    len (M.matrix *ᵥ u) ≤ 2 ^ 16 * (ε * len v) := by
  refine rest_len hr hd u _ (mul_nonneg hε (len_nonneg v)) ?_
  have a := sq_kappa hp ((times M.kappa)⁻¹ *ᵥ v)
  rw [mulVec_mulVec v (times M.kappa), mul_nonsing_inv _ (isUnit_kappa hp), one_mulVec] at a
  rw [mul_pow, len_sq, a, ← avg_mul]
  refine avg_mono fun j => ?_
  have l : M.load j ≤ M.kappaSq j := by
    have := (div_le_iff₀ (sub_pos.2 hr.2.2.1)).1 (hp.2.2.1 j)
    nlinarith [mul_nonneg hr.2.1 (kappaSq_pos hp j).le]
  refine (mul_le_mul l (pow_le_pow_left₀ (norm_nonneg _) (h j) 2) (sq_nonneg _) (kappaSq_pos hp j).le).trans_eq ?_
  ring
theorem back_len {l k : ℕ} {t : Rest} {n} {M : Checked (l + k)} (h : KeyIn l k t) (hn : Drawn l k t n) (hm : Reads M t)
    (hr : M.InRange) (δ : Elt) (ε : ℝ) (hε : 0 ≤ ε) (hδ : ∀ j, M.load j * ‖value δ j‖ ≤ ε) :
    len (M.matrix *ᵥ (times δ *ᵥ exactW l k t n)) ≤ 2 ^ 16 * (ε * 992) := by
  refine rest_len hr (fun j => (hm j).2.2) _ _ (by positivity) ?_
  let N (j : Fin 256) : ℝ := ∑ p : Fin (l + k), (‖value (real n[p.val]! 1) j‖ / M.dev p) ^ 2
  have w (j) : ‖value (exactW l k t n) j‖ ^ 2 ≤ M.load j * N j := by
    have e : exactW l k t n = fun e => ∑ p ∈ range (l + k), (((t.var l p).2 : ℝ) / (t.var l p).1) *
        (times (real (Nonce.adjoint t.x[p]!) t.scale) *ᵥ real n[p]! 1) e := funext fun e => by
      rw [exactW, Finset.sum_apply]
      exact sum_congr rfl fun p _ => by rw [Nonce.times_adjoint]; rfl
    have b : ‖value (exactW l k t n) j‖ ≤ ∑ p : Fin (l + k), ‖value (M.poly p) j‖ / M.dev p * (‖value (real n[p.val]! 1) j‖ / M.dev p) := by
      rw [e, KeyCheck.value_sum, ← Fin.sum_univ_eq_sum_range (fun p => ((((t.var l p).2 : ℝ) / (t.var l p).1 : ℝ) : ℂ) *
        value (times (real (Nonce.adjoint t.x[p]!) t.scale) *ᵥ real n[p]! 1) j)]
      refine (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun p _ => ?_))
      rw [value_times, KeyCheck.value_adjoint, norm_mul, norm_mul, RCLike.norm_conj, Complex.norm_real,
        Real.norm_of_nonneg (by positivity), ← inv_div, ← (hm p).2.1, ← (hm p).1]
      ring
    refine (pow_le_pow_left₀ (norm_nonneg _) b 2).trans ((sum_mul_sq_le_sq_mul_sq _ _ _).trans_eq ?_)
    simp only [Checked.load, N, div_pow]
  have a : avg N ≤ 992 ^ 2 := by
    have : avg N = ∑ p : Fin (l + k), (∑ i, real n[p.val]! 1 i ^ 2) / M.dev p ^ 2 := by
      simp only [← avg_value_sq]
      simp only [avg, N, div_pow]
      rw [sum_comm, sum_div]
      exact sum_congr rfl fun p _ => by rw [← sum_div]; ring
    rw [this]
    refine (sum_le_card_nsmul _ _ (256 * 256) fun p _ => ?_).trans ?_
    · obtain ⟨v1, -, v2, -, v3, -⟩ := h.var p
      have g := Nonce.sq_le_of (a := n[p.val]!) (s := 1) (by norm_num) fun i hi => by rw [one_mul]; exact hn.get p.isLt i hi
      have g3 : sq n[p.val]!.toList * ((t.var l p).2 : ℤ) ≤ 256 * 256 * (t.var l p).1 := by
        nlinarith [mul_le_mul_of_nonneg_right g (by positivity : (0 : ℤ) ≤ (t.var l p).2)]
      have g3 : (sq n[p.val]!.toList : ℝ) * (t.var l p).2 ≤ 256 * 256 * (t.var l p).1 := by exact_mod_cast g3
      have w1 : (0 : ℝ) < (t.var l p).1 := by exact_mod_cast v1
      rw [KeyCheck.sq_real, (hm _).2.1, div_div_eq_mul_div, div_le_iff₀ w1]
      linarith
    · have : ((l + k : ℕ) : ℝ) ≤ 15 := by exact_mod_cast h.sizes.2
      rw [card_univ, Fintype.card_fin, nsmul_eq_mul]
      linarith
  refine (avg_mono fun j => ?_).trans ((avg_mul (ε ^ 2) N).trans_le (by rw [mul_pow]; gcongr))
  have l0 := load_nonneg M j
  have n0 : 0 ≤ N j := sum_nonneg fun _ _ => sq_nonneg _
  rw [value_times, norm_mul, mul_pow]
  calc _ ≤ M.load j * (‖value δ j‖ ^ 2 * (M.load j * N j)) := by gcongr; exact w j
    _ = (M.load j * ‖value δ j‖) ^ 2 * N j := by ring
    _ ≤ _ := by gcongr; exact hδ j
theorem centred : Centres := by
  rintro l k t n M τ A D₀ ε c φ z r y rho z' h hn hs hm hr hp hc hf he noise code
  have ε0 : 0 ≤ ε := (norm_nonneg _).trans (hc 0).1
  obtain ⟨g1, g2⟩ := (latents z r y hf).2 rho z' he
  generalize ideal r rho z' = G at *
  let g : Elt := fun e => held y.g e.castSucc
  let G₀ : Elt := fun e => G e.castSucc
  have eg : (fun e : Fin 256 => (((y.g.take 256)[e.val]! : ℤ) : ℝ) / 2 ^ 80) = g := funext fun e => by
    have l := hf.range.1.1
    have := e.isLt
    simp only [g, held, Rotation.vec, PiLp.smul_apply, smul_eq_mul, one_div_mul_eq_div, Fin.val_castSucc]
    rw [getElem!_pos _ _ (by rw [List.length_take]; omega), List.getElem_take, getElem!_pos _ _ (by omega)]
  have d1 : len (g - G₀) ≤ 100000 / 2 ^ 80 := (len_head (held y.g - G)).trans g1
  have d2 : len g ≤ 25 := (len_head (held y.g)).trans (by linarith [norm_sub_norm_le (held y.g) G, show (100000 : ℝ) / 2 ^ 80 ≤ 1 by norm_num])
  have hd := fun j => (hm j).2.2
  let ι := real t.inverse (2 ^ 96 / t.scale)
  let δ := real t.phi (2 ^ 96 / t.scale) - φ
  have d3 := lift_len hr hp hd ((times M.kappa)⁻¹ *ᵥ (g - G₀)) (g - G₀) 1 zero_le_one fun j => (one_mul _).ge
  have d5 := lift_len hr hp hd (times ι *ᵥ g - (times M.kappa)⁻¹ *ᵥ g) g ε ε0 fun j => by
    have e := value_times M.kappa ((times M.kappa)⁻¹ *ᵥ g) j
    rw [mulVec_mulVec g (times M.kappa), mul_nonsing_inv _ (isUnit_kappa hp), one_mulVec] at e
    rw [value_sub, value_times, e, ← mul_assoc, ← sub_one_mul, norm_mul]
    exact mul_le_mul_of_nonneg_right (hc j).1 (norm_nonneg _)
  have d6 := back_len h hn hm hr δ ε ε0 fun j => (hc j).2
  let near : Fin ((l + k) * 256) → ℝ := fun p => code p - Nonce.exact l k t g n p.divNat p.modNat
  have d4 : len near ≤ 62 * (1 / 2 ^ 55 + 2 ^ 12 / 2 ^ 65) := by
    refine len_le (by positivity) ((sum_le_card_nsmul _ _ ((1 / 2 ^ 55 + 2 ^ 12 / 2 ^ 65) ^ 2) fun p _ => ?_).trans ?_)
    · have := Nonce.near l k t (y.g.take 256) n h hn.1 _ p.divNat.isLt p.modNat
      have s : (t.scale : ℝ) ≤ 2 ^ 12 := by exact_mod_cast hs
      rw [eg] at this
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (this.trans (by gcongr)) 2
    · have : ((l + k : ℕ) : ℝ) ≤ 15 := by exact_mod_cast h.sizes.2
      rw [card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
      norm_num at this ⊢; linarith
  have split : code - (M.party c).nonce G noise = WithLp.toLp 2 (near + (M.matrix *ᵥ ((times M.kappa)⁻¹ *ᵥ (g - G₀)) +
      M.matrix *ᵥ (times ι *ᵥ g - (times M.kappa)⁻¹ *ᵥ g) - M.matrix *ᵥ (times δ *ᵥ exactW l k t n))) := by
    ext p
    have row (v : Elt) : (M.matrix *ᵥ v) p = (times (real t.x[p.divNat.val]! t.scale) *ᵥ v) p.modNat := by rw [← (hm _).1]; rfl
    have e : (M.party c).nonce G noise p = ((M.matrix * (times M.kappa)⁻¹) *ᵥ G₀) p +
      (real n[p.divNat.val]! 1 p.modNat - (M.matrix *ᵥ (times φ *ᵥ exactW l k t n)) p) := rfl
    rw [PiLp.sub_apply, e, ← mulVec_mulVec]
    simp only [near, Pi.add_apply, Pi.sub_apply]
    rw [Nonce.exact, Pi.add_apply, ← row]
    simp only [ι, δ, Nonce.times_sub, mulVec_sub, sub_mulVec, Pi.sub_apply]
    ring
  rw [split]
  refine (len_add _ _).trans ((add_le_add d4 ((len_sub _ _).trans (add_le_add (len_add _ _) d6))).trans ?_)
  have d7 := mul_le_mul_of_nonneg_left d2 ε0
  norm_num at d1 d3 d5 ⊢
  linarith

end Refine.Glaze.Errors
