import Refine.GlazeJoined.Proof.Keys.Ring
import Refine.Glaze.Proof.KeyCheck.Model
import Refine.Glaze.Proof.Nonce.Near
/-! # Gamma at 96 bits, and the ranges of a rest that passed

A copy of Refine.Glaze.Proof.Shape.Load on the centred game. -/
noncomputable section
namespace Refine.Glaze.Play.Steps
open Rust Classical Finset
open Fips204 (R)
open Mldsa (intProduct)
open _root_.Glaze _root_.Glaze.Proof _root_.Glaze.Game.Fixed.Newton
open Nonce hiding wide
variable {l k : ℕ} {t : Rest} {M : Checked (l + k)}

/-- The model reads the rest t, whose variances lie in range. -/
structure Seen (t : Rest) (M : Checked (l + k)) : Prop where
  length : t.x.length = l + k ∧ l + k ≤ 15 ∧ 1 ≤ k
  scale : 1 ≤ t.scale ∧ t.scale ≤ 2 ^ 12
  vars : ∀ v ∈ [t.v₁, t.v₂, t.v₀], 0 < v.1 ∧ v.1 < 2 ^ 50 ∧ 0 < v.2 ∧ v.2 < 2 ^ 31 ∧ 5 * v.1 ≤ 2 ^ 35 * v.2
  reads : ∀ j, M.poly j = real t.x[j.val]! t.scale ∧ M.dev j ^ 2 = (t.var l j).1 / (t.var l j).2
  mean : avg M.load ≤ 0.0006
theorem Seen.var (h : Seen t M) (j : ℕ) : let v := t.var l j; 0 < v.1 ∧ v.1 < 2 ^ 50 ∧ 0 < v.2 ∧ v.2 < 2 ^ 31 ∧ 5 * v.1 ≤ 2 ^ 35 * v.2 :=
  h.vars _ (by unfold Rest.var; split_ifs <;> simp)
theorem Seen.load_eq (h : Seen t M) (j : Fin 256) : M.load j =
    ∑ p ∈ range (l + k), ((t.var l p).2 : ℝ) / (t.var l p).1 * ‖value (real t.x[p]! t.scale) j‖ ^ 2 := by
  rw [← Fin.sum_univ_eq_sum_range (fun p => ((t.var l p).2 : ℝ) / (t.var l p).1 * ‖value (real t.x[p]! t.scale) j‖ ^ 2)]
  exact sum_congr rfl fun p _ => by rw [(h.reads p).1, (h.reads p).2, div_div_eq_mul_div, mul_div_assoc, mul_comm]
theorem Seen.load (h : Seen t M) :
    ∑ j ∈ range (l + k), (Glaze.sq t.x[j]!.toList : ℝ) * (t.var l j).2 / (t.var l j).1 ≤ t.scale ^ 2 * 0.0006 := by
  have sc : (1 : ℝ) ≤ t.scale := by exact_mod_cast h.scale.1
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h.mean (sq_nonneg _))
  simp only [avg, h.load_eq]
  rw [sum_comm, sum_div, mul_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [← mul_sum, mul_div_assoc _ _ (256 : ℝ), show (∑ j, ‖value (real t.x[p]! t.scale) j‖ ^ 2) / 256 = _ from avg_value_sq _,
    KeyCheck.sq_real]
  field_simp
theorem Seen.rest (h : Seen t M) (j : ℕ) (hj : j < l + k) : Glaze.sq t.x[j]!.toList * (t.var l j).2 * 2 ^ 10 ≤ t.scale ^ 2 * (t.var l j).1 ∧
    Glaze.sq t.x[j]!.toList ≤ (t.scale * 2 ^ 11) ^ 2 := by
  obtain ⟨w1, -, w3, -, w2⟩ := h.var j
  have x0 (j : ℕ) : (0 : ℝ) ≤ Glaze.sq t.x[j]!.toList := by exact_mod_cast sq_nonneg' _
  have one := (single_le_sum (f := fun j => (Glaze.sq t.x[j]!.toList : ℝ) * (t.var l j).2 / (t.var l j).1)
    (fun j _ => by have := x0 j; positivity) (mem_range.2 hj)).trans h.load
  have w1 : (0 : ℝ) < (t.var l j).1 := by exact_mod_cast w1
  have w3 : (0 : ℝ) < (t.var l j).2 := by exact_mod_cast w3
  have w2 : 5 * ((t.var l j).1 : ℝ) ≤ 2 ^ 35 * (t.var l j).2 := by exact_mod_cast w2
  rw [div_le_iff₀ w1] at one
  have q1 := mul_le_mul_of_nonneg_left w2 (sq_nonneg (t.scale : ℝ))
  have q3 := mul_nonneg (sq_nonneg (t.scale : ℝ)) w1.le
  constructor
  · have : (Glaze.sq t.x[j]!.toList : ℝ) * (t.var l j).2 * 2 ^ 10 ≤ t.scale ^ 2 * (t.var l j).1 := by linarith
    exact_mod_cast this
  · have : (Glaze.sq t.x[j]!.toList : ℝ) ≤ (t.scale * 2 ^ 11) ^ 2 := le_of_mul_le_mul_right (by nlinarith) w3
    exact_mod_cast this
theorem self_mass (a : R) (i : ℕ) (hi : i < 256) : mass a (adjoint a) i ≤ Glaze.sq a.toList := by
  have := mass_le (a := a) (b := adjoint a) (s := 1) i hi (sq_nonneg' a) (by rw [sq_adjoint]; exact le_of_eq (by ring))
  rwa [one_mul] at this
theorem Seen.weighs (h : Seen t M) : Weighs l k { t with scale := t.scale ^ 2 } t.x := by
  have hs := h.scale
  have cut (a b : ℕ) (hb : b ≤ l + k) (v : ℕ × ℕ) (p : 0 < v.1) (hv : ∀ j ∈ Ico a b, t.var l j = v) (i : Fin 256) :
      |cut { t with scale := t.scale ^ 2 } t.x a b v i| ≤ 2 ^ 103 := by
    have p : (0 : ℤ) < v.1 := by omega
    have : (v.2 : ℤ) * |part { t with scale := t.scale ^ 2 } t.x a b i| ≤ 15 * (v.1 * t.scale ^ 2) := by
      refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity)).trans ?_
      rw [mul_sum]
      refine (sum_le_card_nsmul _ _ (v.1 * t.scale ^ 2) fun j hj => ?_).trans ?_
      · have a := (h.rest j (by have := (mem_Ico.1 hj).2; omega)).1
        have b := (product_le t.x[j]! (adjoint t.x[j]!) i i.isLt).trans (self_mass _ i i.isLt)
        have c := sq_nonneg' t.x[j]!
        rw [hv j hj] at a
        rw [get_fin]
        nlinarith [mul_le_mul_of_nonneg_left b (Int.natCast_nonneg v.2), mul_nonneg c (Int.natCast_nonneg v.2)]
      · rw [Nat.card_Ico, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by have := h.length.2.1; omega) (by positivity)
    exact (cut_le (mul_pos p (pow_pos (by omega) 2)) (by positivity) this).trans (by norm_num)
  have p1 := (h.vars t.v₁ (by simp)).1
  have p2 := (h.vars t.v₂ (by simp)).1
  have p0 := (h.vars t.v₀ (by simp)).1
  have k1 := h.length.2.2
  refine ⟨⟨h.length.1, h.length.1, h.length.2.1⟩, .inr k1, ⟨by dsimp only; nlinarith, by dsimp only; nlinarith⟩,
    fun v hv => let ⟨a, b, c, d, _⟩ := h.vars v hv; ⟨a, b, c, d⟩, fun j hj => small_iff.2 fun i hi => ?_,
    fun j hj i hi => (self_mass _ i hi).trans ((h.rest j hj).2.trans (by nlinarith)),
    fun i => ⟨cut 0 l (by omega) _ p1 (fun _ => var_one) i, fun e => cut l _ le_rfl _ p2 (fun _ => var_same e) i,
      fun _ => ⟨cut l _ (by omega) _ p0 (fun _ => var_at) i, cut _ _ le_rfl _ p2 (fun _ => var_two) i⟩⟩⟩
  have h2 : (t.x[j]!)[i]! ^ 2 ≤ Glaze.sq t.x[j]!.toList := by
    rw [sq_range]; exact single_le_sum (f := fun e => (t.x[j]!)[e]! ^ 2) (fun _ _ => sq_nonneg _) (mem_range.2 hi)
  rw [← getElem!_pos _ i hi]
  exact (abs_le_of_sq_le_sq (h2.trans (h.rest j hj).2) (by nlinarith)).trans_lt (by nlinarith)
theorem Seen.gamma (h : Seen t M) (j : Fin 256) :
    ‖at96 ((weighed l k { t with scale := t.scale ^ 2 } t.x)[·]) j - M.load j‖ ≤ 3 / 2 ^ 88 := by
  have hs := h.scale.1
  let G (p : ℕ) : Elt := real (intProduct (adjoint t.x[p]!) t.x[p]!) (t.scale * t.scale)
  have e : value (fun e => ∑ p ∈ range (l + k), ((t.var l p).2 : ℝ) / (t.var l p).1 * G p e) j = M.load j := by
    rw [KeyCheck.value_sum, h.load_eq]
    push_cast
    exact sum_congr rfl fun p _ => by rw [KeyCheck.value_norm]; push_cast; rfl
  rw [← e]
  refine at96_near (fun i => ?_) j
  have one (a b : ℕ) (v : ℕ × ℕ) (p : 0 < v.1) (hv : ∀ j ∈ Ico a b, t.var l j = v) :
      |(cut { t with scale := t.scale ^ 2 } t.x a b v i : ℝ) - 2 ^ 96 * ∑ p ∈ Ico a b, ((t.var l p).2 : ℝ) / (t.var l p).1 * G p i| ≤ 1 := by
    have n1 : (0 : ℤ) < v.1 := by omega
    convert cut_near (part t t.x a b i * (v.2 * 2 ^ 96)) (v.1 * t.scale ^ 2) (by positivity) using 3
    · rfl
    rw [part]
    push_cast
    rw [sum_mul, sum_div, mul_sum]
    refine sum_congr rfl fun j hj => ?_
    rw [hv j hj]
    simp only [G, real]
    ring
  have c1 := abs_le.1 (one 0 l t.v₁ (h.vars _ (by simp)).1 fun _ => var_one)
  rw [range_eq_Ico, ← sum_Ico_consecutive _ (Nat.zero_le l) (Nat.le_add_right l k), get_fin, weighed, ofFn_get _ _ i.isLt,
    Int.cast_add, abs_le]
  dsimp only
  split_ifs with e
  · have c2 := abs_le.1 (one l (l + k) t.v₂ (h.vars _ (by simp)).1 fun _ => var_same e)
    constructor <;> linarith [c1.1, c1.2, c2.1, c2.2]
  · have := h.length.2.2
    have c2 := abs_le.1 (one l (l + 1) t.v₀ (h.vars _ (by simp)).1 fun _ => var_at)
    have c3 := abs_le.1 (one (l + 1) (l + k) t.v₂ (h.vars _ (by simp)).1 fun _ => var_two)
    rw [← sum_Ico_consecutive _ (Nat.le_succ l) (by omega : l + 1 ≤ l + k), Int.cast_add]
    constructor <;> linarith [c1.1, c1.2, c2.1, c2.2, c3.1, c3.2]
/-- Values that are bounded at the roots give the bound on the stored element. -/
theorem stored {a : R} {s c : ℤ} {A : ℝ} (e : (c : ℝ) = A * 2 ^ 96) (h : ∀ j, ‖value (fun i => s * a[i] / 2 ^ 96) j‖ ≤ A) :
    s ^ 2 * Glaze.sq a.toList ≤ c ^ 2 := by
  have b : Bd (fun i => s * a[i]) A := fun j => by simpa only [at96, Int.cast_mul] using h j
  have := b.sum
  rw [← e] at this
  rw [sq_range, ← Fin.sum_univ_eq_sum_range (fun e => a[e]! ^ 2), mul_sum]
  simp only [← get_fin, ← mul_pow]
  exact_mod_cast this

end Refine.Glaze.Play.Steps
