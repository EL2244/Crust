import Ml87.Glaze.Common.Regularity.Proof.CellsBall
import Ml87.Glaze.Common.Hardness
-- A copy of a part of `Common.Ladder.Proof.Ring` at the constants of ML-DSA-87.
/-! # Linearity, norms, rounding and encodings in the algebraic model -/
noncomputable section
namespace Common.Ladder
open Classical Finset Function
open Regularity (sum_abs_sampleInBall scale_modq abs_scale_ball scaleUp_add_low abs_low_le)
variable {n : ℕ}

/-! ## Linear maps -/
section Linear
variable {S : Type} [CommRing S]
theorem ringMul_add (a : Fin 256 → S) (u v : Vec n S) (j k) : ringMul a (u + v) j k = ringMul a u j k + ringMul a v j k := by
  simp only [ringMul, Pi.add_apply, mul_add, sum_add_distrib]
theorem ringMul_sub (a : Fin 256 → S) (u v : Vec n S) (j k) : ringMul a (u - v) j k = ringMul a u j k - ringMul a v j k := by
  simp only [ringMul, Pi.sub_apply, mul_sub, sum_sub_distrib]
theorem scale_sub (c : Fin 256 → ℤ) (u v : Vec n S) : scale c (u - v) = scale c u - scale c v :=
  funext fun _ => ringMul_sub ..
end Linear
theorem app_add (A : Mat) (u v : Vec 7 Fq) : A.app (u + v) = A.app u + A.app v := by
  funext i; simp only [Mat.app, ringMul_add, Pi.add_apply, sum_add_distrib]
theorem modq_add (u v : Vec n ℤ) : modq (u + v) = modq u + modq v := by funext i; simp [modq]
theorem image_add (A : Mat) (s s' : Pair) : image A (s + s') = image A s + image A s' := by
  simp only [image, Prod.fst_add, Prod.snd_add, modq_add, app_add]; abel
/-! ## Norms -/
/-- An integer bounds the centred size of its class. -/
theorem size_le_of_int {x : Fq} {e : ℤ} {B : ℕ} (hx : x = (e : Fq)) (he : e.natAbs ≤ B) :
    x.valMinAbs.natAbs ≤ B :=
  (ZMod.natAbs_min_of_le_div_two q _ _ (by simp [hx]) (ZMod.natAbs_valMinAbs_le x)).trans he
theorem size_le_iff {v : Fin n → ℤ} {B : ℕ} : size v ≤ B ↔ ∀ i, (v i).natAbs ≤ B := by
  simp [size]
theorem le_size (v : Fin n → ℤ) (i : Fin n) : (v i).natAbs ≤ size v := size_le_iff.1 le_rfl i
theorem size_modq (v : Vec n ℤ) : size (centred (modq v)) ≤ size v :=
  size_le_iff.2 fun i => size_le_of_int rfl (le_size v i)
theorem size_add (u v : Vec n Fq) : size (centred (u + v)) ≤ size (centred u) + size (centred v) := by
  rw [size_le_iff]
  intro i
  have h1 := (ZMod.natAbs_valMinAbs_add_le (u i) (v i)).trans (Int.natAbs_add_le _ _)
  have h2 := le_size (centred u) i
  have h3 := le_size (centred v) i
  simp only [centred, Pi.add_apply] at h1 h2 h3 ⊢
  omega
/-- The product with a challenge grows the norm by at most the factor 60, over the integers. -/
theorem size_scale_int (o : Out) (v : Vec n ℤ) : size (scale (sampleInBall o) v) ≤ 60 * size v := by
  refine size_le_iff.2 fun i => ?_
  have := abs_scale_ball o (v := v) (η := size v) (fun j => by
    rw [Int.abs_eq_natAbs]; exact_mod_cast le_size v j) i
  rw [Int.abs_eq_natAbs] at this; exact_mod_cast this
theorem size_scale_modq (o : Out) (v : Vec n ℤ) : size (centred (scale (sampleInBall o) (modq v))) ≤ 60 * size v := by
  rw [scale_modq]; exact (size_modq _).trans (size_scale_int o v)
theorem size_low (t : Vec 8 Fq) : size (low t) ≤ 4096 := size_le_iff.2 fun i => by
  have := abs_low_le t i; rw [Int.abs_eq_natAbs] at this; exact_mod_cast this

/-! ## Rounding -/
/-- An integer near r, j a multiple of 523,776 below q or near q: the centred size is at most B. -/
theorem near_of_int (r : Fq) (j : ℤ) (e : ℤ) (B : ℕ) (he : e.natAbs ≤ B)
    (h : 523776 * (j % 16) - r.val = e ∨ 523776 * (j % 16) - r.val = e - 8380417 ∨
      523776 * (j % 16) - r.val = e + 8380417) :
    ((523776 * ((j : ZMod 16)).val : Fq) - r).valMinAbs.natAbs ≤ B := by
  refine size_le_of_int (e := e) ?_ he
  have hj : (((j : ZMod 16).val : ℤ)) = j % 16 := ZMod.val_intCast j
  have hq : ((8380417 : ℤ) : Fq) = 0 := by exact_mod_cast ZMod.natCast_self q
  have h1 : (523776 * ((j : ZMod 16)).val : Fq) - r = ((523776 * (j % 16) - r.val : ℤ) : Fq) := by
    rw [← hj]; push_cast; simp
  rw [h1]
  rcases h with h | h | h <;> rw [h]
  · rw [Int.cast_sub, hq, sub_zero]
  · rw [Int.cast_add, hq, add_zero]

/-- 523,776 times the hinted high part lies within 523,777 of r, mod q. -/
theorem useHint_near (h : Bool) (r : Fq) : ((523776 * (useHint h r).val : Fq) - r).valMinAbs.natAbs ≤ 523777 := by
  have hr : (r.val : ℤ) < 8380417 := by exact_mod_cast ZMod.val_lt r
  have hr0 : (0 : ℤ) ≤ r.val := Int.natCast_nonneg _
  have key : ∀ j : ℤ, (523776 * (j % 16) - r.val).natAbs ≤ 523777 ∨
      (523776 * (j % 16) - r.val + 8380417).natAbs ≤ 523777 ∨
      (523776 * (j % 16) - r.val - 8380417).natAbs ≤ 523777 →
      ((523776 * ((j : ZMod 16)).val : Fq) - r).valMinAbs.natAbs ≤ 523777 := by
    intro j hj
    rcases hj with hj | hj | hj
    · exact near_of_int r j _ _ hj (.inl rfl)
    · exact near_of_int r j _ _ hj (.inr (.inl (by ring)))
    · exact near_of_int r j _ _ hj (.inr (.inr (by ring)))
  have plus : ∀ j : ℤ, (j : ZMod 16) + 1 = ((j + 1 : ℤ) : ZMod 16) := by intro j; push_cast; rfl
  have minus : ∀ j : ℤ, (j : ZMod 16) - 1 = ((j - 1 : ℤ) : ZMod 16) := by intro j; push_cast; rfl
  (rewrite [useHint_fun]; beta_reduce; rewrite [decompose_fun]; beta_reduce; unfold modpm)
  simp only [plus, minus, q]
  split_ifs <;> apply key <;> simp only [Nat.cast_ofNat] at * <;> omega

/-- `2 γ₂ w₁` lies within `2 γ₂ + 1` of the vector from which UseHint made `w₁`. -/
theorem size_useHint (h : Vec 8 Bool) (r : Vec 8 Fq) :
    size (centred ((fun k => (523776 * (useHint (h k) (r k)).val : Fq)) - r)) ≤ 523777 :=
  size_le_iff.2 fun k => useHint_near (h k) (r k)
theorem val_scaleUp (x : Vec 8 (Fin 1024)) (i) : (scaleUp x i).val = (x i).val * 8192 := by
  have := (x i).isLt
  have e : scaleUp x i = (((x i).val * 8192 : ℕ) : Fq) := by simp only [scaleUp]; push_cast; norm_num
  rw [e, ZMod.val_natCast, Nat.mod_eq_of_lt (by simp only [q]; omega)]
theorem high_scaleUp (x : Vec 8 (Fin 1024)) : high (scaleUp x) = x := by
  funext i
  have := (x i).isLt
  refine Fin.ext ?_
  simp only [high_form, Fin.val_ofNat, val_scaleUp]
  unfold modpm
  split_ifs <;> omega
theorem high_shown (full : Bool) (t : Vec 8 Fq) : high (shown full t) = high t := by
  cases full
  · exact high_scaleUp _
  · rfl
theorem of_shown (a : Rho × Mat) (full : Bool) (t : Vec 8 Fq) : PK.of a (shown full t) = PK.of a t := by
  simp only [PK.of, high_shown]
theorem scaleUp_eq (t : Vec 8 Fq) : scaleUp (high t) = t - modq (low t) := eq_sub_of_add_eq (scaleUp_add_low t)

/-! ## Encodings -/
theorem take_length {m : ℕ} (o : Out) (hm : m ≤ 256) : (take m o).length = m := by
  simp only [take, List.length_take, List.length_ofFn]; omega
/-! ## What a valid signature solves -/
/-- The `w₁` that Verify recomputes, from the answer `o` of the hash at `c~`. -/
def w1At (k : PK) (s : Sig) (o : Out) : Vec 8 (ZMod 16) := fun i =>
  useHint (s.h i) ((k.A.app s.z - scale (sampleInBall o) fun i => ((k.t1 i).val * 2 ^ 13 : Fq)) i)
/-- The recomputed `w₁` is near `A z - c 2^d t₁`. -/
theorem near_w1At (k : PK) (s : Sig) (o : Out) : size (centred ((fun i => (523776 * (w1At k s o i).val : Fq)) -
    (k.A.app s.z - scale (sampleInBall o) (scaleUp k.t1)))) ≤ 523777 := size_useHint _ _
/-- In terms of `t`, the gap is the rounding error plus `c t₀`. -/
theorem gap_eq (a : Rho × Mat) (t : Vec 8 Fq) (s : Sig) (o : Out) (W : Vec 8 Fq) :
    W - (a.2.app s.z - scale (sampleInBall o) t) = (W - (a.2.app s.z - scale (sampleInBall o) (scaleUp (high t)))) +
      scale (sampleInBall o) (modq (low t)) := by
  rw [scaleUp_eq, scale_sub]; abel
/-- The recomputed `w₁` is within `ζ = 769537` of `A z - c t`. -/
theorem solves (a : Rho × Mat) (t : Vec 8 Fq) (s : Sig) (o : Out) :
    size (centred ((fun i => (523776 * (w1At (.of a t) s o i).val : Fq)) - (a.2.app s.z - scale (sampleInBall o) t))) ≤ 769537 := by
  rw [gap_eq]
  have h1 := near_w1At (.of a t) s o
  have h2 := (size_scale_modq o (low t)).trans (Nat.mul_le_mul_left 60 (size_low t))
  exact (size_add _ _).trans (by simp only [PK.of] at h1 ⊢; omega)
end Common.Ladder
