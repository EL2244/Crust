import Aggregate.Flat.Proof.Digest.RingSum
import Aggregate.Inner.Proof.RingCheckBase.BAlg
open Aggregate.Iop.Inner.FrontProof

/-! # The true claims of the ring rounds, over any extension -/

set_option linter.unusedSectionVars false

noncomputable section
namespace Aggregate.Flat.DigestRing
open Classical Finset Polynomial Aggregate.Circuit Aggregate.Iop Aggregate.Iop.Inner Aggregate.Iop.Inner.FrontProof
open Aggregate.Circuit.Compact (W)

variable {F : Type} [Field F]

/-- The weight of a point under a point, on `k` coordinates. -/
def both (k : ℕ) (t p : ℕ → F) : F := ∏ b ∈ range k, (t b * p b + (1 - t b) * (1 - p b))
theorem both_mix (k u : ℕ) (t p : ℕ → F) : both k t (FrontProof.mix k u p) = eqZ k t u :=
  prod_congr rfl fun b hb => by by_cases h : u.testBit b <;> simp [FrontProof.mix, mem_range.1 hb, h]

theorem slot_round {Φ : (ℕ → F) → F} (hG : Deg 2 Φ) (t : ℕ → F) (k : ℕ) (p : ℕ → F) :
    ∃ h : F[X], h.natDegree ≤ 2 ∧ (∀ x, cube (fun p => both k t p * Φ p) k (Function.update p k x) = h.eval x) ∧
      (1 - t k) * h.eval 0 + t k * h.eval 1 = cube (fun p => both (k + 1) t p * Φ p) (k + 1) p := by
  choose g hg he using fun u => hG (FrontProof.mix k u p) k
  have key : ∀ x, cube (fun p => both k t p * Φ p) k (Function.update p k x) =
      (∑ u ∈ range (2 ^ k), C (eqZ k t u) * g u).eval x := fun x => by
    simp only [cube, both_mix, eval_finsetSum, eval_mul, eval_C]
    simp only [mix_update, he]
  refine ⟨_, natDegree_sum_le_of_forall_le _ _ fun u _ => (natDegree_C_mul_le _ _).trans (hg u), key, ?_⟩
  have step : ∀ x, cube (fun p => both (k + 1) t p * Φ p) k (Function.update p k x) =
      (t k * x + (1 - t k) * (1 - x)) * cube (fun p => both k t p * Φ p) k (Function.update p k x) := fun x => by
    rw [cube, cube, mul_sum]
    refine sum_congr rfl fun u _ => ?_
    rw [both, prod_range_succ, show FrontProof.mix k u (Function.update p k x) k = x by simp [FrontProof.mix], both]
    ring
  rw [cube_succ, step, step, key, key]
  ring

variable [Algebra (ZMod 8380417) F] (A : Ext F) (P : Digested) (z : ℕ → ℕ → W) (ρ : ℕ → F)
/-- The true claim after all rounds. -/
def last (xs xu : ℕ → F) : F :=
  ∑ m ∈ range 12, P.weight A ρ xs xu m * segExt P z m xs xu -
    524091 * (∑ j ∈ range P.s, eqR P.n xs j) * ∑ m ∈ range 5, P.weight A ρ xs xu m +
    (∑ j ∈ range P.s, eqR P.n xs j) * ∑ k ∈ range 6, P.weight A ρ xs xu (6 + k)

theorem deg_om (i : ℕ) : Deg 1 fun xu : ℕ → F =>
    eqR 8 ρ i * ∏ b ∈ range 8, (1 - xu b + xu b * algebraMap _ F (zeta i ^ 2 ^ b)) := by
  have := (Deg.prod_affine 8 (fun _ => (1 : F)) fun b => algebraMap _ F (zeta i ^ 2 ^ b) - 1).const_mul (eqR 8 ρ i)
  exact fun p k => (this p k).imp fun h hh => ⟨hh.1, fun y => by
    rw [← hh.2]; exact congrArg _ (prod_congr rfl fun b _ => by ring)⟩
theorem deg_weight_xu (xs : ℕ → F) (m : ℕ) : Deg 1 fun xu => P.weight A ρ xs xu m := by
  have side (f : ℕ → Fin 6 → Fin 256 → ZMod 8380417) := Deg.sum (range P.s) fun j _ =>
    (Deg.sum univ fun (k : Fin 6) _ => (Deg.sum univ fun (i : Fin 256) _ =>
      (deg_om ρ i).mul_const (algebraMap _ F (f j k i))).const_mul (A.x ^ k.val)).const_mul (eqR P.n xs j)
  unfold Digested.weight
  dsimp only
  split_ifs
  · exact side _
  · exact (side _).neg
  · exact (((Deg.sum _ fun i _ => deg_om ρ i).neg).mul_const _).mul_const _
theorem deg_weight_xs (xu : ℕ → F) (m : ℕ) : Deg 1 fun xs => P.weight A ρ xs xu m := by
  unfold Digested.weight
  dsimp only
  split_ifs
  · exact Deg.sum _ fun j _ => (Deg.eqZ _ j).mul_const _
  · exact (Deg.sum _ fun j _ => (Deg.eqZ _ j).mul_const _).neg
  · exact Deg.const _ _
theorem deg_last_xu (xs : ℕ → F) : Deg 2 (last A P z ρ xs) :=
  ((Deg.sum _ fun m _ => (deg_weight_xu A P ρ xs m).mul (Deg.sum _ fun _ _ =>
    (Deg.sum _ fun u _ => (Deg.eqZ 8 u).mul_const _).const_mul _)).sub
    (((Deg.sum _ fun m _ => deg_weight_xu A P ρ xs m).const_mul _).mono one_le_two)).add
    (((Deg.sum _ fun k _ => deg_weight_xu A P ρ xs (6 + k)).const_mul _).mono one_le_two)
theorem deg_last_xs (xu : ℕ → F) : Deg 2 fun xs => last A P z ρ xs xu :=
  have set : Deg 1 fun xs : ℕ → F => ∑ j ∈ range P.s, eqR P.n xs j := Deg.sum _ fun j _ => Deg.eqZ _ j
  ((Deg.sum _ fun m _ => (deg_weight_xs A P ρ xu m).mul (Deg.sum _ fun j _ => (Deg.eqZ _ j).mul_const _)).sub
    ((set.const_mul _).mul (Deg.sum _ fun m _ => deg_weight_xs A P ρ xu m))).add
    (set.mul (Deg.sum _ fun k _ => deg_weight_xs A P ρ xu (6 + k)))

/-- The factor of segment `m` in slot `j` at place `i` of the transform. -/
def fac (j : ℕ) (i : Fin 256) (m : ℕ) : F :=
  let side (f : Fin 6 → ZMod 8380417) : F :=
    if j < P.s then ∑ k : Fin 6, A.x ^ k.val * algebraMap _ F (f k) else 0
  if h : m < 5 then side fun k => P.A j k ⟨m, h⟩ i else if m = 5 then -side fun k => P.t j k i
  else -algebraMap (ZMod 8380417) F 32⁻¹ * A.x ^ (m - 6)
/-- The six rows of slot `j` at place `i`, as one element. -/
def rows (j : ℕ) (i : Fin 256) : F :=
  let set : F := if j < P.s then 1 else 0
  ∑ u ∈ range 256, algebraMap _ F (zeta i) ^ u *
    (∑ m ∈ range 12, fac A P j i m * (if j < P.all.used then (seg (Decode.blk (z j)) m u : F) else 0) -
      524091 * set * ∑ m ∈ range 5, fac A P j i m + set * ∑ k ∈ range 6, fac A P j i (6 + k))

theorem pick {n j a : ℕ} (hj : j < 2 ^ n) (ha : a ≤ 2 ^ n) (w : ℕ → F) :
    ∑ k ∈ range a, eqR n (FrontProof.mix n j 0) k * w k = if j < a then w j else 0 := by
  rw [sum_congr rfl fun k hk => by rw [show eqR n _ k = _ from eqZ_mix hj ((mem_range.1 hk).trans_le ha) 0]]
  simp

theorem weight_bool (hs : P.s ≤ 2 ^ P.n) {j u : ℕ} (hj : j < 2 ^ P.n) (hu : u < 256) (m : ℕ) :
    P.weight A ρ (FrontProof.mix P.n j 0) (FrontProof.mix 8 u 0) m =
      ∑ i : Fin 256, eqR 8 ρ i * algebraMap _ F (zeta i) ^ u * fac A P j i m := by
  have om (i : ℕ) : ∏ b ∈ range 8, (1 - FrontProof.mix 8 u 0 b + FrontProof.mix 8 u 0 b * algebraMap _ F (zeta i ^ 2 ^ b)) =
      algebraMap _ F (zeta i) ^ u := by
    simp only [map_pow]
    exact pw_mix (m := 8) hu _
  have side (f : Fin 6 → Fin 256 → ZMod 8380417) (a : Fin 256 → F) :
      (if j < P.s then ∑ k : Fin 6, A.x ^ k.val * ∑ i, a i * algebraMap _ F (f k i) else 0) =
      ∑ i, a i * if j < P.s then ∑ k : Fin 6, A.x ^ k.val * algebraMap _ F (f k i) else 0 := by
    split_ifs
    · simp only [mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => by ring
    · simp
  unfold Digested.weight fac
  simp only [om, pick hj hs]
  by_cases h1 : m < 5
  · simp only [dif_pos h1]
    exact side (fun k => P.A j k ⟨m, h1⟩) _
  by_cases h2 : m = 5
  · simp only [dif_neg h1, if_pos h2, mul_neg, sum_neg_distrib]
    exact congrArg Neg.neg (side (P.t j) _)
  · simp only [dif_neg h1, if_neg h2]
    rw [sum_range, neg_mul, neg_mul, sum_mul, sum_mul, ← sum_neg_distrib]
    exact sum_congr rfl fun i _ => by ring

theorem gather (e a : Fin 256 → F) (c : Fin 256 → ℕ → F) (x : ℕ → F) (σ : F) :
    ∑ m ∈ range 12, (∑ i, e i * a i * c i m) * x m - 524091 * σ * ∑ m ∈ range 5, ∑ i, e i * a i * c i m +
      σ * ∑ k ∈ range 6, ∑ i, e i * a i * c i (6 + k) =
    ∑ i, e i * (a i * (∑ m ∈ range 12, c i m * x m - 524091 * σ * ∑ m ∈ range 5, c i m + σ * ∑ k ∈ range 6, c i (6 + k))) := by
  simp only [sum_mul]
  rw [sum_comm, sum_comm (s := range 5), sum_comm (s := range 6), mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [mul_assoc, ← mul_sum]
  ring

theorem last_bool (hs : P.s ≤ 2 ^ P.n) {j : ℕ} (hj : j < 2 ^ P.n) :
    cube (last A P z ρ (FrontProof.mix P.n j 0)) 8 0 = ∑ i : Fin 256, eqR 8 ρ i * rows A P z j i := by
  simp only [rows, mul_sum (s := range 256)]
  rw [sum_comm, cube]
  refine sum_congr rfl fun u hu => ?_
  have hu : u < 256 := mem_range.1 hu
  have set : ∑ k ∈ range P.s, eqR P.n (FrontProof.mix P.n j 0) k = if j < P.s then (1 : F) else 0 := by
    simpa using pick hj hs fun _ => (1 : F)
  have ext (m : ℕ) : segExt P z m (FrontProof.mix P.n j 0) (FrontProof.mix 8 u 0) =
      if j < P.all.used then (seg (Decode.blk (z j)) m u : F) else 0 := by
    rw [segExt, sum_eqZ_mix hj]
    exact sum_eqZ_mix (n := 8) hu _ _
  simp only [last, set, ext, weight_bool A P ρ hs hj hu]
  exact gather _ _ _ _ _

/-- The gap of row `k` of slot `j` at place `i`. -/
def rowGap (j : ℕ) (i : Fin 256) (k : ℕ) : ZMod 8380417 := let L := Decode.blk (z j); if hk : k < 6 then
  ∑ m : Fin 5, P.A j ⟨k, hk⟩ m i * transform (fun u => Decode.Z L m u - 524091) i -
    P.t j ⟨k, hk⟩ i * transform (fun u => Decode.plane L 250 u - Decode.plane L 251 u) i -
    32⁻¹ * transform (fun u => Decode.yv L k u + 1) i else 0
theorem rows_eq {j : ℕ} (hj : j < P.s) (i : Fin 256) :
    rows A P z j i = ∑ k ∈ range 6, algebraMap _ F (rowGap P z j i k) * A.x ^ k := by
  let L := Decode.blk (z j)
  have q0 : (8380416 : F) = -1 := by
    rw [eq_neg_iff_add_eq_zero, ← map_ofNat (algebraMap (ZMod 8380417) F), ← map_one (algebraMap (ZMod 8380417) F),
      ← map_add, show (8380416 + 1 : ZMod 8380417) = 0 from rfl, map_zero]
  have tr (a : ZMod 8380417) (f : ℕ → ℤ) : algebraMap _ F (a * transform f i) =
      ∑ u ∈ range 256, algebraMap _ F (zeta i) ^ u * (algebraMap _ F a * (f u : F)) := by
    simp only [Flat.transform_form, map_mul, map_sum, map_pow, map_intCast, mul_sum]
    exact sum_congr rfl fun u _ => by ring
  have one (k : ℕ) (hk : k < 6) : algebraMap _ F (rowGap P z j i k) * A.x ^ k =
      ∑ u ∈ range 256, algebraMap _ F (zeta i) ^ u * ((∑ m : Fin 5, algebraMap _ F (P.A j ⟨k, hk⟩ m i) *
        ((Decode.Z L m u : F) - 524091) - algebraMap _ F (P.t j ⟨k, hk⟩ i) * ((Decode.plane L 250 u : F) - (Decode.plane L 251 u : F)) -
        algebraMap (ZMod 8380417) F 32⁻¹ * ((Decode.yv L k u : F) + 1)) * A.x ^ k) := by
    simp only [rowGap, dif_pos hk, map_sub, map_sum, tr]
    rw [sum_comm, ← sum_sub_distrib, ← sum_sub_distrib, sum_mul]
    refine sum_congr rfl fun u _ => ?_
    rw [← mul_sum]
    push_cast
    ring
  rw [sum_range (n := 6), sum_congr rfl fun (k : Fin 6) _ => one k k.2, sum_comm, rows]
  refine sum_congr rfl fun u _ => ?_
  rw [← mul_sum]
  congr 1
  simp only [if_pos hj, if_pos (hj.trans_le ((Nat.le_add_right _ _).trans P.all.le_used)), sum_range_succ, sum_range_zero, fac, seg, Fin.sum_univ_succ,
    Fin.sum_univ_zero, Nat.reduceLT, Nat.reduceEqDiff, Nat.reduceSub, Nat.reduceAdd, dif_pos, dif_neg, if_true, if_false,
    not_false_eq_true, Fin.val_zero, Fin.val_succ, Int.cast_add, Int.cast_mul, Int.cast_ofNat, q0, L]
  simp
  ring
theorem ring_iff (j : ℕ) : P.Ring j (z j) ↔ ∀ (i : Fin 256), ∀ k < 6, rowGap P z j i k = 0 := by
  have inv : (32 : ZMod 8380417) * 32⁻¹ = 1 := mul_inv_cancel₀ (by decide)
  refine ⟨fun h i k hk => ?_, fun h k i => ?_⟩
  · have := h ⟨k, hk⟩ i
    simp only [rowGap, dif_pos hk]
    linear_combination 32⁻¹ * this - inv * (∑ m : Fin 5, P.A j ⟨k, hk⟩ m i * transform (fun u => Decode.Z (Decode.blk (z j)) m u - 524091) i -
      P.t j ⟨k, hk⟩ i * transform (fun u => Decode.plane (Decode.blk (z j)) 250 u - Decode.plane (Decode.blk (z j)) 251 u) i)
  · have h0 := h i k k.2
    simp only [rowGap, dif_pos k.2] at h0
    intro L
    rw [sub_eq_zero.1 h0, ← mul_assoc, inv, one_mul]
theorem rows_ne (hA : A.Ok 8380417 6) {j : ℕ} (hj : j < P.s) (h : ¬ P.Ring j (z j)) : ∃ i, rows A P z j i ≠ 0 := by
  by_contra hn
  exact h ((ring_iff P z j).2 fun i => indep hA _ (rows_eq A P z hj i ▸ not_not.1 fun hh => hn ⟨i, hh⟩))

end Aggregate.Flat.DigestRing
