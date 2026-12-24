import GyreHelped.Engine.Proof.Circuit.LaneVal
import GyreHelped.Engine.Proof.Circuit.LaneAlg
/-! # One lane of the circuit, round by round

On one lane, along answers whose earlier rounds agree with the lane's own values, each round of the circuit shows the
values that the lane's draws give: an opened show its true value, a kept show its true value less its mask. This file names
those values (`bv` for a bit, `tv` for a trit, `tvSum` to `tvE` for the kept and opened values) and proves it round by round
(`step1` to `step13`, `outputs`). The answers at other lanes do not enter. -/
noncomputable section
namespace GyreHelped.Engine.Circuit
open Classical Finset Function Common
open Ahead (BitPlace TritPlace value)
open Gyre.Circuit (root)

/-! ## The values of one lane -/

section Values
variable (z : ℕ → Fq)
/-- A bit of the lane: 1 if its fresh value is the root of its square, 0 if it is the other root. -/
def bv (p : BitPlace) : Fq := if fresh z (.bit p) = root (fresh z (.bit p) * fresh z (.bit p)) then 1 else 0
/-- The bit as a truth value. -/
def bb (p : BitPlace) : Bool := decide (fresh z (.bit p) = root (fresh z (.bit p) * fresh z (.bit p)))
/-- A trit of the lane. -/
def tv (p : TritPlace) : Fq :=
  if fresh z (.trit p) = cubeRoot (fresh z (.trit p) * (fresh z (.trit p) * fresh z (.trit p))) then 0
  else if fresh z (.trit p) = Gyre.Circuit.ω * cubeRoot (fresh z (.trit p) * (fresh z (.trit p) * fresh z (.trit p))) then 1
  else -1
/-- The range test's two sums of a candidate. -/
def tvSum (c : Cand) (h : Fin 2) : Fq :=
  if h = 0 then 296 + ((List.finRange 23).map fun b => if 13 ≤ b.val then bv z (c.bit b) else 0).sum
  else 941781 + 13 + ((List.finRange 23).map fun b => (if 13 ≤ b.val then 1 else -1) * bv z (c.bit b)).sum
/-- A test's `τ'² (2 a₀ + 3 β₀)`. -/
def tvTestA (t : TestPlace) : Fq := fresh z (.test t) * fresh z (.test t) *
  (2 * fresh z (.bit (.test t.1 t.2)) + 3 * root (fresh z (.bit (.test t.1 t.2)) * fresh z (.bit (.test t.1 t.2))))
/-- A candidate's coin times a sum. -/
def tvTimes (c : Cand) (h : Fin 2) : Fq := fresh z (.cand c) * tvSum z c h
/-- The mask `m` of coefficient `i`. -/
def tvM (i : Fin (5 * 256)) : Fq := tv z (.m i 0) + 3 * tv z (.m i 1) +
  ((List.finRange 6).map fun b => 9 * 2 ^ b.val * bv z (.m i b)).sum - 288
/-- `m'` of coefficient `k`. -/
def tvM' (k : NK) : Fq := tv z (.m' k 0) + 3 * tv z (.m' k 1) + 9 * bv z (.m' k) - 5
/-- `u` of coefficient `k`. -/
def tvU (k : NK) : Fq := ((List.finRange 4).map fun b => 2 ^ b.val * bv z (.u k b)).sum
variable (f : Fin (5 * 256) → Fin 1292) (g : Fin (6 * 256) → Fin 1550)
/-- The sums of round 5 for the picks `f` and `g`: `ξ`, `R` and `y₀ - m`. -/
def tvVal : N5 → Fq
  | .inl i => ((List.finRange 23).map fun b => 2 ^ b.val * bv z (.xi (f i) b)).sum
  | .inr (.inl k) => ((List.finRange 23).map fun b => 2 ^ b.val * bv z (.r (g k) b)).sum
  | .inr (.inr i) => ((List.finRange 23).map fun b => if 3 ≤ b.val then 2 ^ (b.val - 3) * bv z (.xi (f i) b) else 0).sum -
      523776 - tvM z i
/-- `D`. -/
def tvD (A : Mat) (k : NK) : Fq := 16 * Gyre.Circuit.matAct A (fun i => tvVal z f g (.inr (.inr i))) k -
  tvVal z f g (.inr (.inl k)) + 16 * tvM' z k + tvU z k + 16 * 261888
/-- The bits of `R` of coefficient `k`. -/
def rBits (k : NK) : Fin 23 → Bool := fun b => bb z (.r (g k) b)
/-- The bits of `u` of coefficient `k`. -/
def uBits (k : NK) : Fin 4 → Bool := fun b => bb z (.u k b)
/-- The forms of the character tests. -/
def tvForm (A : Mat) (j : Fin 3) (k : NK) : Fq := formsOf (rBits z g k) (uBits z k) (tvD z f g A k) j
/-- The opened value of a character test. -/
def tvTest (A : Mat) (j : Fin 3) (k : NK) : Fq := tvTestA z (k, j) * tvForm z f g A j k
/-- `E`. -/
def tvE (A : Mat) (k : NK) : Fq := ((List.finRange 4).map fun i => 2 ^ i.val * bv z (.r (g k) ⟨i.val, by omega⟩)).sum - tvU z k -
  (sqBit (tvForm z f g A 1 k) : Fq) + 16 * (sqBit (tvForm z f g A 2 k) : Fq)
end Values

/-! ## Rounds 1 to 4 -/

section Early
variable {κ : ℕ} (z : ℕ → Fq) (an : Ans κ) (s : Fin κ)

/-- What round 1 shows on the lane. -/
def ideal1 : N1 → Fq
  | .inl p => fresh z (.bit p) * fresh z (.bit p)
  | .inr (.inl p) => fresh z (.trit p) * fresh z (.trit p) - mask κ z (.tritSq p)
  | .inr (.inr t) => fresh z (.test t) * fresh z (.test t) - mask κ z (.testSq t)
/-- What round 2 shows on the lane. -/
def ideal2 : N2 → Fq
  | .inl p => fresh z (.trit p) * (fresh z (.trit p) * fresh z (.trit p))
  | .inr (.inl (c, h)) => tvSum z c h - mask κ z (.sum c h)
  | .inr (.inr t) => tvTestA z t - mask κ z (.testA t)

theorem step1 (n : N1) : (sh1 (κ := κ) z n).value = ideal1 (κ := κ) z n := by
  rcases n with p | p | t <;> simp only [sh1, ideal1, value_prodShow, value_prodKept]

/-- What round 3 shows on the lane. -/
def ideal3 (n : N3) : Fq := tvTimes z n.1 n.2 - mask κ z (.times n.1 n.2)
/-- What round 4 shows on the lane: the range products. -/
def ideal4 (c : Cand) : Fq := tvTimes z c 0 * tvTimes z c 1

variable {z an s}
theorem a2_eq (h1 : ∀ n, an.o1 n s = ideal1 (κ := κ) z n) (p : TritPlace) :
    a2 (prj s) z an p = fresh z (.trit p) * fresh z (.trit p) := by
  rw [a2, kept_prj, h1]; simp only [ideal1]; ring
theorem tt2_eq (h1 : ∀ n, an.o1 n s = ideal1 (κ := κ) z n) (t : TestPlace) :
    tt2 (prj s) z an t = fresh z (.test t) * fresh z (.test t) := by
  rw [tt2, kept_prj, h1]; simp only [ideal1]; ring
theorem beta_eq (h1 : ∀ n, an.o1 n s = ideal1 (κ := κ) z n) (p : BitPlace) :
    beta an p s = root (fresh z (.bit p) * fresh z (.bit p)) := by
  rw [beta, h1]; exact sqRoot_mul _
theorem val_bitL (h1 : ∀ n, an.o1 n s = ideal1 (κ := κ) z n) {p : BitPlace} (hp : fresh z (.bit p) ≠ 0) (w : Fin κ → Fq) :
    (bitL z an p w).val s = w s * bv z p := by
  rw [bitL, val_bitLin, dlt, Pi.inv_apply, beta_eq h1, bit_eval hp, bv]
  split_ifs <;> ring
theorem sum_rotate {X : Type} (l : List X) (n : ℕ) (f : X → Fq) : ((l.rotate n).map f).sum = (l.map f).sum :=
  ((List.rotate_perm l n).map f).sum_eq
theorem val_sums (h1 : ∀ n, an.o1 n s = ideal1 (κ := κ) z n) (hz : ∀ p, fresh z (.bit p) ≠ 0) (c : Cand) (h : Fin 2) :
    (sums z an c h).val s = tvSum z c h := by
  unfold sums tvSum
  split_ifs
  · simp only [Lin.val_add, Lin.val_ofPub, Lin.val_total, Lin.val_ite, val_bitL h1 (hz _), Lin.val_zero, Pi.ofNat_apply,
      Pi.one_apply, one_mul]
  · simp only [Lin.val_add, Lin.val_ofPub, Lin.val_total, val_bitL h1 (hz _), Pi.ofNat_apply, Pi.add_apply]
    rw [sum_rotate]
    congr 1

/-- A name of round 2 that keeps a sum is in the round once there are two lanes or more. -/
theorem mem_l2_sum (hκ : κ ≠ 1) (c : Cand) (h : Fin 2) : (Sum.inr (Sum.inl (c, h)) : N2) ∈ l2 κ := by
  simp only [l2, hκ, if_false, List.mem_append]
  exact .inl (.inr (mem_pairs (fun c h => (Sum.inr (Sum.inl (c, h)) : N2)) c h))
theorem mem_l2_cube (p : TritPlace) : (Sum.inl p : N2) ∈ l2 κ := by
  simp only [l2, List.mem_append]
  exact .inl (.inl (List.mem_map_of_mem (mem_tritList p)))
theorem mem_l2_test (t : TestPlace) : (Sum.inr (Sum.inr t) : N2) ∈ l2 κ := by
  simp only [l2, List.mem_append]
  exact .inr (List.mem_map_of_mem (mem_testList t))

theorem step2 (h1 : ∀ n, an.o1 n s = ideal1 (κ := κ) z n) (hz : ∀ p, fresh z (.bit p) ≠ 0) (n : N2) :
    (sh2 (prj s) z an n).value = ideal2 (κ := κ) z n := by
  rcases n with p | ⟨c, h⟩ | t
  · simp only [sh2, ideal2, value_prodShow, a2_eq h1]
  · simp only [sh2, ideal2, value_keepShow, val_sums h1 hz]
  · simp only [sh2, ideal2, value_prodKept, tt2_eq h1, tvTestA]
    simp only [map_add, map_smul, LinearMap.coe_proj, Function.eval, Pi.smul_apply, smul_eq_mul, beta_eq h1]
    first | done | ring

theorem sumH_eq (h1 : ∀ n, an.o1 n s = ideal1 (κ := κ) z n) (h2 : ∀ n ∈ l2 κ, an.o2 n s = ideal2 (κ := κ) z n)
    (hz : ∀ p, fresh z (.bit p) ≠ 0) (c : Cand) (h : Fin 2) : sumH (prj s) z an c h = tvSum z c h := by
  rw [sumH, sumVal_prj]
  split_ifs with hκ
  · exact val_sums h1 hz c h
  · rw [h2 _ (mem_l2_sum hκ c h)]
    simp only [ideal2]; ring

theorem step3 (h1 : ∀ n, an.o1 n s = ideal1 (κ := κ) z n) (h2 : ∀ n ∈ l2 κ, an.o2 n s = ideal2 (κ := κ) z n)
    (hz : ∀ p, fresh z (.bit p) ≠ 0) (n : N3) : (sh3 (prj s) z an n).value = ideal3 (κ := κ) z n := by
  simp only [sh3, ideal3, value_prodKept, sumH_eq h1 h2 hz, tvTimes]

theorem timesH_eq (h3 : ∀ n, an.o3 n s = ideal3 (κ := κ) z n) (c : Cand) (h : Fin 2) :
    timesH (prj s) z an c h = tvTimes z c h := by
  rw [timesH, kept_prj, h3]; simp only [ideal3]; ring
theorem step4 (h3 : ∀ n, an.o3 n s = ideal3 (κ := κ) z n) (c : Cand) : (sh4 (prj s) z an c).value = ideal4 z c := by
  simp only [sh4, ideal4, value_prodShow, timesH_eq h3]
end Early

/-! ## Rounds 5 and 6 -/

section Mid
variable {κ : ℕ} {z : ℕ → Fq} {an : Ans κ} {s : Fin κ} {f : Fin (5 * 256) → Fin 1292} {g : Fin (6 * 256) → Fin 1550}

theorem val_xBit (h1 : ∀ n, an.o1 n s = ideal1 (κ := κ) z n) (hz : ∀ p, fresh z (.bit p) ≠ 0) (hX : ∀ i, pickX an s i = f i)
    (i : Fin (5 * 256)) (b : Fin 23) (w : Fin κ → Fq) : (xBit z an i b w).val s = w s * bv z (.xi (f i) b) := by
  rw [xBit, val_pickedLin, hX]
  simp only [Cand.bit, dlt, Pi.inv_apply]
  rw [beta_eq h1, bit_eval (hz _), bv]
  split_ifs <;> ring
theorem val_rBit (h1 : ∀ n, an.o1 n s = ideal1 (κ := κ) z n) (hz : ∀ p, fresh z (.bit p) ≠ 0) (hR : ∀ k, pickR an s k = g k)
    (k : NK) (b : Fin 23) (w : Fin κ → Fq) : (rBit z an k b w).val s = w s * bv z (.r (g k) b) := by
  rw [rBit, val_pickedLin, hR]
  simp only [Cand.bit, dlt, Pi.inv_apply]
  rw [beta_eq h1, bit_eval (hz _), bv]
  split_ifs <;> ring
theorem val_tritL (h1 : ∀ n, an.o1 n s = ideal1 (κ := κ) z n) (h2 : ∀ n ∈ l2 κ, an.o2 n s = ideal2 (κ := κ) z n)
    {p : TritPlace} (hp : fresh z (.trit p) ≠ 0) (w : Fin κ → Fq) : (tritL (prj s) z an p w).val s = w s * tv z p := by
  rw [tritL, val_tritLin, a2_eq h1]
  have e : an.o2 (.inl p) s = fresh z (.trit p) * (fresh z (.trit p) * fresh z (.trit p)) := by
    rw [h2 _ (mem_l2_cube p)]; rfl
  simp only [e]
  rw [trit_eval hp, tv]
theorem val_mLin (h1 : ∀ n, an.o1 n s = ideal1 (κ := κ) z n) (h2 : ∀ n ∈ l2 κ, an.o2 n s = ideal2 (κ := κ) z n)
    (hz : ∀ p, fresh z (.bit p) ≠ 0) (ht : ∀ p, fresh z (.trit p) ≠ 0) (i : Fin (5 * 256)) :
    (mLin (prj s) z an i).val s = tvM z i := by
  rw [mLin, Lin.val_add, Lin.val_add, Lin.val_add, val_tritL h1 h2 (ht _), val_tritL h1 h2 (ht _), Lin.val_total, Lin.val_ofPub,
    tvM]
  simp only [val_bitL h1 (hz _), Pi.one_apply, Pi.ofNat_apply, Pi.pow_apply, Pi.mul_apply, Pi.neg_apply, one_mul]
  ring
theorem val_vals (h1 : ∀ n, an.o1 n s = ideal1 (κ := κ) z n) (h2 : ∀ n ∈ l2 κ, an.o2 n s = ideal2 (κ := κ) z n)
    (hz : ∀ p, fresh z (.bit p) ≠ 0) (ht : ∀ p, fresh z (.trit p) ≠ 0) (hX : ∀ i, pickX an s i = f i)
    (hR : ∀ k, pickR an s k = g k) (n : N5) : (vals (prj s) z an n).val s = tvVal z f g n := by
  rcases n with i | k | i
  · simp only [vals, tvVal, Lin.val_total, val_xBit h1 hz hX, Pi.pow_apply, Pi.ofNat_apply]
  · simp only [vals, tvVal, Lin.val_total, val_rBit h1 hz hR, Pi.pow_apply, Pi.ofNat_apply]
  · simp only [vals, tvVal, Lin.val_sub, Lin.val_add, Lin.val_total, Lin.val_ofPub, val_mLin h1 h2 hz ht, Lin.val_ite,
      val_xBit h1 hz hX, Lin.val_zero, Pi.pow_apply, Pi.ofNat_apply, Pi.neg_apply]
    ring

/-- What round 5 shows on the lane. -/
def ideal5 (z : ℕ → Fq) (f : Fin (5 * 256) → Fin 1292) (g : Fin (6 * 256) → Fin 1550) (n : N5) : Fq :=
  tvVal z f g n - mask κ z (vmask n)
theorem step5 (h1 : ∀ n, an.o1 n s = ideal1 (κ := κ) z n) (h2 : ∀ n ∈ l2 κ, an.o2 n s = ideal2 (κ := κ) z n)
    (hz : ∀ p, fresh z (.bit p) ≠ 0) (ht : ∀ p, fresh z (.trit p) ≠ 0) (hX : ∀ i, pickX an s i = f i)
    (hR : ∀ k, pickR an s k = g k) (n : N5) : (sh5 (prj s) z an n).value = ideal5 (κ := κ) z f g n := by
  rw [sh5, value_keepShow, val_vals h1 h2 hz ht hX hR, ideal5]

/-- A sum's value on the lane, once the sum is the true value and, with more lanes, its kept result is too. -/
theorem sumVal_eq {x : Lin κ Fq} {r : Fq} {o : Fin κ → Fq} {v : Fq} (hv : x.val s = v) (hk : κ ≠ 1 → r + o s = v) :
    sumVal (prj s) x r o = v := by
  rw [sumVal_prj]; split_ifs with h
  exacts [hv, hk h]

theorem vals_eq (h1 : ∀ n, an.o1 n s = ideal1 (κ := κ) z n) (h2 : ∀ n ∈ l2 κ, an.o2 n s = ideal2 (κ := κ) z n)
    (h5 : ∀ n ∈ l5 κ, an.o5 n s = ideal5 (κ := κ) z f g n)
    (hz : ∀ p, fresh z (.bit p) ≠ 0) (ht : ∀ p, fresh z (.trit p) ≠ 0) (hX : ∀ i, pickX an s i = f i)
    (hR : ∀ k, pickR an s k = g k) (n : N5) :
    sumVal (prj s) (vals (prj s) z an n) (mask κ z (vmask n)) (an.o5 n) = tvVal z f g n := by
  refine sumVal_eq (val_vals h1 h2 hz ht hX hR n) fun hκ => ?_
  rw [h5 n (by
    rcases n with i | k | i <;> simp [l5, hκ])]
  simp only [ideal5]; ring
theorem xiH_eq (h1 : ∀ n, an.o1 n s = ideal1 (κ := κ) z n) (h2 : ∀ n ∈ l2 κ, an.o2 n s = ideal2 (κ := κ) z n)
    (h5 : ∀ n ∈ l5 κ, an.o5 n s = ideal5 (κ := κ) z f g n)
    (hz : ∀ p, fresh z (.bit p) ≠ 0) (ht : ∀ p, fresh z (.trit p) ≠ 0) (hX : ∀ i, pickX an s i = f i)
    (hR : ∀ k, pickR an s k = g k) (i : Fin (5 * 256)) : xiH (prj s) z an i = tvVal z f g (.inl i) :=
  vals_eq h1 h2 h5 hz ht hX hR (.inl i)
theorem RH_eq (h1 : ∀ n, an.o1 n s = ideal1 (κ := κ) z n) (h2 : ∀ n ∈ l2 κ, an.o2 n s = ideal2 (κ := κ) z n)
    (h5 : ∀ n ∈ l5 κ, an.o5 n s = ideal5 (κ := κ) z f g n)
    (hz : ∀ p, fresh z (.bit p) ≠ 0) (ht : ∀ p, fresh z (.trit p) ≠ 0) (hX : ∀ i, pickX an s i = f i)
    (hR : ∀ k, pickR an s k = g k) (k : NK) : RH (prj s) z an k = tvVal z f g (.inr (.inl k)) :=
  vals_eq h1 h2 h5 hz ht hX hR (.inr (.inl k))
theorem shortH_eq (h1 : ∀ n, an.o1 n s = ideal1 (κ := κ) z n) (h2 : ∀ n ∈ l2 κ, an.o2 n s = ideal2 (κ := κ) z n)
    (h5 : ∀ n ∈ l5 κ, an.o5 n s = ideal5 (κ := κ) z f g n)
    (hz : ∀ p, fresh z (.bit p) ≠ 0) (ht : ∀ p, fresh z (.trit p) ≠ 0) (hX : ∀ i, pickX an s i = f i)
    (hR : ∀ k, pickR an s k = g k) (i : Fin (5 * 256)) : shortH (prj s) z an i = tvVal z f g (.inr (.inr i)) :=
  vals_eq h1 h2 h5 hz ht hX hR (.inr (.inr i))

theorem step6 (A : Mat) (h1 : ∀ n, an.o1 n s = ideal1 (κ := κ) z n) (h2 : ∀ n ∈ l2 κ, an.o2 n s = ideal2 (κ := κ) z n)
    (h5 : ∀ n ∈ l5 κ, an.o5 n s = ideal5 (κ := κ) z f g n)
    (hz : ∀ p, fresh z (.bit p) ≠ 0) (ht : ∀ p, fresh z (.trit p) ≠ 0) (hX : ∀ i, pickX an s i = f i)
    (hR : ∀ k, pickR an s k = g k) (k : NK) : (sh6 (prj s) A z an k).value = tvD z f g A k := by
  have hs : shortH (prj s) z an = fun i => tvVal z f g (.inr (.inr i)) := funext (shortH_eq h1 h2 h5 hz ht hX hR)
  rw [sh6, value_toShow, dLin, Lin.val_add, Lin.val_add, Lin.val_add, Lin.val_smul, Lin.val_ofHeld, Lin.val_ofPub, hs,
    RH_eq h1 h2 h5 hz ht hX hR, m'Lin, uLin, Lin.val_add, Lin.val_add, Lin.val_add, val_tritL h1 h2 (ht _), val_tritL h1 h2 (ht _),
    val_bitL h1 (hz _), Lin.val_ofPub, Lin.val_total, tvD, tvM', tvU]
  simp only [val_bitL h1 (hz _), smul_eq_mul, Pi.one_apply, Pi.ofNat_apply, Pi.pow_apply, Pi.mul_apply, Pi.neg_apply, one_mul]
  ring
end Mid

/-! ## Rounds 7 to 13 -/

/-- A wrap test's form, as a sum over its six bits. -/
theorem wrapForm_eq_sum (τ : ℕ) (rb : Fin 23 → Bool) (lo : ℕ) (hlo : lo + 6 ≤ 23) (c : ℕ) :
    wrapForm τ (six rb lo) c = ((table τ 4 + c : ℕ) : Fq) +
      ((List.finRange 6).map fun i : Fin 6 => (table τ (column i.val) : Fq) * (if rb ⟨lo + i.val, by omega⟩ then 1 else 0)).sum := by
  rw [wrapForm]
  congr 1
  rw [← Fin.sum_univ_def, Finset.sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [testBit_six rb lo i i.2 (by omega)]
  split_ifs <;> simp

section Late
variable {κ : ℕ} {z : ℕ → Fq} {an : Ans κ} {s : Fin κ} {f : Fin (5 * 256) → Fin 1292} {g : Fin (6 * 256) → Fin 1550}
  {A : Mat} {step : Fin 3 → Fq → Fq → Fq → Fq}

theorem bv_r (k : NK) (b : Fin 23) : bv z (.r (g k) b) = if rBits z g k b then 1 else 0 := by
  simp only [bv, rBits, bb, decide_eq_true_eq]
theorem bv_u (k : NK) (b : Fin 4) : bv z (.u k b) = if uBits z k b then 1 else 0 := by
  simp only [bv, uBits, bb, decide_eq_true_eq]

theorem val_form0 (h1 : ∀ n, an.o1 n s = ideal1 (κ := κ) z n) (hz : ∀ p, fresh z (.bit p) ≠ 0)
    (hR : ∀ k, pickR an s k = g k) (h6 : ∀ k, an.o6 k s = tvD z f g A k) (k : NK) :
    (form0 z an k).val s = tvForm z f g A 0 k := by
  simp only [form0, Lin.val_add, Lin.val_ofPub, val_rBit h1 hz hR, Lin.val_total, tau0, th0, h6, tvForm, formsOf_zero]
  rw [wrapForm_eq_sum _ _ 11 (by norm_num), carry0_eq]
  simp only [bv_r]
  congr 1
  rcases Nat.mod_two_eq_zero_or_one (theta (tvD z f g A k)) with h | h
  · simp only [h, zero_ne_one, if_false, Nat.sub_zero, Nat.cast_zero, zero_mul, add_zero]
  · by_cases hb : rBits z g k 10 = true <;> simp [h, hb, bitNat] <;> push_cast <;> ring
end Late

/-! ## Rounds 7 to 13, after the form of test 0 -/

/-- The low three bits and bit 3 of `R mod 16`. -/
theorem mod16_bits (rb : Fin 23 → Bool) : value rb % 16 % 8 = bitNat rb 0 + 2 * bitNat rb 1 + 4 * bitNat rb 2 ∧
    value rb % 16 / 8 = bitNat rb 3 := by
  have hy := bitNat_le rb
  have y0 := hy 0; have y1 := hy 1; have y2 := hy 2; have y3 := hy 3; have y4 := hy 4; have y5 := hy 5
  have y6 := hy 6; have y7 := hy 7; have y8 := hy 8; have y9 := hy 9; have y10 := hy 10; have y11 := hy 11
  have y12 := hy 12; have y13 := hy 13; have y14 := hy 14; have y15 := hy 15; have y16 := hy 16; have y17 := hy 17
  have y18 := hy 18; have y19 := hy 19; have y20 := hy 20; have y21 := hy 21; have y22 := hy 22
  rw [value_eq]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reducePow]
  omega
/-- The value of four bits, its low three bits and bit 3. -/
theorem value4 (ub : Fin 4 → Bool) : value ub % 8 = (if ub 0 then 1 else 0) + 2 * (if ub 1 then 1 else 0) +
    4 * (if ub 2 then 1 else 0) ∧ value ub / 8 = (if ub 3 then 1 else 0) := by
  simp only [value, Fin.sum_univ_four]
  cases ub 0 <;> cases ub 1 <;> cases ub 2 <;> cases ub 3 <;> simp

section Tail
variable {κ : ℕ} {z : ℕ → Fq} {an : Ans κ} {s : Fin κ} {f : Fin (5 * 256) → Fin 1292} {g : Fin (6 * 256) → Fin 1550}
  {A : Mat} {step : Fin 3 → Fq → Fq → Fq → Fq}

theorem bv_r_nat (k : NK) (b : Fin 23) : bv z (.r (g k) b) = ((bitNat (rBits z g k) b.val : ℕ) : Fq) := by
  rw [bitNat, dif_pos b.2, bv_r]; split_ifs <;> simp
theorem bv_u_nat (k : NK) (b : Fin 4) : bv z (.u k b) = ((if uBits z k b then 1 else 0 : ℕ) : Fq) := by
  rw [bv_u]; split_ifs <;> simp

theorem testAH_eq (h2 : ∀ n ∈ l2 κ, an.o2 n s = ideal2 (κ := κ) z n) (t : TestPlace) : testAH (prj s) z an t = tvTestA z t := by
  rw [testAH, kept_prj, h2 _ (mem_l2_test t)]; simp only [ideal2]; ring

theorem step7 (h1 : ∀ n, an.o1 n s = ideal1 (κ := κ) z n) (hz : ∀ p, fresh z (.bit p) ≠ 0)
    (hR : ∀ k, pickR an s k = g k) (h6 : ∀ k, an.o6 k s = tvD z f g A k) (k : NK) :
    (sh7 (prj s) z an k).value = tvForm z f g A 0 k - mask κ z (.form 0 k) := by
  rw [sh7, value_keepShow, val_form0 h1 hz hR h6]

theorem form0_eq (h1 : ∀ n, an.o1 n s = ideal1 (κ := κ) z n) (hz : ∀ p, fresh z (.bit p) ≠ 0)
    (hR : ∀ k, pickR an s k = g k) (h6 : ∀ k, an.o6 k s = tvD z f g A k)
    (h7 : ∀ k ∈ lS κ, an.o7 k s = tvForm z f g A 0 k - mask κ z (.form 0 k)) (k : NK) :
    sumVal (prj s) (form0 z an k) (mask κ z (.form 0 k)) (an.o7 k) = tvForm z f g A 0 k :=
  sumVal_eq (val_form0 h1 hz hR h6 k) fun hκ => by rw [h7 k (by simp [lS, hκ])]; ring

theorem step8 (h1 : ∀ n, an.o1 n s = ideal1 (κ := κ) z n) (h2 : ∀ n ∈ l2 κ, an.o2 n s = ideal2 (κ := κ) z n)
    (hz : ∀ p, fresh z (.bit p) ≠ 0) (hR : ∀ k, pickR an s k = g k) (h6 : ∀ k, an.o6 k s = tvD z f g A k)
    (h7 : ∀ k ∈ lS κ, an.o7 k s = tvForm z f g A 0 k - mask κ z (.form 0 k)) (k : NK) :
    (sh8 (prj s) z an k).value = tvTest z f g A 0 k := by
  rw [sh8, value_prodShow, testAH_eq h2, form0_eq h1 hz hR h6 h7, tvTest]

/-- The bit of test `j` after the test, under the design's rule, is the verdict on its form. -/
theorem val_tbit (h1 : ∀ n, an.o1 n s = ideal1 (κ := κ) z n) (j : Fin 3) (k : NK) {o : NK → Fin κ → Fq}
    (ho : o k s = tvTest z f g A j k) (hstep : step j = charStep) (hb : fresh z (.bit (.test k j)) ≠ 0)
    (hτ : fresh z (.test (k, j)) ≠ 0) (w : Fin κ → Fq) :
    (bitLin (fresh z (.bit (.test k j))) (dlt' an step j o k) w).val s = w s * (sqBit (tvForm z f g A j k) : Fq) := by
  rw [val_bitLin, dlt', ho, hstep, dlt, Pi.inv_apply, beta_eq h1, tvTest, tvTestA]
  have := char_eval hb hτ (formsOf_ne (rBits z g k) (uBits z k) (tvD z f g A k) j) (w s)
  rw [tvForm, this, sqBit]
  split_ifs <;> ring

theorem val_form1 (h1 : ∀ n, an.o1 n s = ideal1 (κ := κ) z n) (hz : ∀ p, fresh z (.bit p) ≠ 0)
    (hR : ∀ k, pickR an s k = g k) (h6 : ∀ k, an.o6 k s = tvD z f g A k) (h8 : ∀ k, an.o8 k s = tvTest z f g A 0 k)
    (hstep : step 0 = charStep) (hτ : ∀ k, fresh z (.test (k, 0)) ≠ 0) (k : NK) :
    (form1 z an step k).val s = tvForm z f g A 1 k := by
  simp only [form1, tb0, Lin.val_add, Lin.val_ofPub, val_tbit h1 0 k (h8 k) hstep (hz _) (hτ k), val_rBit h1 hz hR, Lin.val_total,
    tau1, h6, Pi.one_apply, one_mul]
  conv_rhs => rw [tvForm, formsOf_one, wrapForm_eq_sum _ _ 17 (by norm_num)]
  simp only [bv_r]
  push_cast
  rfl

theorem step9 (h1 : ∀ n, an.o1 n s = ideal1 (κ := κ) z n) (hz : ∀ p, fresh z (.bit p) ≠ 0)
    (hR : ∀ k, pickR an s k = g k) (h6 : ∀ k, an.o6 k s = tvD z f g A k) (h8 : ∀ k, an.o8 k s = tvTest z f g A 0 k)
    (hstep : step 0 = charStep) (hτ : ∀ k, fresh z (.test (k, 0)) ≠ 0) (k : NK) :
    (sh9 (prj s) step z an k).value = tvForm z f g A 1 k - mask κ z (.form 1 k) := by
  rw [sh9, value_keepShow, val_form1 h1 hz hR h6 h8 hstep hτ]

theorem step10 (h1 : ∀ n, an.o1 n s = ideal1 (κ := κ) z n) (h2 : ∀ n ∈ l2 κ, an.o2 n s = ideal2 (κ := κ) z n)
    (hz : ∀ p, fresh z (.bit p) ≠ 0) (hR : ∀ k, pickR an s k = g k) (h6 : ∀ k, an.o6 k s = tvD z f g A k)
    (h8 : ∀ k, an.o8 k s = tvTest z f g A 0 k) (hstep : step 0 = charStep) (hτ : ∀ k, fresh z (.test (k, 0)) ≠ 0)
    (h9 : ∀ k ∈ lS κ, an.o9 k s = tvForm z f g A 1 k - mask κ z (.form 1 k)) (k : NK) :
    (sh10 (prj s) step z an k).value = tvTest z f g A 1 k := by
  rw [sh10, value_prodShow, testAH_eq h2, tvTest]
  congr 1
  exact sumVal_eq (val_form1 h1 hz hR h6 h8 hstep hτ k) fun hκ => by rw [h9 k (by simp [lS, hκ])]; ring

theorem val_form2 (h1 : ∀ n, an.o1 n s = ideal1 (κ := κ) z n) (hz : ∀ p, fresh z (.bit p) ≠ 0)
    (hR : ∀ k, pickR an s k = g k) (h10 : ∀ k, an.o10 k s = tvTest z f g A 1 k)
    (hstep : step 1 = charStep) (hτ : ∀ k, fresh z (.test (k, 1)) ≠ 0) (k : NK) :
    (form2 z an step k).val s = tvForm z f g A 2 k := by
  simp only [form2, tb1, Lin.val_add, Lin.val_sub, Lin.val_ofPub, val_tbit h1 1 k (h10 k) hstep (hz _) (hτ k),
    val_rBit h1 hz hR, val_bitL h1 (hz _), Lin.val_total, Pi.one_apply, Pi.ofNat_apply, Pi.pow_apply, one_mul]
  conv_rhs => rw [tvForm, formsOf_two, borrowForm]
  obtain ⟨e1, e2⟩ := mod16_bits (rBits z g k)
  obtain ⟨e3, e4⟩ := value4 (uBits z k)
  rw [e1, e2, e3, e4]
  simp only [bv_r_nat, bv_u_nat, List.finRange_succ, List.finRange_zero, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Fin.isValue, Fin.val_zero, Fin.val_succ, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.val_one, Fin.val_two,
    show ((3 : Fin 23) : ℕ) = 3 from rfl, tvForm]
  push_cast
  ring
end Tail

/-! ## Rounds 11 to 13 and the outputs -/

section End
variable {κ : ℕ} {z : ℕ → Fq} {an : Ans κ} {s : Fin κ} {f : Fin (5 * 256) → Fin 1292} {g : Fin (6 * 256) → Fin 1550}
  {A : Mat} {step : Fin 3 → Fq → Fq → Fq → Fq}

theorem step11 (h1 : ∀ n, an.o1 n s = ideal1 (κ := κ) z n) (hz : ∀ p, fresh z (.bit p) ≠ 0)
    (hR : ∀ k, pickR an s k = g k) (h10 : ∀ k, an.o10 k s = tvTest z f g A 1 k)
    (hstep : step 1 = charStep) (hτ : ∀ k, fresh z (.test (k, 1)) ≠ 0) (k : NK) :
    (sh11 (prj s) step z an k).value = tvForm z f g A 2 k - mask κ z (.form 2 k) := by
  rw [sh11, value_keepShow, val_form2 h1 hz hR h10 hstep hτ]

theorem step12 (h1 : ∀ n, an.o1 n s = ideal1 (κ := κ) z n) (h2 : ∀ n ∈ l2 κ, an.o2 n s = ideal2 (κ := κ) z n)
    (hz : ∀ p, fresh z (.bit p) ≠ 0) (hR : ∀ k, pickR an s k = g k) (h10 : ∀ k, an.o10 k s = tvTest z f g A 1 k)
    (hstep : step 1 = charStep) (hτ : ∀ k, fresh z (.test (k, 1)) ≠ 0)
    (h11 : ∀ k ∈ lS κ, an.o11 k s = tvForm z f g A 2 k - mask κ z (.form 2 k)) (k : NK) :
    (sh12 (prj s) step z an k).value = tvTest z f g A 2 k := by
  rw [sh12, value_prodShow, testAH_eq h2, tvTest]
  congr 1
  exact sumVal_eq (val_form2 h1 hz hR h10 hstep hτ k) fun hκ => by rw [h11 k (by simp [lS, hκ])]; ring

theorem val_eLin (h1 : ∀ n, an.o1 n s = ideal1 (κ := κ) z n) (hz : ∀ p, fresh z (.bit p) ≠ 0)
    (hR : ∀ k, pickR an s k = g k) (h10 : ∀ k, an.o10 k s = tvTest z f g A 1 k) (h12 : ∀ k, an.o12 k s = tvTest z f g A 2 k)
    (hstep : ∀ j, step j = charStep) (hτ : ∀ k j, fresh z (.test (k, j)) ≠ 0) (k : NK) :
    (eLin z an step k).val s = tvE z f g A k := by
  simp only [eLin, tb1, tb2, Lin.val_add, Lin.val_sub, val_tbit h1 1 k (h10 k) (hstep 1) (hz _) (hτ k 1),
    val_tbit h1 2 k (h12 k) (hstep 2) (hz _) (hτ k 2), val_rBit h1 hz hR, val_bitL h1 (hz _), Lin.val_total, Pi.one_apply,
    Pi.ofNat_apply, Pi.pow_apply, one_mul, tvE, tvU]
  simp only [List.finRange_succ, List.finRange_zero, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  ring

theorem step13 (h1 : ∀ n, an.o1 n s = ideal1 (κ := κ) z n) (hz : ∀ p, fresh z (.bit p) ≠ 0)
    (hR : ∀ k, pickR an s k = g k) (h10 : ∀ k, an.o10 k s = tvTest z f g A 1 k) (h12 : ∀ k, an.o12 k s = tvTest z f g A 2 k)
    (hstep : ∀ j, step j = charStep) (hτ : ∀ k j, fresh z (.test (k, j)) ≠ 0) (k : NK) :
    (sh13 (prj s) step z an k).value = tvE z f g A k - mask κ z (.e k) := by
  rw [sh13, value_keepShow, val_eLin h1 hz hR h10 h12 hstep hτ]

/-- The outputs on the lane: `ξ`, `x = D + R`, `E` and `m`. -/
theorem outputs (h1 : ∀ n, an.o1 n s = ideal1 (κ := κ) z n) (h2 : ∀ n ∈ l2 κ, an.o2 n s = ideal2 (κ := κ) z n)
    (h5 : ∀ n ∈ l5 κ, an.o5 n s = ideal5 (κ := κ) z f g n) (h6 : ∀ k, an.o6 k s = tvD z f g A k)
    (h10 : ∀ k, an.o10 k s = tvTest z f g A 1 k) (h12 : ∀ k, an.o12 k s = tvTest z f g A 2 k)
    (h13 : ∀ k ∈ lS κ, an.o13 k s = tvE z f g A k - mask κ z (.e k))
    (hz : ∀ p, fresh z (.bit p) ≠ 0) (ht : ∀ p, fresh z (.trit p) ≠ 0) (hτ : ∀ k j, fresh z (.test (k, j)) ≠ 0)
    (hX : ∀ i, pickX an s i = f i) (hR : ∀ k, pickR an s k = g k) (hstep : ∀ j, step j = charStep) :
    (∀ i, (outOf (prj s) step z an).xi i = tvVal z f g (.inl i)) ∧
    (∀ k, (outOf (prj s) step z an).x k = tvD z f g A k + tvVal z f g (.inr (.inl k))) ∧
    (∀ k, (outOf (prj s) step z an).e k = tvE z f g A k) ∧
    (∀ i, ((outOf (prj s) step z an).m i).value = tvM z i) := by
  refine ⟨fun i => ?_, fun k => ?_, fun k => ?_, fun i => ?_⟩
  · simp only [outOf]; exact xiH_eq h1 h2 h5 hz ht hX hR i
  · simp only [outOf]; rw [RH_eq h1 h2 h5 hz ht hX hR, LinearMap.coe_proj, Function.eval, h6]
  · simp only [outOf]
    exact sumVal_eq (val_eLin h1 hz hR h10 h12 hstep hτ k) fun hκ => by rw [h13 k (by simp [lS, hκ])]; ring
  · simp only [outOf]; rw [value_toShow, val_mLin h1 h2 hz ht]
end End
end GyreHelped.Engine.Circuit
