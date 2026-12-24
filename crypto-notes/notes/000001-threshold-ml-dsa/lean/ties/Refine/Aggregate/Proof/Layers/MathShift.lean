import Refine.Aggregate.Proof.Layers.MathEq
open Aggregate.Iop.Keccak

open Finset Aggregate.Iop

namespace Refine.Aggregate.Math.Layers

variable {E : Type} [Field E]

theorem shifted_eq_range (f : Form E) (s : Fin 64 → E) (t : ℕ → E) (ht : ∀ z : Fin 64, t z = s z)
    (d : Fin 64) : shifted f s d = ∑ z ∈ range 64, eqv 6 f.r ((z + d) % 64) * t z := by
  rw [← Fin.sum_univ_eq_sum_range (fun z => eqv 6 f.r ((z + d) % 64) * t z) 64]
  exact sum_congr rfl fun z _ => by rw [Fin.val_add, ht]

def corrStep (r : E) (s : ℕ) (u : ℕ → E) : ℕ → E := fun e => u e + r * (u e + u ((e + s) % 64))

def corrLoop (rz t : ℕ → E) : ℕ → ℕ → E
  | 0 => t
  | k + 1 => corrStep (rz k) (2 ^ k) (corrLoop rz t k)

def corr (rz t : ℕ → E) (d : ℕ) : E := corrLoop rz t 6 ((64 - d) % 64)

theorem corrLoop_apply (rz t : ℕ → E) (k : ℕ) {e : ℕ} (he : e < 64) :
    corrLoop rz t k e = ∑ j ∈ range (2 ^ k), eqv k rz j * t ((e + j) % 64) := by
  induction k generalizing e with
  | zero => simp [corrLoop, eqv, Nat.mod_eq_of_lt he]
  | succ k ih =>
    rw [corrLoop, corrStep, ih he, ih (Nat.mod_lt _ (by norm_num)), sum_range_two_pow_succ,
      ← sum_add_distrib, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun j hj => ?_
    have h : ((e + 2 ^ k) % 64 + j) % 64 = (e + (j + 2 ^ k)) % 64 := by omega
    rw [eqv_low rz (mem_range.mp hj), eqv_high rz (mem_range.mp hj), h]
    ring

theorem corr_eq (f : Form E) (s : Fin 64 → E) (rz t : ℕ → E)
    (hr : ∀ k < 6, rz k = f.r k) (ht : ∀ z : Fin 64, t z = s z) (d : Fin 64) :
    corr rz t d = shifted f s d := by
  rw [corr, corrLoop_apply rz t 6 (Nat.mod_lt _ (by norm_num)), show (2 : ℕ) ^ 6 = 64 from rfl,
    ← Fin.sum_univ_eq_sum_range (fun j => eqv 6 rz j * t (((64 - d) % 64 + j) % 64)) 64,
    ← Equiv.sum_comp (Equiv.addRight d)]
  refine sum_congr rfl fun z _ => ?_
  have h : ((64 - d.1) % 64 + (z + d : Fin 64).1) % 64 = z.1 := by
    have := z.2
    have := d.2
    rw [Fin.val_add]
    omega
  rw [Equiv.coe_addRight, h, ht, eqv_congr hr]

def addAt (n : ℕ → E) (i : ℕ) (v : E) : ℕ → E := Function.update n i (n i + v)

theorem addAt_apply (n : ℕ → E) (i : ℕ) (v : E) (e : ℕ) :
    addAt n i v e = n e + if e = i then v else 0 := by
  unfold addAt
  by_cases h : e = i
  · subst h; simp
  · simp [h]

def shiftWrite (c0 cp cm : E) (s : ℕ) (p n : ℕ → E) (d : ℕ) : ℕ → E :=
  addAt (addAt (addAt n d (c0 * p d)) ((d + s) % 64) (cp * p d)) ((d + 64 - s) % 64) (cm * p d)

def shiftTerm (c0 cp cm : E) (s : ℕ) (p : ℕ → E) (d e : ℕ) : E :=
  (if e = d then c0 * p d else 0) + (if e = (d + s) % 64 then cp * p d else 0) +
    if e = (d + 64 - s) % 64 then cm * p d else 0

theorem shiftWrite_apply (c0 cp cm : E) (s : ℕ) (p n : ℕ → E) (d e : ℕ) :
    shiftWrite c0 cp cm s p n d e = n e + shiftTerm c0 cp cm s p d e := by
  simp only [shiftWrite, shiftTerm, addAt_apply, add_assoc]

def shiftRun (c0 cp cm : E) (s : ℕ) (p n : ℕ → E) (lo : ℕ) : ℕ → ℕ → E
  | 0 => n
  | m + 1 => shiftWrite c0 cp cm s p (shiftRun c0 cp cm s p n lo m) (lo + m)

theorem shiftRun_apply (c0 cp cm : E) (s : ℕ) (p n : ℕ → E) (lo m e : ℕ) :
    shiftRun c0 cp cm s p n lo m e = n e + ∑ d ∈ Ico lo (lo + m), shiftTerm c0 cp cm s p d e := by
  induction m with
  | zero => simp [shiftRun]
  | succ m ih =>
    rw [shiftRun, shiftWrite_apply, ih, ← Nat.add_assoc, sum_Ico_succ_top (Nat.le_add_right lo m),
      add_assoc]

def shiftStep (a b : E) (s : ℕ) (p : ℕ → E) : ℕ → E :=
  shiftRun (1 + a + b) (a * (1 + b)) (b * (1 + a)) s p
    (shiftRun (1 + a + b) (a * (1 + b)) (b * (1 + a)) s p 0 (65 - s) (s - 1)) 0 s

def shiftLoop (rz rz2 : ℕ → E) : ℕ → ℕ → E
  | 0 => eqStart
  | k + 1 => shiftStep (rz k) (rz2 k) (2 ^ k) (shiftLoop rz rz2 k)

def pairSum (a b : ℕ → E) (k e : ℕ) : E :=
  ∑ z ∈ range (2 ^ k), ∑ x ∈ range (2 ^ k), if (z + e) % 64 = x then eqv k a x * eqv k b z else 0

theorem pairSum_support (a b : ℕ → E) {k e : ℕ} (h1 : 2 ^ k ≤ e) (h2 : e + 2 ^ k ≤ 64) :
    pairSum a b k e = 0 :=
  sum_eq_zero fun z hz => sum_eq_zero fun x hx => if_neg (by
    have := mem_range.mp hz
    have := mem_range.mp hx
    omega)

theorem ite_scale (c : Prop) [Decidable c] (x y u v : E) :
    (if c then x * u * (y * v) else 0) = u * v * if c then x * y else 0 := by
  split <;> ring

theorem pairSum_succ [CharP E 2] (a b : ℕ → E) {k e : ℕ} (hk : 2 ^ k ≤ 32) (he : e < 64) :
    pairSum a b (k + 1) e = (1 + a k + b k) * pairSum a b k e +
      a k * (1 + b k) * pairSum a b k ((e + 64 - 2 ^ k) % 64) +
      b k * (1 + a k) * pairSum a b k ((e + 2 ^ k) % 64) := by
  unfold pairSum
  rw [sum_range_two_pow_succ, ← sum_add_distrib, mul_sum, mul_sum, mul_sum, ← sum_add_distrib,
    ← sum_add_distrib]
  refine sum_congr rfl fun z hz => ?_
  rw [sum_range_two_pow_succ, sum_range_two_pow_succ, mul_sum, mul_sum, mul_sum,
    ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun x hx => ?_
  have hz' := mem_range.mp hz
  have hx' := mem_range.mp hx
  have c1 : ((z + e) % 64 = x + 2 ^ k) ↔ ((z + (e + 64 - 2 ^ k) % 64) % 64 = x) := by omega
  have c2 : ((z + 2 ^ k + e) % 64 = x) ↔ ((z + (e + 2 ^ k) % 64) % 64 = x) := by omega
  have c3 : ((z + 2 ^ k + e) % 64 = x + 2 ^ k) ↔ ((z + e) % 64 = x) := by omega
  rw [eqv_low a hx', eqv_low b hz', eqv_high a hx', eqv_high b hz', if_congr c1 rfl rfl,
    if_congr c2 rfl rfl, if_congr c3 rfl rfl, ite_scale, ite_scale, ite_scale, ite_scale]
  linear_combination (a k * b k * if (z + e) % 64 = x then eqv k a x * eqv k b z else 0) *
    (CharTwo.two_eq_zero (R := E))

theorem sum_shiftTerm (c0 cp cm : E) {s : ℕ} (hs : s ≤ 64) (p : ℕ → E) {e : ℕ} (he : e < 64) :
    ∑ d ∈ range 64, shiftTerm c0 cp cm s p d e =
      c0 * p e + cp * p ((e + 64 - s) % 64) + cm * p ((e + s) % 64) := by
  have pick : ∀ (c : E) (g : ℕ → ℕ) (d0 : ℕ), d0 < 64 → (∀ d < 64, e = g d ↔ d = d0) →
      ∑ d ∈ range 64, (if e = g d then c * p d else 0) = c * p d0 := fun c g d0 h0 hg => by
    rw [sum_congr rfl fun d hd => if_congr (hg d (mem_range.mp hd)) rfl rfl, sum_ite_eq',
      if_pos (mem_range.mpr h0)]
  unfold shiftTerm
  rw [sum_add_distrib, sum_add_distrib, pick c0 (fun d => d) e he (fun d _ => eq_comm),
    pick cp (fun d => (d + s) % 64) ((e + 64 - s) % 64) (Nat.mod_lt _ (by norm_num))
      (fun d hd => by omega),
    pick cm (fun d => (d + 64 - s) % 64) ((e + s) % 64) (Nat.mod_lt _ (by norm_num))
      (fun d hd => by omega)]

theorem sum_shiftTerm_support (c0 cp cm : E) {s : ℕ} (h0 : 1 ≤ s) (hs : s ≤ 32) (p : ℕ → E)
    (hp : ∀ d, s ≤ d → d + s ≤ 64 → p d = 0) {e : ℕ} (he : e < 64) :
    ∑ d ∈ Ico (65 - s) 64, shiftTerm c0 cp cm s p d e + ∑ d ∈ range s, shiftTerm c0 cp cm s p d e =
      c0 * p e + cp * p ((e + 64 - s) % 64) + cm * p ((e + s) % 64) := by
  have mid : ∑ d ∈ Ico s (65 - s), shiftTerm c0 cp cm s p d e = 0 :=
    sum_eq_zero fun d hd => by
      have := mem_Ico.mp hd
      simp [shiftTerm, hp d (by omega) (by omega)]
  rw [← sum_shiftTerm c0 cp cm (by omega) p he, ← sum_range_add_sum_Ico _ (show s ≤ 64 by omega),
    ← sum_Ico_consecutive _ (show s ≤ 65 - s by omega) (show 65 - s ≤ 64 by omega), mid, zero_add,
    add_comm]

theorem shiftStep_apply (a b : E) {s : ℕ} (h0 : 1 ≤ s) (hs : s ≤ 32) (p : ℕ → E)
    (hp : ∀ d, s ≤ d → d + s ≤ 64 → p d = 0) {e : ℕ} (he : e < 64) :
    shiftStep a b s p e = (1 + a + b) * p e + a * (1 + b) * p ((e + 64 - s) % 64) +
      b * (1 + a) * p ((e + s) % 64) := by
  rw [shiftStep, shiftRun_apply, shiftRun_apply, show 65 - s + (s - 1) = 64 by omega, Pi.zero_apply,
    zero_add, Nat.zero_add, ← range_eq_Ico, sum_shiftTerm_support _ _ _ h0 hs p hp he]

theorem shiftLoop_apply [CharP E 2] (rz rz2 : ℕ → E) {k : ℕ} (hk : k ≤ 6) {e : ℕ} (he : e < 64) :
    shiftLoop rz rz2 k e = pairSum rz rz2 k e := by
  induction k generalizing e with
  | zero =>
    rw [pairSum, pow_zero, sum_range_one, sum_range_one, Nat.zero_add, Nat.mod_eq_of_lt he]
    simp [shiftLoop, eqStart, eqv]
  | succ k ih =>
    have h0 : 1 ≤ 2 ^ k := Nat.two_pow_pos k
    have hs : 2 ^ k ≤ 2 ^ 5 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h64 : ∀ n, n % 64 < 64 := fun n => Nat.mod_lt _ (by norm_num)
    rw [shiftLoop, shiftStep_apply _ _ h0 hs _
        (fun d h1 h2 => by rw [ih (by omega) (by omega), pairSum_support _ _ h1 h2]) he,
      ih (by omega) he, ih (by omega) (h64 _), ih (by omega) (h64 _), pairSum_succ _ _ hs he]

theorem shiftLoop_eq [CharP E 2] (f : Form E) (r rz rz2 : ℕ → E) (h1 : ∀ k < 6, rz k = f.r k)
    (h2 : ∀ k < 6, rz2 k = r k) (d : Fin 64) :
    shiftLoop rz rz2 6 d = shifted f (fun z => eqv 6 r z) d := by
  rw [shiftLoop_apply rz rz2 le_rfl d.2, shifted_eq_range f _ (eqv 6 r) (fun _ => rfl), pairSum]
  refine sum_congr rfl fun z _ => ?_
  rw [sum_ite_eq, if_pos (mem_range.mpr (Nat.mod_lt _ (Nat.two_pow_pos 6))), eqv_congr h1,
    eqv_congr h2]

end Refine.Aggregate.Math.Layers
