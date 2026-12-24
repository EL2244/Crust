import Cost.Proof.IntSum
import Cost.Proof.Mat
import Common.Tools.RingSlots
/-! # A v by evaluation at the roots of X^256 + 1

A transform of 256 values takes two rounds of sums of 16 products. The powers of the root are made once. -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 200000
set_option linter.unusedVariables false
namespace Cost.Steps.Fast
open Classical Common Val Finset
open Common.Slots (ev rt elt ev_elt_app rt_pow zeta_order zeta_pow primeQ)
open Common.Negacyclic (pair_div_mod)
open Data (code)
variable {E : Library} {v : Val} {c c' : Code} {m m' n : ℕ}

/-! ## The transform -/
/-- A sum of products, reduced once. -/
def dot (u w : Fin n → Fq) : Fq := ((∑ i, (u i).val * (w i).val : ℕ) : Fq)
theorem dot_eq (u w : Fin n → Fq) : dot u w = ∑ i, u i * w i := by simp [dot]
def columns (f : Fin 256 → Fq) (b a : Fin 16) : Fq := f (.ofNat _ (b + 16 * a))
def firstRound (T C : Fin 16 → Fin 16 → Fq) (c b : Fin 16) : Fq := dot (C b) (T c)
def secondRound (T : Fin 256 → Fin 16 → Fq) (I : Fin 16 → Fin 16 → Fq) (j : Fin 256) : Fq := dot (I (.ofNat _ j)) (T j)
abbrev Twiddles := (Fin 16 → Fin 16 → Fq) × (Fin 256 → Fin 16 → Fq)
def transform (T : Twiddles) (f : Fin 256 → Fq) : Fin 256 → Fq := secondRound T.2 (firstRound T.1 (columns f))
theorem transform_eq {T : Twiddles} {j : Fin 256} {K : ℕ → Fq} (h : ∀ a b : Fin 16, T.1 (.ofNat _ j) a * T.2 j b = K (b + 16 * a))
    (f : Fin 256 → Fq) : transform T f j = ∑ k, f k * K k := by
  simp only [transform, secondRound, firstRound, dot_eq, sum_mul, mul_assoc, h, columns]
  rw [sum_comm, ← Fintype.sum_prod_type', ← Equiv.sum_comp (finProdFinEquiv (m := 16) (n := 16))]
  refine sum_congr rfl fun x _ => ?_
  have e : Fin.ofNat 256 (x.2 + 16 * x.1) = finProdFinEquiv x := Fin.ext (Nat.mod_eq_of_lt (finProdFinEquiv x).isLt)
  rw [e]; rfl
def powers (i : Fin 512) : Fq := 1753 ^ i.val
theorem zeta_one : (1753 : Fq) ^ 512 = 1 := zeta_order ▸ pow_orderOf_eq_one _
theorem powers_eq (k : ℕ) : powers (.ofNat _ k) = 1753 ^ k := (pow_eq_pow_mod k zeta_one).symm
theorem pow_more (k d : ℕ) : (1753 : Fq) ^ (k + 512 * d) = 1753 ^ k := by rw [pow_add, pow_mul, zeta_one, one_pow, mul_one]
def forward (P : Fin 512 → Fq) : Twiddles :=
  (fun c a => P (.ofNat _ (16 * a * (2 * c + 1))), fun j b => P (.ofNat _ ((2 * j + 1) * b)))
def backward (P : Fin 512 → Fq) : Twiddles :=
  (fun c a => 8347681 * P (.ofNat _ (511 * (32 * a * c))), fun k b => P (.ofNat _ (511 * ((2 * b + 1) * k))))
theorem forward_eq (f : Fin 256 → Fq) (j : Fin 256) : transform (forward powers) f j = ev (rt j) f := by
  rw [transform_eq (K := fun k => rt j ^ k) fun a b => ?_, ev]
  simp only [forward, powers_eq, rt, ← pow_add, ← pow_mul, Fin.val_ofNat]
  rw [← pow_more _ (a * (j / 16))]; congr 1
  have := Nat.mod_add_div j 16
  generalize j.val % 16 = x at *; generalize j.val / 16 = y at *; rw [← this]; ring
theorem backward_eq (f : Fin 256 → Fq) (k : Fin 256) : transform (backward powers) (fun j => ev (rt j) f) k = f k := by
  rw [transform_eq (K := fun j => 8347681 * 1753 ^ (511 * ((2 * j + 1) * k))) fun a b => ?_]
  swap
  · simp only [backward, powers_eq, Fin.val_ofNat]
    rw [mul_assoc, ← pow_add, ← pow_more _ (511 * a * (k / 16))]; congr 2
    have := Nat.mod_add_div k 16
    generalize k.val % 16 = x at *; generalize k.val / 16 = y at *; rw [← this]; ring
  have key (i : Fin 256) : ∑ j : Fin 256, rt j ^ i.val * 1753 ^ (511 * ((2 * j.val + 1) * k.val)) = if i = k then 256 else 0 := by
    have e (j : Fin 256) : rt j ^ i.val * 1753 ^ (511 * ((2 * j.val + 1) * k.val)) =
        1753 ^ (i + 511 * k.val) * ((1753 : Fq) ^ (2 * (i + 511 * k.val))) ^ j.val := by
      simp only [rt, ← pow_add, ← pow_mul]; congr 1; ring
    simp only [e, ← mul_sum]
    split_ifs with g
    · rw [g, show k.val + 511 * k.val = 0 + 512 * k.val by omega, show 2 * (0 + 512 * k.val) = 0 + 512 * (2 * k.val) by omega, pow_more, pow_more]
      simp
    · have ne : (1753 : Fq) ^ (2 * (i + 511 * k.val)) ≠ 1 := fun u => g (Fin.ext (by
        have := orderOf_dvd_of_pow_eq_one u; rw [zeta_order] at this; have := i.isLt; have := k.isLt; omega))
      rw [Fin.sum_univ_eq_sum_range (fun j => ((1753 : Fq) ^ (2 * (i + 511 * k.val))) ^ j) 256, geom_sum_eq ne, ← pow_mul,
        show 2 * (i + 511 * k.val) * 256 = 0 + 512 * (i + 511 * k.val) by omega, pow_more]
      simp
  simp only [ev, sum_mul]
  rw [sum_comm]
  simp only [mul_assoc, mul_left_comm _ (8347681 : Fq), ← mul_sum, key, mul_ite, mul_zero, sum_ite_eq', mem_univ, if_true]
  rw [mul_left_comm, show (8347681 : Fq) * 256 = 1 by decide +kernel, mul_one]
/-- The values of A and of v at the roots, their products, and the way back. -/
def valuesA (T : Twiddles) (A : Mat) (r : Fin 6) (j : Fin 5) : Fin 256 → Fq := transform T (A r j)
def valuesV (T : Twiddles) (x : Vec 5 Fq) (j : Fin 5) : Fin 256 → Fq := transform T fun e => x (finProdFinEquiv (j, e))
def products (X : Fin 6 → Fin 5 → Fin 256 → Fq) (Y : Fin 5 → Fin 256 → Fq) (r : Fin 6) (k : Fin 256) : Fq :=
  ((∑ j, (X r j k).val * (Y j k).val : ℕ) : Fq)
def returned (T : Twiddles) (Z : Fin 6 → Fin 256 → Fq) (r : Fin 6) : Fin 256 → Fq := transform T (Z r)
def flat (Z : Fin 6 → Fin 256 → Fq) : Vec 6 Fq := fun c => Z c.divNat c.modNat
theorem app_eq (A : Mat) (x : Vec 5 Fq) : flat (returned (backward powers)
    (products (valuesA (forward powers) A) (valuesV (forward powers) x))) = A.app x := by
  funext c
  have e (r) : products (valuesA (forward powers) A) (valuesV (forward powers) x) r = fun k => ev (rt k) (elt (A.app x) r) := by
    funext k; rw [ev_elt_app (rt_pow k)]; simp only [products, valuesA, valuesV, forward_eq, Nat.cast_sum, Nat.cast_mul, ZMod.natCast_zmod_val]; rfl
  rw [flat, returned, e, backward_eq, elt, pair_div_mod]
end Cost.Steps.Fast
