import Refine.Glaze.Proof.Fixed
/-! # Sizes of rounded values and of lists -/
noncomputable section
namespace Refine.Glaze
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze Classical
open Common (Bytes Fq q)
open Fips204 (R)
open Mldsa (Gives Took read intProduct par ri)
open glaze_proof.field (Fp)

theorem le_of_near {r x B : ℤ} {s : ℕ} (hs : 1 ≤ s) (n : |2 ^ s * r - x| ≤ 2 ^ (s - 1)) (h : |x| ≤ B * 2 ^ s) : |r| ≤ B := by
  have p : (0 : ℤ) < 2 ^ (s - 1) := by positivity
  have e : (2 : ℤ) ^ s = 2 * 2 ^ (s - 1) := by rw [← pow_succ', Nat.sub_add_cancel hs]
  have : |2 ^ s * r| ≤ |x| + 2 ^ (s - 1) := by
    have := abs_add_le (2 ^ s * r - x) x
    rw [sub_add_cancel] at this; linarith
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℤ) < 2 ^ s)] at this
  by_contra c
  have c : B + 1 ≤ |r| := by omega
  have : 2 ^ s * (B + 1) ≤ 2 ^ s * |r| := mul_le_mul_of_nonneg_left c (by positivity)
  nlinarith
theorem rounded_le {x B : ℤ} {s : ℕ} (hs : 1 ≤ s) (h : |x| ≤ B * 2 ^ s) : |rounded x s| ≤ B := le_of_near hs (rounded_near x s hs) h
theorem roundedUp_le {x B : ℤ} {s : ℕ} (hs : 1 ≤ s) (h : |x| ≤ B * 2 ^ s) : |roundedUp x s| ≤ B :=
  le_of_near hs (roundedUp_near x s hs) h
theorem abs_mul_le {a b A B : ℤ} (ha : |a| ≤ A) (hb : |b| ≤ B) : |a * b| ≤ A * B := by
  rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)

theorem sq_nonneg' (l : List ℤ) : 0 ≤ sq l := List.sum_nonneg (by simp only [List.mem_map]; rintro _ ⟨x, -, rfl⟩; positivity)
theorem sq_cons (x : ℤ) (l : List ℤ) : sq (x :: l) = x ^ 2 + sq l := by simp [sq]
theorem le_sq {l : List ℤ} {x : ℤ} (h : x ∈ l) : x ^ 2 ≤ sq l :=
  List.single_le_sum (by simp only [List.mem_map]; rintro _ ⟨y, -, rfl⟩; positivity) _ (List.mem_map_of_mem h)
theorem abs_le_sq {l : List ℤ} {x B : ℤ} (hB : 0 ≤ B) (hl : sq l ≤ B ^ 2) (h : x ∈ l) : |x| ≤ B :=
  abs_le_of_sq_le_sq' ((le_sq h).trans hl) hB |> abs_le.2
theorem get_le_sq {l : List ℤ} {B : ℤ} (hB : 0 ≤ B) (hl : sq l ≤ B ^ 2) (i : ℕ) : |l[i]!| ≤ B := by
  by_cases h : i < l.length
  · rw [getElem!_pos l i h]; exact abs_le_sq hB hl (List.getElem_mem h)
  · rw [getElem!_neg l i h]; simpa using hB
theorem sq_le_of_abs {l : List ℤ} {B : ℤ} (h : ∀ x ∈ l, |x| ≤ B) : sq l ≤ l.length * B ^ 2 := by
  induction l with
  | nil => simp [sq]
  | cons x l ih =>
    have := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    have hx := h x List.mem_cons_self
    have : x ^ 2 ≤ B ^ 2 := by rw [← sq_abs x]; exact pow_le_pow_left₀ (abs_nonneg _) hx 2
    rw [sq_cons, List.length_cons]; push_cast; linarith
/-- The squared length of a list of rounded products. -/
theorem sq_rounded (l : List ℤ) (f : ℤ → ℤ) (a : ℤ) (s : ℕ) (hs : 1 ≤ s) (hf : ∀ x, f x = a * x) :
    2 * (2 ^ s) ^ 2 * sq (l.map fun x => rounded (f x) s) ≤ 4 * a ^ 2 * sq l + l.length * (2 ^ s) ^ 2 := by
  induction l with
  | nil => simp [sq]
  | cons x l ih =>
    have n := abs_le.1 (rounded_near (f x) s hs)
    have e : (2 : ℤ) ^ s = 2 * 2 ^ (s - 1) := by rw [← pow_succ', Nat.sub_add_cancel hs]
    rw [List.map_cons, sq_cons, sq_cons, List.length_cons]
    push_cast
    generalize rounded (f x) s = r at n
    rw [hf] at n
    generalize sq (l.map fun x => rounded (f x) s) = A at ih
    rw [e] at n ih ⊢
    generalize (2 : ℤ) ^ (s - 1) = p at n ih
    have : (2 * p * r - a * x) ^ 2 ≤ p ^ 2 := sq_le_sq' n.1 n.2
    nlinarith [sq_nonneg (2 * p * r - 2 * (a * x))]

theorem bmod128 {x : ℤ} (h : |x| < 2 ^ 127) : x.bmod I128.size = x := by
  have := abs_lt.1 h
  exact Int.bmod_eq_of_le (by simp only [I128.size, I128.numBits, IScalarTy.numBits]; omega)
    (by simp only [I128.size, I128.numBits, IScalarTy.numBits]; omega)
theorem shl_eq (x : ℤ) (k : ℕ) : x <<< k = x * 2 ^ k := by rw [Int.shiftLeft_eq]
theorem cast_up (x : I64) : (IScalar.cast .I128 x).val = x.val := by scalar_tac
theorem cast_down {x : I128} (h : |x.val| < 2 ^ 63) : (IScalar.cast .I64 x).val = x.val := by
  have := abs_lt.1 h
  rw [IScalar.cast_val_eq, show min IScalarTy.I64.numBits IScalarTy.I128.numBits = 64 from rfl]
  exact Int.bmod_eq_of_le (by omega) (by omega)
theorem bits_val : latent.BITS.val = 80 := by simp [latent.BITS, normal.NORMAL_FRAC]
theorem dim_val : rotation.DIM.val = 257 := by simp [rotation.DIM]
theorem ints_get {ty} (l : List (IScalar ty)) (i : ℕ) (h : i < l.length) : (ints l)[i]! = l[i].val := by
  rw [getElem!_pos _ i (by simpa using h)]; simp [ints]

end Refine.Glaze
