import LookupBox.CheckedPass
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.GroupTheory.OrderOfElement
/-! The byte code of the box, on bytes. -/
open Polynomial Finset
namespace LookupBox.BoxByteCode

abbrev Byte := Fin 256
abbrev F := ZMod 257
instance : Fact (Nat.Prime 257) := ⟨by norm_num⟩

/-- Byte x is the residue x + 1. -/
def res (x : Byte) : F := (x.val : F) + 1
/-- Rotate left by one bit and flip the bit that wraps. -/
def rot (x : Byte) : Byte := ⟨2 * x.val % 256 + (1 - x.val / 128), by omega⟩

theorem res_half : ∀ x : Byte, 2 * res x = 2 * (x.val : F) - 255 := by decide +kernel
theorem res_rot : ∀ x, res (rot x) = 2 * res x := by decide +kernel
theorem rot_bits : ∀ x : Byte, (rot x).val.testBit 0 = !x.val.testBit 7 ∧
    ∀ i : Fin 7, (rot x).val.testBit (i + 1) = x.val.testBit i := by decide +kernel
theorem res_val : ∀ x : Byte, (res x).val = x.val + 1 := by decide +kernel
theorem res_inj : Function.Injective res := fun x y h => by
  have := congrArg ZMod.val h; rw [res_val, res_val] at this; exact Fin.ext (by omega)
/-- The 256 bytes are F_257 less 0. -/
theorem res_range (y : F) : y ≠ 0 ↔ ∃ x, res x = y := by
  constructor
  · intro h
    have h1 : y.val ≠ 0 := by simpa using h
    have h2 := ZMod.val_lt y
    exact ⟨⟨y.val - 1, by omega⟩, ZMod.val_injective _ (by rw [res_val]; simp; omega)⟩
  · rintro ⟨x, rfl⟩ h; have := res_val x; rw [h] at this; simp at this

variable {l : ℕ}
/-- Y times a row of l + 1 bytes: shift by one, double the wrapped byte. -/
def mulY (X : Fin (l+1) → Byte) : Fin (l+1) → Byte := Fin.cons (rot (X (Fin.last l))) (Fin.init X)

section
variable {K : Type*} [CommRing K] [Algebra F K]
def ev (ζ : K) (v : Fin (l+1) → F) : K := ∑ i, algebraMap F K (v i) * ζ ^ (i : ℕ)

theorem ev_mulY {ζ : K} (h : ζ ^ (l+1) = 2) (X : Fin (l+1) → Byte) :
    ev ζ (fun i => res (mulY X i)) = ζ * ev ζ fun i => res (X i) := by
  unfold ev
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc, mul_add, mul_sum]
  simp only [mulY, Fin.cons_zero, Fin.cons_succ, res_rot, map_mul, Fin.val_zero, pow_zero, Fin.val_succ, Fin.val_last,
    Fin.val_castSucc, Fin.init, map_ofNat, ← h]
  rw [add_comm]; congr 1
  · exact sum_congr rfl fun i _ => by ring
  · ring

theorem ev_iter {ζ : K} (h : ζ ^ (l+1) = 2) (a : ℕ) (X : Fin (l+1) → Byte) :
    ev ζ (fun i => res (mulY^[a] X i)) = ζ ^ a * ev ζ fun i => res (X i) := by
  induction a with
  | zero => simp
  | succ a ih => rw [Function.iterate_succ_apply', ev_mulY h, ih]; ring

theorem ev_sum {ι : Type*} (s : Finset ι) (ζ : K) (v : ι → Fin (l+1) → F) :
    ev ζ (fun c => ∑ i ∈ s, v i c) = ∑ i ∈ s, ev ζ (v i) := by
  simp only [ev, map_sum, sum_mul]; exact sum_comm
end

/-- Slot j of a reply to rows r 0, .., r (u-1): the sum of Y^(j r_i) X_i, a vector of residues. -/
def slot {u : ℕ} (r : Fin u → ℕ) (X : Fin u → Fin (l+1) → Byte) (j : ℕ) (c : Fin (l+1)) : F :=
  ∑ i, res (mulY^[j * r i] (X i) c)

section
variable {K : Type*} [Field K] [Algebra F K]
theorem at_root {u : ℕ} {r : Fin u → ℕ} (hr : ∀ a b, r a ≡ r b [MOD 16 * (l+1)] → a = b) {ζ : K} (h : ζ ^ (l+1) = 2)
    (ho : orderOf ζ = 16 * (l+1))
    {X X' : Fin u → Fin (l+1) → Byte} (e : ∀ j < u, slot r X j = slot r X' j) (i) :
    (ev ζ fun c => res (X i c)) = ev ζ fun c => res (X' i c) := by
  have := CheckedPass.syndrome (RingHom.id K) (fun x hx => Ne.isUnit hx) (fun i => ζ ^ r i)
    (fun a b h => hr a b (ho ▸ (orderOf_pos_iff.1 (by omega)).pow_eq_pow_iff_modEq.1 h)) (fun i => ev ζ fun c => res (X i c)) (fun i => ev ζ fun c => res (X' i c))
    fun k => by
      have := congrArg (ev ζ) (e k k.2)
      unfold slot at this
      rw [ev_sum, ev_sum] at this
      simpa only [ev_iter h, ← pow_mul, mul_comm (r _)] using this
  exact congrFun this i

/-- Two vectors that agree from place m on and at m points are equal. -/
theorem of_points (Z : Finset K) {v w : Fin (l+1) → F} (hz : ∀ ζ ∈ Z, ev ζ v = ev ζ w) (hm : ∀ i : Fin (l+1), #Z ≤ i → v i = w i) :
    v = w := by
  set P : K[X] := ∑ i : Fin (l+1), monomial i (algebraMap F K (v i - w i)) with hP
  have hc (i : Fin (l+1)) : P.coeff i = algebraMap F K (v i - w i) := by
    simp only [hP, finsetSum_coeff, coeff_monomial, Fin.val_inj, sum_ite_eq', mem_univ, ite_true]
  have hd : P.degree < #Z := by
    rw [degree_lt_iff_coeff_zero]
    intro m hm'
    simp only [hP, finsetSum_coeff, coeff_monomial]
    exact sum_eq_zero fun i _ => by
      split
      · next h => rw [hm i (h ▸ hm'), sub_self, map_zero]
      · rfl
  have : P = 0 := eq_zero_of_degree_lt_of_eval_finset_eq_zero Z hd fun ζ m => by
    have := hz ζ m
    rw [hP, eval_finsetSum]
    simp only [eval_monomial]
    simp only [map_sub, sub_mul, sum_sub_distrib]
    exact sub_eq_zero.2 this
  funext i
  have h := hc i
  rw [this, coeff_zero, eq_comm, map_eq_zero] at h
  exact sub_eq_zero.1 h

theorem two_pow8 : (2 : K) ^ 8 ≠ 1 := fun h => by
  have : algebraMap F K (2 ^ 8) = algebraMap F K 1 := by rw [map_pow, map_ofNat, h, map_one]
  exact absurd ((algebraMap F K).injective this) (by decide)
theorem two_pow16 : (2 : K) ^ 16 = 1 := by
  have : (2 : F) ^ 16 = 1 := by decide
  rw [← map_ofNat (algebraMap F K) 2, ← map_pow, this, map_one]

theorem order_two_pow {i : ℕ} {ζ : K} (h : ζ ^ 2 ^ i = 2) : orderOf ζ = 16 * 2 ^ i := by
  have : orderOf ζ = 2 ^ (i + 3 + 1) := orderOf_eq_prime_pow
    (by rw [pow_add, pow_mul, h]; exact two_pow8) (by rw [add_assoc, pow_add, pow_mul, h]; exact two_pow16)
  rw [this]; ring

end

theorem roots (hL : ((l + 1 : ℕ) : F) ≠ 0) : ∃ Z : Finset (AlgebraicClosure F), #Z = l + 1 ∧ ∀ ζ ∈ Z, ζ ^ (l+1) = 2 := by
  classical
  have h2 : (2 : AlgebraicClosure F) ≠ 0 := fun h => by have := two_pow16 (K := AlgebraicClosure F); rw [h] at this; simp at this
  have hn : ((l + 1 : ℕ) : AlgebraicClosure F) ≠ 0 := by
    rw [← map_natCast (algebraMap F _)]; exact (_root_.map_ne_zero _).2 hL
  have s := separable_X_pow_sub_C (2 : AlgebraicClosure F) hn h2
  refine ⟨(X ^ (l+1) - C (2 : AlgebraicClosure F)).roots.toFinset, ?_, fun ζ m => ?_⟩
  · rw [Multiset.toFinset_card_of_nodup (nodup_roots s), IsAlgClosed.card_roots_eq_natDegree, natDegree_X_pow_sub_C]
  · have := (mem_roots s.ne_zero).1 (Multiset.mem_toFinset.1 m)
    simpa [sub_eq_zero] using this

/-- The exact code, with elements of length L = 2^m: u rows with indices distinct mod 16 L are fixed by the slots below u. -/
theorem exact_code_pow {m : ℕ} (hL : l + 1 = 2 ^ m) {u : ℕ} {r : Fin u → ℕ}
    (hr : ∀ a b, r a ≡ r b [MOD 16 * (l+1)] → a = b) {X X' : Fin u → Fin (l+1) → Byte} (e : ∀ j < u, slot r X j = slot r X' j) : X = X' := by
  obtain ⟨Z, hc, hz⟩ := roots (l := l) (by rw [hL, Nat.cast_pow]; exact pow_ne_zero _ (by decide))
  funext i c
  refine res_inj (congrFun (of_points (v := fun c => res (X i c)) (w := fun c => res (X' i c)) Z (fun ζ a => ?_) fun c hc' => ?_) c)
  · exact at_root hr (hz ζ a) (by rw [order_two_pow (hL ▸ hz ζ a), ← hL]) e i
  · have := c.2; omega

/-- With bit pos + L b of a word kept as bit b of byte pos, Y is the rotation of 8 L bits that flips the bit that wraps. -/
def bit (X : Fin (l+1) → Byte) (t : ℕ) : Bool := (X ⟨t % (l+1), Nat.mod_lt _ (by omega)⟩).val.testBit (t / (l+1))
theorem bit_mulY (X : Fin (l+1) → Byte) : bit (mulY X) 0 = !bit X (8 * (l+1) - 1) ∧ ∀ t, t + 1 < 8 * (l+1) → bit (mulY X) (t+1) = bit X t := by
  have key (X : Fin (l+1) → Byte) (c : Fin (l+1)) (b : ℕ) : bit X (c + (l+1) * b) = (X c).val.testBit b := by
    simp only [bit, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt c.2, Nat.add_mul_div_left _ _ (Nat.succ_pos l), Nat.div_eq_of_lt c.2, zero_add]
  refine ⟨?_, fun t ht => ?_⟩
  · rw [show 8 * (l+1) - 1 = (Fin.last l : ℕ) + (l+1) * 7 by simp; omega, key]
    exact (key _ 0 0).trans (rot_bits _).1
  · obtain ⟨c, b, rfl⟩ : ∃ (c : Fin (l+1)) (b : ℕ), t = c + (l+1) * b := ⟨⟨_, Nat.mod_lt t (by omega)⟩, _, (Nat.mod_add_div t (l+1)).symm⟩
    rw [key]
    induction c using Fin.lastCases with
    | last =>
      have hb : b < 7 := by simp at ht; nlinarith
      rw [show (Fin.last l : ℕ) + (l+1) * b + 1 = (0 : Fin (l+1)) + (l+1) * (b+1) by simp; ring, key]
      exact (rot_bits _).2 ⟨b, hb⟩
    | cast c => rw [show (c.castSucc : ℕ) + (l+1) * b + 1 = (c.succ : ℕ) + (l+1) * b by simp; ring, key]; rfl

end LookupBox.BoxByteCode
