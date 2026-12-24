import Aggregate.Inner.Statement.BoolHalf
import Aggregate.Outer.Proof.Constraints.Aff
open Aggregate.Circuit.Rounds.Zerocheck

open Finset Aggregate.Circuit Aggregate.Circuit.Compact Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Circ
open Aggregate.Iop.Front
open scoped Classical

namespace Aggregate.Iop.Inner.BoolProof

variable {E : Type} [Field E]

def dl (a b : ℕ) : E := if a = b then 1 else 0

theorem sum_dl {n a : ℕ} (ha : a < n) (F : ℕ → E) : ∑ b ∈ range n, dl a b * F b = F a := by
  rw [sum_eq_single a]
  · simp [dl]
  · intro b _ hb; simp [dl, Ne.symm hb]
  · intro h; exact absurd (mem_range.2 ha) h

theorem sum_dl' {n a : ℕ} (ha : a < n) (F : ℕ → E) : ∑ b ∈ range n, dl b a * F b = F a := by
  rw [← sum_dl ha F]; exact sum_congr rfl fun b _ => by simp only [dl, eq_comm]

theorem drop_bits (a y : ℕ) : drop a (bitsOf y : ℕ → E) = bitsOf (y / 2 ^ a) := by
  funext k; simp only [drop, bitsOf, Nat.testBit_div_two_pow, add_comm]

theorem eqv_bits_mod [CharP E 2] (a y : ℕ) {l : ℕ} (hl : l < 2 ^ a) :
    eqv a (bitsOf y : ℕ → E) l = dl (y % 2 ^ a) l := by
  rw [eqv_congr (p' := bitsOf (y % 2 ^ a)) (fun b hb => by
    simp only [bitsOf, Nat.testBit_mod_two_pow, hb, decide_true, Bool.true_and]),
    eqv_bits (Nat.mod_lt _ (by positivity)) hl, dl]

theorem sum25 (F : ℕ → E) : ∑ i ∈ range 25, F i = ∑ y : Fin 5, ∑ x : Fin 5, F (x + 5 * y) := by
  rw [show (25 : ℕ) = 5 * 5 from rfl, sum_mul_range, ← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun y _ => ?_
  rw [← Fin.sum_univ_eq_sum_range (fun l => F (5 * y + l))]
  exact sum_congr rfl fun x _ => by rw [add_comm]

variable (D : Drawn E)

def pB (wt : ℕ → E) (b l : ℕ) : E :=
  ∑ i ∈ range 25, (D.lag ((b + rotOf i) % 64) * (dl l i + ∑ y ∈ range 5, dl l ((i % 5 + 4) % 5 + 5 * y)) +
    D.lag ((b + (rotOf i + 1)) % 64) * ∑ y ∈ range 5, dl l ((i % 5 + 1) % 5 + 5 * y)) * wt (dst i)

theorem cr_bits [CharP E 2] (y d : ℕ) : Bool8.cr D (bitsOf y) d = D.lag ((y % 64 + d) % 64) := by
  rw [Bool8.cr, sum_congr rfl fun b hb => by
    rw [eqv_bits_mod 6 y (show b < 2 ^ 6 from mem_range.1 hb)]]
  exact sum_dl (Nat.mod_lt _ (by norm_num)) fun b => D.lag ((b + d) % 64)

theorem pulled_bits [CharP E 2] (wt : ℕ → E) (y y' : ℕ) :
    Bool8.pulled D wt (bitsOf y) (eqv 5 (bitsOf y')) = pB D wt (y % 64) (y' % 32) := by
  have h : ∀ i < 32, eqv 5 (bitsOf y' : ℕ → E) i = dl (y' % 32) i := fun i hi => eqv_bits_mod 5 y' hi
  have hc : ∀ x < 5, ∑ y ∈ range 5, eqv 5 (bitsOf y' : ℕ → E) (x + 5 * y) =
      ∑ y ∈ range 5, dl (y' % 32) (x + 5 * y) := fun x hx =>
    sum_congr rfl fun y hy => h _ (by have := mem_range.1 hy; omega)
  unfold Bool8.pulled pB
  refine sum_congr rfl fun i hi => ?_
  have := mem_range.1 hi
  simp only [cr_bits]
  rw [h i (by omega), hc _ (Nat.mod_lt _ (by norm_num)), hc _ (Nat.mod_lt _ (by norm_num))]

def lam (wt : ℕ → E) (St : Zerocheck.St) : E :=
  ∑ y : Fin 5, ∑ x : Fin 5, wt (x + 5 * y) * ∑ s : Fin 64, D.lag s * Chi.bit (Zerocheck.lin St x y s)

theorem shift (f : Fin 64 → E) (r : Fin 64) :
    ∑ s : Fin 64, D.lag s * f (s - r) = ∑ b : Fin 64, D.lag ((b + r : ℕ) % 64) * f b := by
  rw [← Equiv.sum_comp (Equiv.addRight r)]
  refine sum_congr rfl fun b _ => ?_
  simp only [Equiv.coe_addRight, add_sub_cancel_right, Fin.val_add]

theorem lane_facts : ∀ x y : Fin 5, dst (x + 5 * y) = (y : ℕ) + 5 * ((2 * x + 3 * y : Fin 5) : ℕ) ∧
    rotOf (x + 5 * y) = (rhoOff y x : ℕ) ∧ y + 3 * (2 * x + 3 * y) = x ∧
    (((x : ℕ) + 5 * y) % 5 + 4) % 5 = (x - 1 : Fin 5) ∧ (((x : ℕ) + 5 * y) % 5 + 1) % 5 = (x + 1 : Fin 5) := by
  decide

theorem adjoint [CharP E 2] (wt : ℕ → E) (St : Zerocheck.St) (S : ℕ → ℕ → E)
    (hS : ∀ (x y : Fin 5) (b : Fin 64), S (x + 5 * y) b = Chi.bit (St x y b)) :
    ∑ l ∈ range 32, ∑ b ∈ range 64, pB D wt b l * S l b = lam D wt St := by
  have hcol : ∀ (x : Fin 5) (b : Fin 64), ∑ y ∈ range 5, S (x + 5 * y) b = Chi.bit (colPar St x b) := by
    intro x b
    rw [← Fin.sum_univ_eq_sum_range (fun y => S (x + 5 * y) b)]
    simp only [hS, Fin.sum_univ_five, colPar, Chi.bit_xor]; ring
  have h1 : ∀ b, ∑ l ∈ range 32, pB D wt b l * S l b = ∑ i ∈ range 25,
      (D.lag ((b + rotOf i) % 64) * (S i b + ∑ y ∈ range 5, S ((i % 5 + 4) % 5 + 5 * y) b) +
        D.lag ((b + (rotOf i + 1)) % 64) * ∑ y ∈ range 5, S ((i % 5 + 1) % 5 + 5 * y) b) * wt (dst i) := by
    intro b
    simp only [pB, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun i hi => ?_
    have hi := mem_range.1 hi
    have hc : ∀ x < 5, ∑ l ∈ range 32, (∑ y ∈ range 5, dl l (x + 5 * y)) * S l b =
        ∑ y ∈ range 5, S (x + 5 * y) b := fun x hx => by
      simp only [sum_mul]; rw [sum_comm]
      exact sum_congr rfl fun y hy => sum_dl' (by have := mem_range.1 hy; omega) fun l => S l b
    rw [← hc _ (Nat.mod_lt _ (by norm_num)), ← hc _ (Nat.mod_lt _ (by norm_num)),
      ← sum_dl' (show i < 32 by omega) fun l => S l b, ← sum_add_distrib, mul_sum, mul_sum,
      ← sum_add_distrib, sum_mul]
    exact sum_congr rfl fun l _ => by ring
  rw [sum_comm, sum_congr rfl fun b _ => h1 b, sum_comm, sum25, lam, ← Fintype.sum_prod_type',
    ← Fintype.sum_prod_type']
  refine Fintype.sum_bijective (fun p : Fin 5 × Fin 5 => (2 * p.2 + 3 * p.1, p.1)) (by decide) _ _
    fun p => ?_
  obtain ⟨y, x⟩ := p
  obtain ⟨f1, f2, f3, f4, f5⟩ := lane_facts x y
  simp only [f1, f2, f4, f5]
  have e : ∀ s : Fin 64, (Chi.bit (Zerocheck.lin St y (2 * x + 3 * y) s) : E) =
      (Chi.bit (St x y (s - rhoOff y x)) + Chi.bit (colPar St (x - 1) (s - rhoOff y x))) +
        Chi.bit (colPar St (x + 1) (s - (rhoOff y x + 1))) := fun s => by
    simp only [Zerocheck.lin, piStep, Zerocheck.rho, theta, f3, Chi.bit_xor, sub_sub, add_assoc]
  simp only [e, mul_add (D.lag _) (_ + _), sum_add_distrib]
  rw [shift D fun b => Chi.bit (St x y b) + Chi.bit (colPar St (x - 1) b),
    shift D fun b => Chi.bit (colPar St (x + 1) b), ← sum_add_distrib, ← sum_mul, mul_comm,
    ← Fin.sum_univ_eq_sum_range (fun b => D.lag ((b + rhoOff y x) % 64) * (S (x + 5 * y) b +
      ∑ y ∈ range 5, S ((x - 1 : Fin 5) + 5 * y) b) + D.lag ((b + (rhoOff y x + 1)) % 64) *
        ∑ y ∈ range 5, S ((x + 1 : Fin 5) + 5 * y) b) 64]
  refine congrArg _ (sum_congr rfl fun b _ => ?_)
  rw [hS, hcol, hcol, Fin.val_add (rhoOff y x) 1, Nat.add_mod_mod]
  rfl

end Aggregate.Iop.Inner.BoolProof
