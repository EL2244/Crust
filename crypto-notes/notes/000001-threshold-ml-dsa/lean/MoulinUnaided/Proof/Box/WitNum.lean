import Common.Hops.Proof.Eval
import Common.Tools.Prog
import Shared.Gauss.Hints.HintRing
import Moulin.Model.Window.Defs
import MoulinUnaided.Proof.Box.AlgRingRoot
import MoulinUnaided.Proof.Box.BaseRows
open Moulin.Proof
noncomputable section
namespace MoulinUnaided.Box.Wit
open Classical Finset Function Shared.Games Common
open Shared.Gauss (Chal times conj)
open Moulin.Proof.Box (Ora X)

def ball : Out := fun i => if i.val ≤ 8 then 0 else 255
def table : Table
  | .h y => if y.length = 48 then ball else fun i => (y.drop 64).getD i 0
  | .a _ => fun _ _ _ => 1
  | .tie rid _ => fun _ _ => rid 0
def unit1 : Chal := fun k => if k = 0 then 1 else 0
theorem length_take (n : ℕ) (h : n ≤ 256) (o : Out) : (take n o).length = n := by
  rw [take, List.length_take, List.length_ofFn, min_eq_left h]
theorem conj_one : conj unit1 = unit1 := funext fun m => by
  by_cases h : m = 0 <;> simp [conj, unit1, h]
theorem times_one (a : Chal) : times a unit1 = a := funext fun k => by simp [times, unit1]
theorem sides_one (f : Fin 256 → ℤ) : sides (fun i => unit1 i * f i) = 0 := sum_eq_zero fun i hi => by
  rw [unit1, if_neg fun e => by simp [e] at hi, zero_mul]

def signs1 : Signs := (fun i => if i = 0 then 5 else 4, fun _ => 4)
def key1 : Pair := (fun i => if i = 0 then 1 else 0, 0)
theorem key_one' : keyOf signs1 = key1 := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => rfl)
  simp only [keyOf, signs1, key1]
  split_ifs <;> rfl
theorem pair_zero (j : Fin 5) (e : Fin 256) : finProdFinEquiv (j, e) = (0 : Fin (5 * 256)) ↔ j = 0 ∧ e = 0 :=
  (finProdFinEquiv.apply_eq_iff_eq (y := (0, 0))).trans Prod.mk_inj
theorem key1_pair (j : Fin 5) (e : Fin 256) : key1.1 (finProdFinEquiv (j, e)) = if j = 0 ∧ e = 0 then 1 else 0 :=
  if_congr (pair_zero j e) rfl rfl
theorem ring_one {F : Type} [CommRing F] (a : Fin 256 → F) (j : Fin 5) (k : Fin 256) :
    ringMul a (fun i => (key1.1 i : F)) j k = if j = 0 then a k else 0 := by
  simp only [ringMul, key1_pair]
  by_cases h : j = 0 <;> simp [h]
theorem paired_one (a b : ℤ) (x : Pair) (k) : paired a b x key1 k = a * part x.1 0 k := by
  have p (j : Fin 5) : conj (part key1.1 j) = if j = 0 then unit1 else 0 := by
    have : part key1.1 j = if j = 0 then unit1 else 0 := funext fun e => by
      rw [part, key1_pair]
      by_cases h : j = 0 <;> simp [h, unit1]
    rw [this]; split_ifs
    · exact conj_one
    · funext m; simp [conj]
  have z (j : Fin 6) : conj (part key1.2 j) = 0 := funext fun m => by simp [conj, part, key1]
  have t (a : Chal) : times a 0 k = 0 := by simp [times]
  simp only [paired, p, z, t, sum_const_zero, mul_zero, add_zero]
  rw [sum_eq_single 0 (fun j _ h => by rw [if_neg h, t]) (absurd (mem_univ _)), if_pos rfl, times_one]
theorem gram_one (r : Moulin.Proof.Row) (k) : gram r key1 k = r.sc1 ^ 2 * unit1 k := by
  rw [gram, paired_one, part, key1_pair]; simp [unit1]
theorem gram'_one (c : Moulin.Proof.Class) : gram' c.row key1 = unit1 := funext fun k => by
  rw [gram', gram_one, Int.mul_ediv_cancel_left _ (by cases c <;> decide)]
theorem passes_one (c : Moulin.Proof.Class) : Passes c.row key1 ∧ Moulin.Proof.bits c.row key1 = (true, true) := by
  have : sides (unit1 · ^ 2) = 0 := by simp only [sq, sides_one]
  rw [Passes, Moulin.Proof.bits, gram'_one, this]
  cases c <;> decide +kernel
def ones : Mat := fun _ _ _ => 1
theorem opened_one : opened ones key1 1 = fun _ => ((q + 1 : ℕ) : Moulin.Fp) := funext fun c => by
  have := ring_one (F := ℤ) (fun _ => (1 : Fq).valMinAbs)
  simp only [Int.cast_id] at this
  simp only [opened, ones, this, sum_ite_eq', mem_univ, if_true]
  rw [show (1 : Fq).valMinAbs = 1 by decide +kernel]
  simp [key1]; norm_num
theorem app_one : ones.app (modq key1.1) ≠ 0 := fun e => by
  have := congrFun e 0
  simp only [Mat.app, ones, show modq key1.1 = fun i => (key1.1 i : Fq) from rfl, ring_one, sum_ite_eq', mem_univ, if_true] at this
  exact (by decide +kernel : (1 : Fq) ≠ 0) this

def block0 : Block := (fun _ => true, fun _ => (fun k => Nat.testBit 1423 k, fun k => k.val < 3))
def coin (acc : Prop) : Coin := (fun i => if acc ∧ i = 10 then 0 else ⟨2 ^ 46 - 1, by decide⟩, fun _ => false)
end MoulinUnaided.Box.Wit
