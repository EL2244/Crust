import Common.Hops.Proof.Eval
import Common.Regularity.Proof.Ring
import Common.Tools.GaussMeasure
import Common.Tools.Prog
import Rime.Proof.Lemmas.Gaussian.HintRing
import Rime.Proof.Lemmas.Hints.Meas
import Rime.Proof.Oracle.Lifted.Base
import Rime.Witness.Live.Check
import Rime.Witness.Live.KeyEval
import Rime.Witness.Live.SampBase
import Shared.Circuit.Base1
import Shared.Shell.Base
import Shared.Shell.Base.Via
open Common
noncomputable section
namespace Rime.Witness.Controls
open Classical Finset Function Shared.Games Shared.GamesRime Rime.Live Rime.Lemmas.Sampler
def spike (a : ℤ) : Pair := (fun i => if i.val = 0 then a else 0, 0)
abbrev unit : Pair := spike 1
def unitBits (p : ℕ) : Bool := p = 0 || zeroBits [] [] p
set_option maxRecDepth 100000 in
theorem unit_bits : ∀ g < 44, idxOf unitBits g = (if g = 0 then 1 else 0) ∧ hiOf unitBits g = 1 ∧ loOf unitBits g = 0 ∧
    unitBits (352 + g) = false := by decide +kernel
theorem value_unit {B₁ B₂ : Blk} (m₁ : B₁.m = []) (t : 2 ^ 61 ≤ B₁.thr.getD 1 0) : value unitBits B₁ B₂ 0 = (1, false) := by
  obtain ⟨a, b, c, d⟩ := unit_bits 0 (by decide)
  have t' : ((1 * 2 ^ 60 + 0 : ℕ) : ℤ) < B₁.thr.getD 1 0 := by push_cast; omega
  unfold value magOf
  simp only [a, b, c, d, m₁, if_true, Nat.ofNat_pos, if_pos t']
  refine Prod.ext (by simp [ladSum, half]) (decide_eq_false fun e => ?_)
  rw [Int.fdiv_eq_ediv_of_nonneg _ (by positivity)] at e; omega
def unitStr : Strings := fun j y => if j.val < 5 then ofBits unitBits j y else ofBits (zeroBits [] []) j y
theorem unit_bit (i : ℕ) (hi : i < 64) : unitStr.bit i = if i = 0 then unitBits else zeroBits [] [] := by
  have z (p) (hp : 5440 ≤ p) : zeroBits [] [] p = false := by unfold zeroBits; exact if_pos hp
  split
  · next e =>
    rw [← bit_ofBits unitBits (fun p hp => by simp [unitBits, z p hp]; omega) i hi]
    funext p; simp only [Strings.bit, unitStr]; split
    · rw [if_pos (by omega)]
    · rfl
  · rw [← bit_ofBits _ z i hi]
    funext p; simp only [Strings.bit, unitStr]; split
    · rw [if_neg (by omega)]
    · rfl
attribute [local irreducible] blk value zeroBits ofBits unitStr
theorem smul_unit (a : ℕ) : a • unit = spike a := by
  refine Prod.ext (funext fun i => ?_) (smul_zero (A := Vec 6 ℤ) a)
  show a • (if i.val = 0 then (1 : ℤ) else 0) = if i.val = 0 then (a : ℤ) else 0
  split <;> simp
theorem gram_spike (a : ℤ) (m : Fin 256) : gram (spike a) m = if m.val = 0 then a ^ 2 else 0 := by
  have p (l : Fin 5) : part (spike a).1 l = if l = 0 then Pi.single 0 a else 0 := by
    funext k
    show (if k.val + 256 * l.val = 0 then a else 0) = _
    by_cases e : l = 0
    · rw [if_pos e, e, Pi.single_apply]; exact if_congr (by rw [Fin.ext_iff]; simp) rfl rfl
    · rw [if_neg e, if_neg (by have : l.val ≠ 0 := fun q => e (Fin.ext q); omega)]; rfl
  have q (l : Fin 6) : part (spike a).2 l = 0 := rfl
  have c : conj (Pi.single 0 a) = Pi.single 0 a := by
    funext k; by_cases e : k = 0
    · rw [e]; exact if_pos rfl
    · rw [conj, if_neg e, Pi.single_eq_of_ne e, Pi.single_eq_of_ne (neg_ne_zero.2 e), neg_zero]
  simp only [gram, p, q, times_zero, Pi.zero_apply, sum_const_zero, mul_zero, add_zero]
  rw [sum_eq_single 0 (fun l _ e => by rw [if_neg e, times_zero]; rfl) (fun n => (n (mem_univ _)).elim), if_pos rfl, c, times,
    sum_eq_single 0 (fun l _ e => by rw [Pi.single_eq_of_ne e, mul_zero]) (fun n => (n (mem_univ _)).elim), if_pos (Fin.zero_le _), sub_zero,
    Pi.single_eq_same, Pi.single_apply, ite_mul, zero_mul, sq]
  exact if_congr Fin.ext_iff rfl rfl
def lone (u : ℤ) : Vector ℤ 128 := .ofFn fun m => if m.val = 0 then u else 0
theorem lone_get (u : ℤ) (m : Fin 128) : (lone u)[m] = if m.val = 0 then u else 0 := by simp [lone]
theorem step_first (u b : ℤ) (c k) : mgfStep (lone u, b, c) k = mgfStep (.replicate 128 0, b, c) k := by
  have e (m : Fin 128) (n : m ≠ 0) : (lone u)[m] = (Vector.replicate 128 (0 : ℤ))[m] := by
    rw [lone_get, if_neg (show ¬ m.val = 0 from fun q => n (Fin.ext q))]; simp
  have v : (fun m : Fin 128 => if m = 0 then (0 : ℤ) else max (-2 ^ 27) (min (lone u)[m] (2 ^ 27))) = fun m : Fin 128 =>
      if m = 0 then (0 : ℤ) else max (-2 ^ 27) (min (Vector.replicate 128 (0 : ℤ))[m] (2 ^ 27)) := by
    funext m; split
    · rfl
    · next n => rw [e m n]
  have w : (fun m : Fin 128 => decide (m = 0 ∨ |(lone u)[m]| ≤ 2 ^ 27)) = fun m : Fin 128 =>
      decide (m = 0 ∨ |(Vector.replicate 128 (0 : ℤ))[m]| ≤ 2 ^ 27) := by
    funext m; by_cases n : m = 0
    · simp only [n, true_or]
    · rw [e m n]
  simp only [mgfStep, v, w]
attribute [local irreducible] mgfStep in
theorem mgf_lone (u : ℤ) : logMgf (lone u) = (1176, true) := by
  rw [← logMgf_zero, logMgf, logMgf, List.range_succ_eq_map, List.map_cons, List.foldl_cons, List.foldl_cons, step_first]
end Rime.Witness.Controls
