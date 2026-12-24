import Rime.Counted.Proof.Library.IntPad
import Rime.Counted.Proof.Library.ShapeRecMore
import Rime.Proof.ExpandA.MathNtt
open Common.Slots
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 8000
set_option exponentiation.threshold 400
namespace Rime.Counted.Steering.In
open Classical Finset Cost.Val
open Rime
open Common (q Bytes Mat Vec Fq Out Pair Prog PK Sig scale modq high sampleInBall w1Encode modpm ringMul)
open Common.Negacyclic (divNat_pair modNat_pair pair_div_mod)
open Cost.Data (code)
variable {v w : _root_.Cost.Val} {a b k m m' n N : ℕ}
open Rime.Wide (Poly brv zeta ntt intt)
open Common.Slots (ev ev_elt_app elt zeta_order)

theorem root_pow {a b : ℕ} (h : a % 512 = b % 512) : (1753 : Fq) ^ a = 1753 ^ b := by
  have one : (1753 : Fq) ^ 512 = 1 := zeta_order ▸ pow_orderOf_eq_one _
  rw [pow_eq_pow_mod a one, pow_eq_pow_mod b one, h]
def place (i : ℕ) : Fin 256 := .ofNat _ (i % 2 ^ 8)
def lower (s i : ℕ) : ℕ := i / 2 ^ (s + 1) * 2 ^ (s + 1) + i % 2 ^ s
def rootAt (s i : ℕ) : ℕ := 128 / 2 ^ s + i / 2 ^ (s + 1)
def fwd (Z X : Wide.Poly) (s : ℕ) (i : Fin 256) : Fq :=
  if i.val % 2 ^ (s + 1) < 2 ^ s then X (place (lower s i)) + Z (place (rootAt s i)) * X (place (lower s i + 2 ^ s))
  else X (place (lower s i)) - Z (place (rootAt s i)) * X (place (lower s i + 2 ^ s))
def bwd (Z X : Wide.Poly) (s : ℕ) (i : Fin 256) : Fq :=
  if i.val % 2 ^ (s + 1) < 2 ^ s then X (place (lower s i)) + X (place (lower s i + 2 ^ s))
  else (X (place (lower s i)) - X (place (lower s i + 2 ^ s))) * Z (place (rootAt s i))
def roots (k : Fin 256) : Fq := 1753 ^ brv k
def inverses (k : Fin 256) : Fq := 1753 ^ (512 - brv k)
def stage (w : Wide.Poly) (s : ℕ) (i : Fin 256) : Fq := ∑ j ∈ range (256 / 2 ^ s), w (place (2 ^ s * j + i % 2 ^ s)) * (zeta i ^ 2 ^ s) ^ j
theorem exponents : ∀ s < 8, ∀ i < 256, brv i < 256 ∧
    (2 * brv (lower s i % 2 ^ 8 % 256) + 1) * 2 ^ (s + 1) % 512 = (2 * brv i + 1) * 2 ^ (s + 1) % 512 ∧
    (2 * brv ((lower s i + 2 ^ s) % 2 ^ 8 % 256) + 1) * 2 ^ (s + 1) % 512 = (2 * brv i + 1) * 2 ^ (s + 1) % 512 ∧
    (2 * brv i + 1) * 2 ^ s % 512 = (brv (rootAt s i % 2 ^ 8 % 256) + if i % 2 ^ (s + 1) < 2 ^ s then 0 else 256) % 512 := by
  rewrite [Rime.Wide.brv_fun]; decide +kernel
theorem places : ∀ s < 8, ∀ i < 256, let l := lower s i % 2 ^ 8 % 256; let h := (lower s i + 2 ^ s) % 2 ^ 8 % 256
    l % 2 ^ (s + 1) = i % 2 ^ s ∧ h % 2 ^ (s + 1) = i % 2 ^ s + 2 ^ s ∧ lower s l = lower s i ∧ lower s h = lower s i ∧
    rootAt s l = rootAt s i ∧ rootAt s h = rootAt s i ∧ i % 2 ^ s < 2 ^ s ∧ (if i % 2 ^ (s + 1) < 2 ^ s then l else h) = i ∧
    256 / 2 ^ s = 2 * (256 / 2 ^ (s + 1)) := by
  decide +kernel
theorem sum_halves (f : ℕ → Fq) : ∀ n, ∑ j ∈ range (2 * n), f j = ∑ j ∈ range n, f (2 * j) + ∑ j ∈ range n, f (2 * j + 1)
  | 0 => by simp
  | n + 1 => by rw [Nat.mul_succ, sum_range_succ, sum_range_succ, sum_halves f n, sum_range_succ, sum_range_succ]; ring
theorem fwd_stage (w : Wide.Poly) {s : ℕ} (hs : s < 8) : fwd roots (stage w (s + 1)) s = stage w s := funext fun i => by
  obtain ⟨-, e1, e2, e3⟩ := exponents s hs i i.isLt
  obtain ⟨p1, p2, -, -, -, -, -, -, p3⟩ := places s hs i i.isLt
  have z1 : zeta (place (lower s i)) ^ 2 ^ (s + 1) = (zeta i ^ 2 ^ s) ^ 2 := by
    simp only [zeta, ← pow_mul, mul_assoc, ← pow_succ]; exact root_pow e1
  have z2 : zeta (place (lower s i + 2 ^ s)) ^ 2 ^ (s + 1) = (zeta i ^ 2 ^ s) ^ 2 := by
    simp only [zeta, ← pow_mul, mul_assoc, ← pow_succ]; exact root_pow e2
  have z3 : zeta i ^ 2 ^ s = roots (place (rootAt s i)) * if i.val % 2 ^ (s + 1) < 2 ^ s then 1 else -1 := by
    rw [zeta, ← pow_mul, root_pow e3, pow_add]; split_ifs; exacts [rfl, congrArg _ zeta_pow]
  have e : stage w s i = stage w (s + 1) (place (lower s i)) + zeta i ^ 2 ^ s * stage w (s + 1) (place (lower s i + 2 ^ s)) := by
    simp only [stage, z1, z2, p3, sum_halves, mul_sum, show (place (lower s i)).val % 2 ^ (s + 1) = _ from p1,
      show (place (lower s i + 2 ^ s)).val % 2 ^ (s + 1) = _ from p2]
    congr 1 <;> refine sum_congr rfl fun j _ => ?_
    · rw [← pow_mul _ 2 j, show 2 ^ s * (2 * j) = 2 ^ (s + 1) * j by ring]
    · rw [show 2 ^ s * (2 * j + 1) + i % 2 ^ s = 2 ^ (s + 1) * j + (i % 2 ^ s + 2 ^ s) by ring]; ring
  rw [e, z3, fwd]; split_ifs <;> ring
theorem place_self (i : Fin 256) : place i = i := Fin.ext (by have := i.isLt; rw [place, Fin.val_ofNat]; omega)
theorem stage_eight (w : Wide.Poly) : stage w 8 = w := funext fun i => by
  have := i.isLt
  rw [stage, show 256 / 2 ^ 8 = 1 from rfl, sum_range_one, pow_zero, mul_one, show 2 ^ 8 * 0 + i.val % 2 ^ 8 = i by omega, place_self]
theorem stage_zero (w : Wide.Poly) : stage w 0 = ntt w := funext fun i => by
  simp only [stage, pow_zero, Nat.div_one, one_mul, Nat.mod_one, add_zero, pow_one, sum_range, place_self, Rime.Wide.ntt_form]
def forth (Z w : Wide.Poly) : ℕ → Wide.Poly | 0 => w | i + 1 => fwd Z (forth Z w i) (7 - i)
def back (Z w : Wide.Poly) : ℕ → Wide.Poly | 0 => w | i + 1 => bwd Z (back Z w i) i
theorem forth_stage (w : Wide.Poly) : ∀ i ≤ 8, forth roots w i = stage w (8 - i)
  | 0, _ => (stage_eight w).symm
  | i + 1, h => by rw [forth, forth_stage w i (by omega), show 8 - i = 7 - i + 1 by omega, fwd_stage w (by omega), show 8 - (i + 1) = 7 - i by omega]
theorem forth_eq (w : Wide.Poly) : forth roots w 8 = ntt w := (forth_stage w 8 le_rfl).trans (stage_zero w)
theorem bwd_fwd (X : Wide.Poly) (y : Fq) {s : ℕ} (hs : s < 8) : bwd inverses (fun i => y * fwd roots X s i) s = fun i => 2 * y * X i := funext fun i => by
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, -⟩ := places s hs i i.isLt
  have one (k : Fin 256) : roots k * inverses k = 1 := by
    have := (exponents 0 (by omega) k k.isLt).1
    rw [roots, inverses, ← pow_add, root_pow (b := 0) (by omega), pow_zero]
  simp only [bwd, fwd, place, Fin.val_ofNat, p1, p2, p3, p4, p5, p6, p7, if_true, show ¬ i.val % 2 ^ s + 2 ^ s < 2 ^ s by omega, if_false]
  split_ifs with g
  · rw [if_pos g] at p8
    rw [show Fin.ofNat 256 (lower s i % 2 ^ 8) = i from Fin.ext p8]; ring
  · rw [if_neg g] at p8
    rw [show Fin.ofNat 256 ((lower s i + 2 ^ s) % 2 ^ 8) = i from Fin.ext p8]
    linear_combination 2 * y * X i * one (Fin.ofNat 256 (rootAt s i % 2 ^ 8))
theorem back_stage (w : Wide.Poly) : ∀ i ≤ 8, back inverses (ntt w) i = fun k => 2 ^ i * stage w i k
  | 0, _ => by simp [back, stage_zero]
  | i + 1, h => by
    rw [back, back_stage w i (by omega), ← fwd_stage w (show i < 8 by omega), bwd_fwd _ _ (by omega)]
    simp only [pow_succ, mul_comm]
theorem back_eq (a : Wide.Poly) : (fun k => back inverses a 8 k * 8347681) = intt a := by
  obtain ⟨w, rfl⟩ := Wide.rightInverse.surjective a
  rw [back_stage w 8 le_rfl, stage_eight, Wide.intt_ntt]
  funext k
  rw [mul_right_comm, show (2 : Fq) ^ 8 * 8347681 = 1 by decide +kernel, one_mul]
theorem app_eq (A : Mat) (x : Vec 5 Fq) (r : Fin 6) : (fun k => A.app x (finProdFinEquiv (r, k))) =
    intt fun i => ((∑ j, (ntt (A r j) i).val * (ntt (elt x j) i).val : ℕ) : Fq) := by
  have root (i : Fin 256) : zeta i ^ 256 = -1 := by
    rw [zeta, ← pow_mul, root_pow (b := 256) (by omega)]; exact zeta_pow
  rw [← Wide.intt_ntt fun k => A.app x (finProdFinEquiv (r, k))]
  refine congrArg intt (funext fun i => (Wide.ntt_form _ i).trans ((ev_elt_app (root i) A x r).trans ?_))
  simp only [Nat.cast_sum, Nat.cast_mul, ZMod.natCast_zmod_val, Wide.ntt_form]; rfl
end Rime.Counted.Steering.In
