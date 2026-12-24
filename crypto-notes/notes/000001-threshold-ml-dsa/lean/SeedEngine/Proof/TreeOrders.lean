import SeedEngine.Statement.Turned
import SeedEngine.Proof.Tree

/-! # The tree of the link: the new variable last, and the new variable first -/
noncomputable section
namespace SeedEngine.Proof
open Finset Function Classical Common Stage
namespace TreeAt
variable {K : Type} [CommRing K] {pos : ℕ → ℕ}

theorem putAt_last (h : ∀ k, pos k = k) {A : Type} (x : List A) (b : A) : putAt pos x b = x ++ [b] := by
  simp [putAt_eq, h]

theorem putAt_first (h : ∀ k, pos k = 0) {A : Type} (x : List A) (b : A) : putAt pos x b = b :: x := by
  simp [putAt_eq, h]

theorem testBit_indexOf (x : List Bool) (i : ℕ) : (indexOf x).testBit i = x.getD i false := by
  induction x generalizing i with
  | nil => simp [indexOf]
  | cons b x ih =>
    cases i with
    | zero => cases b <;> simp [indexOf, Nat.testBit_zero]
    | succ i =>
      rw [Nat.testBit_succ, indexOf, show (2 * indexOf x + b.toNat) / 2 = indexOf x by cases b <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega, ih]
      rfl

theorem sum_range_double {A : Type} [AddCommMonoid A] (f : ℕ → A) (n : ℕ) :
    ∑ i ∈ range (2 * n), f i = ∑ i ∈ range n, (f (2 * i) + f (2 * i + 1)) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [mul_add, mul_one, sum_range_succ, sum_range_succ, ih, sum_range_succ, add_assoc]

variable [CharP K 2]

theorem extend_indexOf (u : List K) (T : ℕ → K) : extend u (fun x => T (indexOf x)) = extendIndex u T := by
  induction u generalizing T with
  | nil => simp [extend, extendIndex, indexOf]
  | cons a u ih =>
    have e0 : ∀ n i, (2 * n).testBit (i + 1) = n.testBit i := fun n i => by
      rw [Nat.testBit_succ, show 2 * n / 2 = n by omega]
    have e1 : ∀ n i, (2 * n + 1).testBit (i + 1) = n.testBit i := fun n i => by
      rw [Nat.testBit_succ, show (2 * n + 1) / 2 = n by omega]
    have z0 : ∀ n, (2 * n).testBit 0 = false := fun n => by simp [Nat.testBit_zero]
    have z1 : ∀ n, (2 * n + 1).testBit 0 = true := fun n => by simp [Nat.testBit_zero]
    simp only [extend, indexOf, Bool.toNat_false, Bool.toNat_true, add_zero]
    rw [ih fun n => T (2 * n), ih fun n => T (2 * n + 1)]
    simp only [extendIndex, List.length_cons, pow_succ', sum_range_double, prod_range_succ', e0, e1, z0, z1,
      List.getD_cons_succ, List.getD_cons_zero, mul_sum, ← sum_add_distrib, Bool.toNat_false, Bool.toNat_true, Nat.cast_zero,
      Nat.cast_one]
    refine sum_congr rfl fun n _ => ?_
    rw [show 1 + a + 1 = a by linear_combination LinkTree.two (K := K)]
    ring

end TreeAt
open TreeAt

theorem orderLast : OrderLast := fun K _ pos h => by
  have hb : belowAt (K := K) pos = below := by
    funext V n
    induction n with
    | zero => rfl
    | succ n ih => funext x; simp only [belowAt, below, ih, putAt_last h]
  have hs : stepAt (K := K) pos = step := by funext t p z; simp only [stepAt, step, putAt_last h]
  have hc : childAt (K := K) pos = child := by funext t V d y b; simp only [childAt, child, putAt_last h, hb]
  have ha : afterAt (K := K) pos = after := by
    funext c p z i
    induction i with
    | zero => rfl
    | succ i ih => simp only [afterAt, after, ih, hs]
  refine ⟨hb, hs, hc, ?_, ?_, ha, ?_⟩
  · funext t V d; simp only [truthAt, truth, hc]
  · funext t V d; simp only [partAt, part, hc]
  · funext V d c p z; simp only [AcceptsAt, Accepts, ha]

theorem orderFirst : OrderFirst := fun K _ _ pos h T d => by
  have hb : ∀ n x, belowAt pos (fun x => T (indexOf x)) n x = layerOf T n (indexOf x) := fun n => by
    induction n with
    | zero => exact fun _ => rfl
    | succ n ih => intro x; simp [belowAt, layerOf, ih, putAt_first h, indexOf]
  refine ⟨testBit_indexOf, hb, fun u => extend_indexOf u T, fun t y => ?_, fun t p z => ?_⟩
  · simp only [childAt, putAt_first h, extend, hb, indexOf, ← extend_indexOf]
    simp [CharTwo.add_self_eq_zero]
  · simp only [stepAt, putAt_first h]
    split_ifs
    · rfl
    · congr 1; ring

theorem turnedFirst : TurnedFirst := fun K _ pos h => by
  have hs : stepAt (K := K) pos = turn := by
    funext t p z
    simp only [stepAt, turn, step, putAt_first h]
    split_ifs <;> rfl
  have ha : afterAt (K := K) pos = turned := by
    funext c p z i
    induction i with
    | zero => rfl
    | succ i ih => simp only [afterAt, turned, ih, hs]
  exact ⟨hs, ha, by funext V d c p z; simp only [AcceptsAt, AcceptsTurned, ha]⟩

end SeedEngine.Proof
