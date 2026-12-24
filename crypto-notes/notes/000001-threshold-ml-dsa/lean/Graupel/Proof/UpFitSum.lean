import Graupel.Proof.OffsetsAlg
import Graupel.Statement.Reductions.Ciphertexts
open Common
noncomputable section
namespace Graupel.Proof.Up
open Classical Finset Function Polynomial
open Graupel.Proof.Sign (Engine)
variable {E : Engine} {S : Setup E} {P : Finset Party} {x y : ZQ} {r s : ℝ}

theorem q6 : realQ = (Q : ℕ) := by norm_num [realQ, Graupel.Q, primes, Fin.prod_univ_succ]
theorem _root_.Graupel.EqModOne.add (h : EqModOne x r) (h' : EqModOne y s) : EqModOne (x + y) (r + s) := by
  unfold EqModOne at *; rw [map_add, h, h', AddCircle.coe_add]
theorem _root_.Graupel.EqModOne.sum {ι : Type} (I : Finset ι) {x : ι → ZQ} {r : ι → ℝ} (h : ∀ i ∈ I, EqModOne (x i) (r i)) :
    EqModOne (∑ i ∈ I, x i) (∑ i ∈ I, r i) := by
  induction I using Finset.induction_on with
  | empty => simp [EqModOne]
  | insert a I ha ih =>
    rw [sum_insert ha, sum_insert ha]; exact (h a (mem_insert_self ..)).add (ih fun i hi => h i (mem_insert_of_mem hi))
theorem _root_.Graupel.EqModOne.times (h : EqModOne x r) (z : ℤ) : EqModOne (z * x) (z * r) := by
  unfold EqModOne at *; rw [← zsmul_eq_mul, map_zsmul, h, ← zsmul_eq_mul, AddCircle.coe_zsmul]
theorem _root_.Graupel.EqModOne.shift (h : EqModOne x r) (z : ℤ) (e : s = r + z) : EqModOne x s := by
  unfold EqModOne at *
  rw [h, e, AddCircle.coe_add, (AddCircle.coe_eq_zero_iff (x := (z : ℝ)) _).2 ⟨z, by simp⟩, add_zero]
theorem aims_nat (n : ℕ) : EqModOne n (n / realQ) := by unfold EqModOne; rw [q6, ZMod.toAddCircle_natCast]
theorem aims_val (x : ZQ) : EqModOne x (x.val / realQ) := by simpa using aims_nat x.val
theorem _root_.Graupel.EqModOne.differ (h : EqModOne x r) (h' : EqModOne x s) : ∃ z : ℤ, r = s + z := by
  obtain ⟨z, e⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).1 ((AddCircle.coe_sub 1 r s).trans (sub_eq_zero.2 (h.symm.trans h')))
  exact ⟨z, by simp at e; linarith⟩
theorem aims_dot (a : LockRow ℤ) {v : Vec 4 ZQ} {u : Vec 4 ℝ} (h : ∀ i, EqModOne (v i) (u i)) (i : Fin 256) :
    EqModOne (lockDot (fun c e => (a c e : ZQ)) v i) (lockDot (fun c e => (a c e : ℝ)) u i) :=
  .sum _ fun c _ => .sum _ fun e _ => by
    have := (h (finProdFinEquiv (c, e))).times (if e ≤ i then a c (i - e) else -a c (i - e))
    split_ifs at this ⊢ <;> simpa using this

namespace Setup
theorem Fits.roster (h : S.Fits) : S.roster.Fits := Offsets.meets _ _ (fun _ => rfl) (fun _ => h.room.1) fun _ => h.few
theorem Fits.nonempty (h : S.Fits) (t : S.Takes P) : (P \ S.bad).Nonempty :=
  sdiff_nonempty.2 fun e => absurd (h.few.trans_le t.2) (not_lt.2 (card_le_card e))
theorem Takes.card_le (t : S.Takes P) : #P ≤ S.n := by
  refine (card_le_card fun j hj => (mem_filter.2 ⟨mem_univ _, t.1 j hj⟩ : j ∈ ({i | i.val < S.n} : Finset Party))).trans ?_
  rw [Fin.card_filter_val_lt]; exact min_le_right ..
theorem sum_least (h : P.Nonempty) (c : S.R) : ∑ j ∈ P, (if IsLeast (P : Set Party) j then c else 0) = c :=
  (sum_eq_single_of_mem _ (min'_mem P h) fun _ _ hk => if_neg fun e => hk (e.unique (isLeast_min' P h))).trans
    (if_pos (isLeast_min' P h))
end Setup
end Graupel.Proof.Up
