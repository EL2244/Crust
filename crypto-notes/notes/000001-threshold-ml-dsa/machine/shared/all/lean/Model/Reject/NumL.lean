import Model.Reject.Pieces3
import Model.Reject.Pieces4
import Model.Reject.Urn
set_option linter.unusedSectionVars false
namespace Rej
open Lean.Grind Sig Sig.Exp Sig.Nonce Sm
open Sig.RealForm (sqrt sqrt_spec sqrt_le)
open Sig.Real (ofRat)
open Sig.Noise (mul_le_left mul_le_right mul_nonneg' mul_pos')
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo

namespace Num

@[inline] noncomputable def force {α : Type} (x : Nat) (k : Nat → α) : α := Nat.rec (k 0) (fun n _ => k (Nat.succ n)) x
theorem force_eq {α : Type} (x : Nat) (k : Nat → α) : force x k = k x := by cases x <;> rfl

noncomputable def axpy (x : Nat) (b : List Nat) : List Nat → List Nat :=
  List.rec (fun acc => acc) (fun y _ ih acc => force (Nat.add (Nat.mul x y) (acc.headD 0)) fun s => s :: ih acc.tail) b
noncomputable def convL (a b : List Nat) : List Nat := List.rec [] (fun x _ ih => axpy x b (0 :: ih)) a
noncomputable def normK (l : List Nat) : (List Nat → List Nat) → List Nat :=
  List.rec (fun k => k []) (fun x _ ih k => force x fun x' => ih fun t => k (x' :: t)) l
noncomputable def normL (l : List Nat) : List Nat := normK l id
noncomputable def convT (T : Nat) (a b : List Nat) : List Nat := normL ((convL a b).take T)

theorem normK_eq (l : List Nat) : ∀ k, normK l k = k l := by
  induction l with
  | nil => intro k; rfl
  | cons x l ih => intro k; show force x (fun x' => normK l fun t => k (x' :: t)) = _; rw [force_eq]; exact ih _
theorem normL_eq (l : List Nat) : normL l = l := normK_eq l id

theorem axpy_getD (x : Nat) (b : List Nat) : ∀ (acc : List Nat) (m : Nat),
    (axpy x b acc).getD m 0 = x * b.getD m 0 + acc.getD m 0 := by
  induction b with
  | nil => intro acc m; show acc.getD m 0 = _; simp
  | cons y b ih =>
    intro acc m
    show (force (Nat.add (Nat.mul x y) (acc.headD 0)) fun s => s :: axpy x b acc.tail).getD m 0 = _
    rw [force_eq]
    cases m with
    | zero => cases acc <;> simp
    | succ m => rw [List.getD_cons_succ, List.getD_cons_succ, ih]; cases acc <;> simp

noncomputable def at' (l : List Nat) (m : Nat) : ℝ := ((l.getD m 0 : Nat) : ℝ)
theorem at_nonneg (l : List Nat) (m : Nat) : 0 ≤ at' l m := Noise.cast_nonneg _
theorem at_axpy (x : Nat) (b acc : List Nat) (m : Nat) : at' (axpy x b acc) m = (x : ℝ) * at' b m + at' acc m := by
  rw [at', axpy_getD, Noise.cast_add, Noise.cast_mul]; rfl

theorem at_convL (a b : List Nat) : ∀ m, at' (convL a b) m = sumTo (m + 1) (fun d => at' a d * at' b (m - d)) := by
  induction a with
  | nil =>
    intro m
    rw [sumTo_eq_zero (fun d _ => by rw [at', List.getD_nil, Noise.cast_zero, Semiring.zero_mul])]
    exact Noise.cast_zero
  | cons x a ih =>
    intro m
    show at' (axpy x b (0 :: convL a b)) m = _
    rw [at_axpy, sumTo_succ']
    congr 1
    cases m with
    | zero => rw [sumTo_zero]; exact Noise.cast_zero
    | succ m =>
      show at' (convL a b) m = _
      rw [ih]
      exact sumTo_congr (fun d _ => by rw [show m + 1 - (d + 1) = m - d by omega]; rfl)

theorem at_convT (T : Nat) (a b : List Nat) {m : Nat} (hm : m < T) :
    at' (convT T a b) m = sumTo (m + 1) (fun d => at' a d * at' b (m - d)) := by
  rw [← at_convL, convT, normL_eq, at', at', List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_take_of_lt hm]

theorem nsum_zero (f : Nat → Nat) : sumTo 0 f = 0 := by rw [sumTo]
theorem nsum_succ (n : Nat) (f : Nat → Nat) : sumTo (n + 1) f = sumTo n f + f n := by rw [sumTo]
theorem cast_sumTo (n : Nat) (f : Nat → Nat) : ((sumTo n f : Nat) : ℝ) = sumTo n (fun i => ((f i : Nat) : ℝ)) := by
  induction n with
  | zero => rw [sumTo_zero, nsum_zero]; exact Noise.cast_zero
  | succ n ih => rw [sumTo_succ, ← ih, nsum_succ, Noise.cast_add]
theorem cast_pow (a n : Nat) : ((a ^ n : Nat) : ℝ) = (a : ℝ) ^ n := Semiring.natCast_pow a n
theorem of_ble {a b : Nat} (h : Nat.ble a b = true) : (a : ℝ) ≤ (b : ℝ) := Noise.cast_le (Nat.le_of_ble_eq_true h)

end Num
end Rej
