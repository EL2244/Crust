import Refine.FrazilLarge.Statement.Model
noncomputable section
namespace Refine.FrazilLarge.Model
open Aeneas Aeneas.Std Rust frazil_large Refine.SeedEngine Refine.LargeEngine Classical
open Common Common.Negacyclic Finset
set_option maxRecDepth 100000

theorem auto (x : Fin 256 → ℤ) (k : Fin 256) : mul x (conj x) k = ∑ b : Fin 256, (if b.val + k.val < 256 then 1 else -1) * x b * x (b + k) := by
  unfold mul
  rw [← Equiv.sum_comp (Equiv.neg (Fin 256))]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [Equiv.neg_apply, conj, neg_neg, neg_eq_zero, sub_neg_eq_add, add_comm k b]
  by_cases h : b = 0
  · subst h; simp [mul_comm]
  · have hb : (-b).val = 256 - b.val := by rw [Fin.val_neg]; simp [h]
    have b0 : b.val ≠ 0 := fun e => h (Fin.ext e)
    rw [if_neg h]
    by_cases c : b.val + k.val < 256
    · rw [if_neg (by rw [Fin.le_def, hb]; omega), if_pos c]; ring
    · rw [if_pos (by rw [Fin.le_def, hb]; omega), if_neg c]; ring
theorem blocks (f : ℕ → ℤ) (n : ℕ) : ∑ a ∈ range (n * 256), f a = ∑ l ∈ range n, ∑ b : Fin 256, f (l * 256 + b) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ _ n, ← ih, add_mul, one_mul, sum_range_add, Fin.sum_univ_eq_sum_range (fun b => f (n * 256 + b))]
theorem flat1 (s : Common.Pair) (l : Fin 5) (b : Fin 256) (a : ℕ) (h : a = l.val * 256 + b.val) : flat s a = elt s.1 l b := by
  have := l.2; have := b.2
  unfold flat
  rw [dif_pos (show a < 1280 by omega)]
  exact congrArg s.1 (Fin.ext (by simp [finProdFinEquiv]; omega))
theorem flat2 (s : Common.Pair) (l : Fin 6) (b : Fin 256) (a : ℕ) (h : a = (5 + l.val) * 256 + b.val) : flat s a = elt s.2 l b := by
  have := l.2; have := b.2
  unfold flat
  rw [dif_neg (show ¬ a < 1280 by omega), dif_pos (show a - 1280 < 1536 by omega)]
  exact congrArg s.2 (Fin.ext (by simp [finProdFinEquiv]; omega))
theorem gamma_model (s : Common.Pair) (k : Fin 256) : gammaAt (flat s) k = MoulinTables.gram s k := by
  unfold gammaAt
  rw [show 2816 = 11 * 256 from rfl, blocks, show 11 = 5 + 6 from rfl, sum_range_add]
  simp only [MoulinTables.gram, MoulinTables.cross, Pi.add_apply, Pi.mul_apply, Finset.sum_apply, auto, Pi.ofNat_apply, mul_sum]
  rw [Finset.sum_range, Finset.sum_range]
  congr 1
  · refine sum_congr rfl fun l _ => sum_congr rfl fun b _ => ?_
    have := l.2; have := b.2
    have m : (l.val * 256 + b.val) % 256 = b.val := by omega
    have v : (b + k).val = (b.val + k.val) % 256 := Fin.val_add b k
    rw [m, if_pos (show l.val * 256 + b.val < 1280 by omega), ← v, flat1 s l b _ rfl, flat1 s l (b + k) _ (by omega)]
    ring
  · refine sum_congr rfl fun l _ => sum_congr rfl fun b _ => ?_
    have := l.2; have := b.2
    have m : ((5 + l.val) * 256 + b.val) % 256 = b.val := by omega
    have v : (b + k).val = (b.val + k.val) % 256 := Fin.val_add b k
    rw [m, if_neg (show ¬ (5 + l.val) * 256 + b.val < 1280 by omega), ← v, flat2 s l b _ rfl, flat2 s l (b + k) _ (by omega)]
    ring
/-- The dealer's test is the key test of the model. -/
theorem passes_model (s : Common.Pair) : Passes (flat s) ↔ MoulinTables.KeyTest s := by
  have a := gamma_model s 0
  have b : ∑ i ∈ Ico 1 128, gammaAt (flat s) i ^ 2 = MoulinCores.sideSquares (MoulinTables.gram s) := by
    unfold MoulinCores.sideSquares
    simp only [← gamma_model]
    rw [sum_filter, Fin.sum_univ_eq_sum_range (fun i => if 1 ≤ i ∧ i ≤ 127 then gammaAt (flat s) i ^ 2 else 0) 256, ← sum_filter]
    exact sum_congr (by ext i; simp; omega) fun _ _ => rfl
  unfold Passes MoulinTables.KeyTest
  rw [b, ← a]; rfl
theorem keys_holds : Keys := by
  refine ⟨fun s => ⟨gamma_model s, passes_model s⟩, fun v hv => ?_⟩
  have h : (16 : ℕ) ≤ Usize.max := by scalar_tac
  interval_cases v <;> simp [massOf, Generation.nine, Refine.LargeEngine.vec, h, List.zipIdx]

end Refine.FrazilLarge.Model
