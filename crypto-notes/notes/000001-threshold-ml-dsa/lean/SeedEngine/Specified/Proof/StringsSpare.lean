import SeedEngine.Specified.Proof.StringsTools
/-! Values with spare strings. -/
noncomputable section
namespace SeedEngine.Specified.Proof.Strings
open Finset Function Classical Common
open scoped ENNReal
variable (k m : ℕ) [NeZero m] {b : ℕ}

/-- The first string that lies under `k * m`, reduced modulo `m`, or a value to fall back on. -/
def spare {n : ℕ} (a : ZMod m × (Fin n → Fin (2 ^ b))) : ZMod m :=
  (((List.ofFn a.2).find? (·.val < k * m)).map fun y => (y.val : ZMod m)).getD a.1

theorem sum_zmod (g : ZMod m → ℝ≥0∞) : ∑ y ∈ range m, g y = ∑ z, g z :=
  sum_nbij' (fun y : ℕ => (y : ZMod m)) ZMod.val (fun _ _ => mem_univ _) (fun z _ => mem_range.2 z.val_lt)
    (fun _ h => ZMod.val_cast_of_lt (mem_range.1 h)) (fun z _ => ZMod.natCast_zmod_val z) fun _ _ => rfl

theorem sum_multiple (g : ZMod m → ℝ≥0∞) : ∑ y ∈ range (k * m), g y = k * ∑ z, g z := by
  rw [← sum_zmod, ← sum_mod m fun y => g y]
  exact sum_congr rfl fun y _ => by rw [ZMod.natCast_mod]

theorem spare_even (h : k * m ≤ 2 ^ b) : ∀ n, (unif (ZMod m × (Fin n → Fin (2 ^ b)))).map (spare k m) = unif (ZMod m)
  | 0 => ext_mean fun g => by simp [mean_unif_prod, spare]
  | n + 1 => ext_mean fun g => by
    have ih : (mean (unif (ZMod m)) fun z => mean (unif (Fin n → Fin (2 ^ b))) fun x => g (spare k m (z, x))) = mean (unif (ZMod m)) g := by
      rw [← mean_unif_prod fun a => g (spare k m a), ← mean_map, spare_even h n]
    have one (z : ZMod m) : (mean (unif (Fin (n + 1) → Fin (2 ^ b))) fun x => g (spare k m (z, x))) =
        mean (unif (Fin (2 ^ b))) fun y => if y.val < k * m then g y.val else
          mean (unif (Fin n → Fin (2 ^ b))) fun x => g (spare k m (z, x)) := by
      rw [← mean_unif_congr (Fin.consEquiv fun _ => Fin (2 ^ b)), mean_unif_prod]
      refine mean_congr _ fun y _ => ?_
      split_ifs with c <;> simp [spare, Fin.consEquiv, List.ofFn_succ, c]
    have two (y : Fin (2 ^ b)) : (mean (unif (ZMod m)) fun z => if y.val < k * m then g y.val else
        mean (unif (Fin n → Fin (2 ^ b))) fun x => g (spare k m (z, x))) = if y.val < k * m then g y.val else mean (unif (ZMod m)) g := by
      split_ifs
      · exact mean_const ..
      · exact ih
    rw [mean_map, mean_unif_prod]
    simp only [one]
    rw [mean_comm]
    simp only [two]
    have m0 : (m : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne m)
    have s : ∑ z, g z = m * mean (unif (ZMod m)) g := by
      rw [mean_unif, ZMod.card, ENNReal.mul_div_cancel m0 (ENNReal.natCast_ne_top _)]
    rw [mean_fin (2 ^ b) fun y => if y < k * m then g y else mean (unif (ZMod m)) g, avg_split h, sum_multiple, s, ← mul_assoc,
      ← Nat.cast_mul, ← add_mul, ← Nat.cast_add,
      Nat.add_sub_cancel' h, mul_comm, ENNReal.mul_div_cancel_right (Nat.cast_ne_zero.2 (by positivity)) (ENNReal.natCast_ne_top _)]

/-- All strings are refused. -/
def Refused {n : ℕ} (x : Fin n → Fin (2 ^ b)) : Prop := ∀ i, ¬ (x i).val < m

omit [NeZero m] in
theorem mean_refused (h : m ≤ 2 ^ b) (n : ℕ) :
    (mean (unif (Fin n → Fin (2 ^ b))) fun x => ind (Refused m x)).toReal = (1 - (m : ℝ) / 2 ^ b) ^ n := by
  simp only [Refused, ind_forall]
  rw [mean_unif_pi (A := fun _ => Fin (2 ^ b)) fun _ y => ind (¬ y.val < m), prod_const, card_univ, Fintype.card_fin, ENNReal.toReal_pow]
  congr 1
  have : ∀ y : ℕ, ind (¬ y < m) = if y < m then 0 else 1 := fun y => by unfold ind; split_ifs <;> simp_all
  have p : (0 : ℝ) < 2 ^ b := by positivity
  simp only [this]
  rw [mean_fin (2 ^ b) fun y => if y < m then 0 else 1, avg_split h, one_sub_div p.ne']
  simp [Nat.cast_sub h, -ENNReal.natCast_sub]

omit [NeZero m] in
theorem spare_same {n : ℕ} (u v : ZMod m) {x : Fin n → Fin (2 ^ b)} (h : ¬ Refused (k * m) x) : spare k m (u, x) = spare k m (v, x) := by
  unfold spare
  cases e : (List.ofFn x).find? (·.val < k * m)
  · exact (h fun i => by simpa using List.find?_eq_none.1 e (x i) (by simp)).elim
  · rfl

end SeedEngine.Specified.Proof.Strings
