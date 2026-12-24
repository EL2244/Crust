import MoulinMajority.Counted.Proof.Programs.KeyLaw
open Common Moulin
noncomputable section
namespace MoulinMajority.Counted.Programs.Key
open Classical Finset Shared.Games Moulin.Proof Moulin.Proof.Chain Moulin.Proof.Window
open Shared.Gauss.Numbers (coin)

theorem window {r : Row} {gv y : Fp} (h : Accepts r gv (gv - y)) : r.wlo ≤ y.val ∧ y.val < r.whi := by
  obtain ⟨h1, h2, h3⟩ := h
  have hG : (gv - y).val < Moulin.P := ZMod.val_lt _
  have e : y = gv - ((gv - y).val : ℕ) := by rw [ZMod.natCast_zmod_val]; ring
  generalize (gv - y).val = G at *
  have a := Nat.mul_div_le G (2 ^ 37); have b := Nat.lt_mul_div_succ G (show 0 < 2 ^ 37 by norm_num)
  rw [mul_add, mul_one] at b
  generalize 2 ^ 37 * (G / 2 ^ 37) = lo at *
  obtain ⟨hi, e', l1, l2⟩ : ∃ hi, min (lo + 2 ^ 37) Moulin.P - 1 = hi ∧ G ≤ hi ∧ hi < Moulin.P := ⟨_, rfl, by omega, by omega⟩
  rw [e'] at h1 h2
  have key : ∀ x ≤ hi, gv - (x : ℕ) = gv - (hi : ℕ) + (hi - x : ℕ) := fun x hx => by rw [Nat.cast_sub hx]; ring
  have val : ∀ x ≤ hi, (gv - (x : ℕ)).val = ((gv - (hi : ℕ)).val + (hi - x)) % Moulin.P := fun x hx => by
    rw [key x hx, ZMod.val_add, ZMod.val_natCast, Nat.add_mod_mod]
  have ha : (gv - (hi : ℕ)).val < Moulin.P := ZMod.val_lt _
  rw [val lo (by omega)] at h2 h3
  rw [e, val G l1]
  generalize (gv - (hi : ℕ)).val = A at *
  unfold Moulin.P at *
  omega
def number {n : ℕ} (b : Fin n → Bool) : ℕ := ∑ i, (b i).toNat * 2 ^ i.val
theorem sum_number (n : ℕ) (F : ℕ → ℝ) : ∑ b : Fin n → Bool, F (number b) = ∑ x ∈ range (2 ^ n), F x := by
  rw [← Fin.sum_univ_eq_sum_range, ← Equiv.sum_comp ((Equiv.arrowCongr (.refl _) finTwoEquiv.symm).trans finFunctionFinEquiv)]
  refine sum_congr rfl fun b _ => congrArg F ?_
  rw [Equiv.trans_apply, finFunctionFinEquiv_apply]
  refine sum_congr rfl fun i _ => ?_
  change _ = (finTwoEquiv.symm (b i)).val * _
  cases b i <;> rfl
theorem fall_number {n : ℕ} (b : Fin n → Bool) : fall (number b) = ∏ i, fall (2 ^ i.val) ^ (b i).toNat := by
  unfold number fall
  simp only [← Real.exp_nat_mul, ← Real.exp_sum]
  congr 1; push_cast; rw [← sum_neg_distrib, sum_div]; exact sum_congr rfl fun i _ => by ring
theorem bits_apply (b : Fin 44 → Bool) : each 44 (fun i => coin (chance i)) b = .ofReal (fall (number b) / total) := by
  have e : ∀ (i : ℕ) (x : Bool), coin (chance i) x = .ofReal (fall (2 ^ i) ^ x.toNat / (1 + fall (2 ^ i))) := fun i x => by
    have := fall_pos (2 ^ i)
    cases x
    · rw [coin_false (chance_nonneg i) (chance_le i)]; unfold chance; congr 1; field_simp; simp
    · rw [coin_true (chance_le i)]; simp [chance]
  rw [each_apply, fall_number, total, ← prod_div_distrib, ENNReal.ofReal_prod_of_nonneg fun i _ => by
    have := fall_pos (2 ^ i.val); positivity]
  exact prod_congr rfl fun i _ => e i _
def Good (r : Row) (gv : Fp) (x : ℕ) : Prop := r.wlo + x < Moulin.P ∧ Accepts r gv (gv - (r.wlo + x : ℕ))
theorem sum_good {r : Row} (h : r.whi ≤ r.wlo + 2 ^ 44) (gv : Fp) :
    ∑ y : Fp with Accepts r gv (gv - y), fall y.val = ∑ x ∈ range (2 ^ 44), if Good r gv x then fall r.wlo * fall x else 0 := by
  rw [← sum_filter]
  symm
  refine sum_nbij' (fun x => ((r.wlo + x : ℕ) : Fp)) (fun y => y.val - r.wlo) (fun x hx => ?_) (fun y hy => ?_) (fun x hx => ?_)
    (fun y hy => ?_) fun x hx => ?_
  · exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hx).2.2⟩
  · have hy := (mem_filter.1 hy).2; have w := window hy
    have e : r.wlo + (y.val - r.wlo) = y.val := by omega
    exact mem_filter.2 ⟨mem_range.2 (by omega), by rw [e]; exact ZMod.val_lt _, by rw [e, ZMod.natCast_zmod_val]; exact hy⟩
  · have := (mem_filter.1 hx).2.1
    simp only [ZMod.val_cast_of_lt this]; omega
  · have w := window (mem_filter.1 hy).2
    simp only [Nat.add_sub_cancel' w.1, ZMod.natCast_zmod_val]
  · rw [ZMod.val_cast_of_lt (mem_filter.1 hx).2.1, ← fall_add]; push_cast; rfl
def twin (r : Row) (gv : Fp) : PMF Bool :=
  (each 44 fun i => coin (chance i)).bind fun b => (coin (factor r)).map fun t => t && decide (Good r gv (number b))
theorem coin_twin (c : Proof.Class) (gv : Fp) : coin (rate c.row gv) = twin c.row gv := by
  have h1 : 2 ^ 33 + 10 ^ 12 ≤ c.row.wlo := by cases c <;> decide
  have h2 : c.row.whi ≤ c.row.wlo + 2 ^ 44 := by cases c <;> decide
  generalize c.row = r at *
  have m : ∀ p : Prop, ((coin (factor r)).map fun t => t && decide p) true = .ofReal (if p then factor r else 0) := fun p => by
    rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]
    by_cases hp : p <;> simp [hp, coin_true (factor_le h1)]
  have e : twin r gv true = .ofReal (rate r gv) := by
    have t := total_pos
    rw [twin, PMF.bind_apply, tsum_fintype]
    simp only [m, bits_apply]
    rw [sum_congr rfl fun b _ => (ENNReal.ofReal_mul (div_nonneg (fall_pos _).le t.le)).symm,
      ← ENNReal.ofReal_sum_of_nonneg fun b _ => mul_nonneg (div_nonneg (fall_pos _).le t.le)
        (by split_ifs; exacts [factor_nonneg r, le_rfl]),
      sum_number 44 fun x => fall x / total * if Good r gv x then factor r else 0]
    refine congrArg ENNReal.ofReal ?_
    have e' : rate r gv = Cid constants * ∑ y : Fp with Accepts r gv (gv - y), fall y.val := by unfold rate fall; rfl
    rw [e', sum_good h2, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    split_ifs
    · unfold factor; field_simp
    · simp
  refine bool_ext (e ▸ ?_)
  exact min_eq_left (e ▸ PMF.coe_le_one _ _)
end MoulinMajority.Counted.Programs.Key
