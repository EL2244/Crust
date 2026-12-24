import Ml87.Glaze.Common.Tools.Rounding
import Ml87.Glaze.Common.Tools.GaussVec
import Ml87.Glaze.Centred.JointTest.Proof.Trim
-- A copy of `Glaze.Centred.JointTest.Proof.SteerRare` at the constants of ML-DSA-87.
/-! # A given high part is rarely among the candidates of steering -/
noncomputable section
namespace JointTest.Proof
open Common Common.KeyOnly Function Classical Finset
open scoped ENNReal

/-- An interval of HighBits holds `4092 t + a` for at most 130 of the 2,048 values `x`, where `t` is `x` in the width of the cells. -/
theorem cell_high (ten : Bool) (a : Fq) (h : ZMod 16) : mean (unif (ZMod (2 ^ 11)))
    (fun x => ind (useHint false (4092 * ((if ten then 2 * (x.val / 2) else x.val : ℕ) : Fq) + a) = h)) ≤ 130 / 2048 := by
  set b : Fq := a - 523776 * (h.val : Fq) + 261888 with hb
  have lb : b.val < 8380417 := ZMod.val_lt b
  have key : ∀ t : ℕ, useHint false (4092 * (t : Fq) + a) = h → (4092 * t + b.val) % 8380417 ≤ 523776 := by
    intro t e
    obtain ⟨r, r0, r1, hr⟩ := high_low (4092 * (t : Fq) + a)
    rw [e] at hr
    have v : ((((4092 * t + b.val : ℕ) : Fq).val : ℕ) : ℤ) = r + 261888 :=
      val_of_int (by push_cast; rw [ZMod.natCast_zmod_val, hb]; linear_combination hr) (by omega) (by omega)
    rw [ZMod.val_natCast] at v
    simp only [q] at v
    omega
  have := mean_unif_set {x : ZMod (2 ^ 11) | useHint false (4092 * ((if ten then 2 * (x.val / 2) else x.val : ℕ) : Fq) + a) = h} 130 (by
    have c : ((range 130 : Finset ℕ) : Set ℕ).encard = (130 : ℕ) := by rw [Set.encard_coe_eq_coe_finsetCard, card_range]
    refine c ▸ Set.encard_le_encard_of_injOn
      (f := fun x => 2 * ((4092 * (if ten then 2 * (x.val / 2) else x.val) + b.val) % 8380417 / 8184) + x.val % 2) (fun x hx => ?_)
      fun x hx y hy e => ?_
    · have := key _ hx
      simp only [coe_range, Set.mem_Iio]; omega
    · have lx : x.val < 2048 := ZMod.val_lt x
      have ly : y.val < 2048 := ZMod.val_lt y
      have s : ∀ z : ℕ, z < 2048 → (4092 * z + b.val) % 8380417 = 4092 * z + b.val ∨
        (4092 * z + b.val) % 8380417 + 8380417 = 4092 * z + b.val := fun z _ => by omega
      have := s (if ten then 2 * (x.val / 2) else x.val) (by split <;> omega)
      have := s (if ten then 2 * (y.val / 2) else y.val) (by split <;> omega)
      simp only at e
      refine ZMod.val_injective _ ?_
      cases ten <;> simp only [Bool.false_eq_true, if_true, if_false] at * <;> omega)
  rw [ZMod.card] at this
  exact this.trans_eq (by norm_num)

/-- Independent events of chance at most `ε` on a set of places. -/
theorem all_on {n : ℕ} {α : Type} [Fintype α] [Nonempty α] (S : Finset (Fin n)) (E : Fin n → α → Prop) {ε : ℝ≥0∞}
    (h : ∀ i, mean (unif α) (fun a => ind (E i a)) ≤ ε) : mean (unif (Fin n → α)) (fun x => ind (∀ i ∈ S, E i (x i))) ≤ ε ^ #S := by
  have s : ∀ x : Fin n → α, ind (∀ i ∈ S, E i (x i)) = ∏ i, if i ∈ S then ind (E i (x i)) else 1 := by
    intro x
    by_cases c : ∀ i ∈ S, E i (x i)
    · rw [ind_pos c, prod_eq_one fun i _ => ?_]
      split_ifs with hi
      · exact ind_pos (c i hi)
      · rfl
    · rw [ind_neg c]
      push Not at c
      obtain ⟨i, hi, hE⟩ := c
      exact (prod_eq_zero (mem_univ i) (by rw [if_pos hi, ind_neg hE])).symm
  simp only [s]
  rw [unif_pi, Gauss.mean_each_prod (fun _ => unif α) fun i a => if i ∈ S then ind (E i a) else 1]
  refine (prod_le_prod' (g := fun i => if i ∈ S then ε else 1) fun i _ => ?_).trans_eq (by rw [prod_ite_mem, univ_inter, prod_const])
  split_ifs
  · exact h i
  · exact (mean_const _ _).le
/-- The values on a set of places may be drawn again. -/
theorem mean_again {n : ℕ} {α : Type} [Fintype α] [Nonempty α] (S : Finset (Fin n)) (G : (Fin n → α) → ℝ≥0∞) :
    mean (unif (Fin n → α)) G = mean (unif (Fin n → α)) fun x => mean (unif (Fin n → α)) fun y => G (S.piecewise y x) := by
  have v : Involutive fun z : (Fin n → α) × (Fin n → α) => (S.piecewise z.2 z.1, S.piecewise z.1 z.2) := fun z =>
    Prod.ext (funext fun i => by by_cases h : i ∈ S <;> simp [h]) (funext fun i => by by_cases h : i ∈ S <;> simp [h])
  have := mean_unif_equiv v.toPerm fun z => G z.1
  simp only [mean_unif_prod, mean_const] at this
  exact this.symm

theorem nat_div_le {a b c : ℕ} (hb : b ≠ 0) (hc : c ≠ 0) (h : a * c ≤ b) : (a : ℝ≥0∞) / b ≤ 1 / c := by
  rw [ENNReal.div_le_iff (by exact_mod_cast hb) (ENNReal.natCast_ne_top _), one_div, mul_comm, ← div_eq_mul_inv,
    ENNReal.le_div_iff_mul_le (.inl (by exact_mod_cast hc)) (.inl (ENNReal.natCast_ne_top _))]
  exact_mod_cast h

theorem rare_figure : ((512 * 8 * (2048 * 3) ^ 6 : ℕ) : ℝ≥0∞) * (130 / 2048) ^ 1792 ≤ 1 / 2 ^ 7000 := by
  have h := nat_div_le (a := 512 * 8 * (2048 * 3) ^ 6 * 130 ^ 1792) (b := 2048 ^ 1792) (c := 2 ^ 7000) (pow_ne_zero _ (by decide))
    (pow_ne_zero _ (by decide)) (by decide +kernel)
  rw [Nat.cast_mul, Nat.cast_pow 130, Nat.cast_pow 2048, Nat.cast_pow 2, mul_div_assoc] at h
  rw [div_eq_mul_inv 130, mul_pow 130, ← ENNReal.inv_pow, ← div_eq_mul_inv]
  exact h

theorem union_le {ι α : Type} [Finite ι] (p : PMF α) (E : ι → α → Prop) {ε : ℝ≥0∞} (h : ∀ i, mean p (fun a => ind (E i a)) ≤ ε) :
    mean p (fun a => ind (∃ i, E i a)) ≤ Nat.card ι * ε := by
  haveI := Fintype.ofFinite ι
  refine (mean_ind_mono _ fun a _ ⟨i, e⟩ => ⟨i, mem_univ i, e⟩).trans ((mean_ind_exists_le univ p E).trans ?_)
  exact (sum_le_card_nsmul _ _ _ fun i _ => h i).trans_eq (by rw [nsmul_eq_mul, card_univ, Nat.card_eq_fintype_card])

/-- Fix row 0 of the sum. Then an index of the offset and a pattern of moves fix an interval at each place of the other rows. -/
theorem high_rare' (R : Rules) (p : Public) (w : High) :
    mean (unif (Pad 11)) (fun x => ind (∃ j, R.high p x j = w)) ≤ 1 / 2 ^ 7000 := by
  let S : Finset (Fin (8 * 256)) := Ici ⟨256, by norm_num⟩
  rw [mean_again S]
  refine mean_le _ fun x _ => ?_
  let E (u : (ZMod 512 × Fin 8) × (Fin 6 → Fin (8 * 256) × Fin 3)) (i : Fin (8 * 256)) (a : ZMod (2 ^ 11)) : Prop :=
    useHint false (4092 * ((if R.ten then 2 * (a.val / 2) else a.val : ℕ) : Fq) + ((if R.ten then 4092 else 2046) * R.signers +
      p.1.2.app (modq (R.offsets p (rowZero (trim R.ten x)) u.1)) i)) = w i - ∑ n, if (u.2 n).1 = i then ((u.2 n).2.val - 1 : ℤ) else 0
  refine (mean_ind_mono _ (E' := fun y => ∃ u, ∀ i ∈ S, E u i (y i)) ?_).trans ?_
  · rintro y - ⟨j, rfl⟩
    set z := S.piecewise y x with hz
    have row : rowZero (trim R.ten z) = rowZero (trim R.ten x) := funext fun t => ZMod.val_injective _ <| by
      have : t.castLE (by norm_num) ∉ S := fun m => absurd (mem_Ici.1 m) (Fin.lt_def.2 t.2).not_ge
      simp only [rowZero, trim_val, hz, piecewise_eq_of_notMem _ _ _ this]
    let e := R.near p (trim R.ten z)
    have m (i) : ∃ s : Fin 3, R.move p z j i = s.val - 1 := by
      unfold Rules.move; split_ifs; exacts [⟨2, rfl⟩, ⟨0, rfl⟩, ⟨1, rfl⟩]
    choose s hs using m
    refine ⟨(R.index p (trim R.ten z), fun n => (e n, s (e n))), fun i hi => eq_sub_of_add_eq ?_⟩
    refine congrArg₂ (· + ·) (Eq.trans (congrArg (useHint false) ?_) (highBits_form _ _).symm) (congrArg _ ?_)
    · rw [← piecewise_eq_of_mem S y x hi, ← hz, ← trim_val, ← row]
      exact (add_assoc ..).symm
    · by_cases c : ∃ n, e n = i
      · obtain ⟨n, rfl⟩ := c
        simp only [e.injective.eq_iff, sum_ite_eq', mem_univ, if_true]
        exact (hs _).symm
      · exact (sum_eq_zero fun n _ => if_neg fun h => c ⟨n, h⟩).trans (if_neg fun ⟨n, h, _⟩ => c ⟨n, h⟩).symm
  · have h := union_le (unif (Pad 11)) (fun u y => ∀ i ∈ S, E u i (y i)) fun u => all_on S (E u) fun i => cell_high _ _ _
    rw [Nat.card_prod, Nat.card_prod, Nat.card_zmod, Nat.card_fun, Nat.card_prod, Nat.card_fin, Nat.card_fin, Nat.card_fin, Nat.card_fin,
      Fin.card_Ici] at h
    exact h.trans rare_figure
end JointTest.Proof
