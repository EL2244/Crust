import MoulinTables.Statement.Claims
import Common.Tools.Entropy
import Common.Tools.RingRot

/-! # Most matrices spread the candidates -/
noncomputable section
namespace MoulinTables
open Common Common.Entropy Finset Function Classical Moulin
open MoulinCores (bits)
open scoped ENNReal
namespace Spreading

theorem phase_val (x : Vec 6 Fq) (i) : ∃ p : ℕ, phase x i = p ∧ 2 * q * p ≤ 2 ^ 15 * (x i).val + q ∧ 2 ^ 15 * (x i).val + q < 2 * q * (p + 1) :=
  ⟨_, rfl, Nat.mul_div_le _ _, Nat.lt_mul_div_succ _ (by norm_num [q])⟩
theorem same_bucket {u v : Digits} (h : bucket u = bucket v) (i) : ∃ d : ℤ, |d| ≤ 1023 ∧ u i - v i = d := by
  have e := congrFun h i
  have a : (u i + 512).val < 16384 := ZMod.val_lt _
  have b : (v i + 512).val < 16384 := ZMod.val_lt _
  simp only [bucket] at e
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at e
  exact ⟨(u i + 512).val - (v i + 512).val, by rw [abs_le]; omega, by
    rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, add_sub_add_right_eq_sub]⟩
/-- Two sums of two rounded vectors that fall into one bucket come from vectors with a short difference. -/
theorem short_of_bucket {w : Digits} {x y x' y' : Vec 6 Fq} (h : bucket (w + phase x + phase y) = bucket (w + phase x' + phase y')) :
    Entropy.Short (x + y - (x' + y')) := fun i => by
  obtain ⟨d, hd, e⟩ := same_bucket h i
  obtain ⟨a, ea, a1, a2⟩ := phase_val x i
  obtain ⟨b, eb, b1, b2⟩ := phase_val y i
  obtain ⟨a', ea', a1', a2'⟩ := phase_val x' i
  obtain ⟨b', eb', b1', b2'⟩ := phase_val y' i
  simp only [Pi.add_apply, ea, eb, ea', eb'] at e
  have : (((a : ℤ) + b - a' - b' - d : ℤ) : ZMod (2 ^ 14)) = 0 := by push_cast; linear_combination e
  obtain ⟨m, hm⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 this
  refine ⟨(x i).val + (y i).val - (x' i).val - (y' i).val - (q : ℕ) * m, ?_, ?_⟩
  · rw [abs_le] at hd ⊢
    simp only [q] at *
    push_cast at hm
    omega
  · simp only [Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val, ZMod.natCast_self, Pi.sub_apply, Pi.add_apply]
    ring

/-- The unit vector of column `j`. -/
def unit (j : Fin 5) : Vec 5 Fq := Pi.single (finProdFinEquiv (j, 0)) 1
theorem app_unit (A : Mat) (j : Fin 5) : A.app (unit j) = column A j := by
  funext c
  simp only [Mat.app, ringMul, unit, column, Pi.single_apply, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq, mul_ite, mul_one, mul_zero, ite_and]
  simp
/-- The offset with the number `k`. -/
def offset (k : Fin 8192) : Vec 5 Fq := rot (k.val : ZMod 512) (unit 0) + rot (k.val / 512 : ℕ) (unit 1)
theorem ev_unit (x : Fq) (j l : Fin 5) : Slots.ev x (Slots.elt (unit j) l) = if l = j then 1 else 0 := by
  simp only [Slots.ev, Slots.elt, unit, Pi.single_apply, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq, ite_and]
  split_ifs <;> simp
theorem ev_rot_unit (i : Fin 256) (g : ZMod 512) (j l : Fin 5) :
    Slots.ev (Slots.rt i) (Slots.elt (rot g (unit j)) l) = if l = j then Slots.rt i ^ g.val else 0 := by
  have e : Slots.elt (rot g (unit j)) l = fun k => ringMul (fun k => ((Negacyclic.mono g k : ℤ) : Fq)) (unit j) l k := by
    funext k; simp only [Slots.elt, Negacyclic.rot_eq, scale, Negacyclic.divNat_pair, Negacyclic.modNat_pair]
  have m : Slots.ev (Slots.rt i) (fun k => ((Negacyclic.mono g k : ℤ) : Fq)) = Slots.rt i ^ g.val := by
    have hg : g.val < 512 := ZMod.val_lt g
    by_cases h : g.val < 256
    · rw [Slots.ev, sum_eq_single ⟨g.val, h⟩ (fun b _ hb => ?_) (by simp)]
      · simp [Negacyclic.mono]
      · have : g.val ≠ b := fun e => hb (Fin.ext e.symm)
        simp [Negacyclic.mono, this, show g.val ≠ b + 256 by omega]
    · rw [Slots.ev, sum_eq_single ⟨g.val - 256, by omega⟩ (fun b _ hb => ?_) (by simp)]
      · obtain ⟨r, hr⟩ : ∃ r, g.val = r + 256 := ⟨g.val - 256, by omega⟩
        simp [Negacyclic.mono, hr, pow_add, Slots.rt_pow]
      · have : g.val ≠ b + 256 := fun e => hb (Fin.ext (by simp only; omega))
        simp [Negacyclic.mono, this, show g.val ≠ b by omega]
  rw [e, Slots.ev_ringMul (Slots.rt_pow i), m, ev_unit]
  split_ifs <;> simp
theorem rt_pow_inj (i : Fin 256) {a b : ℕ} (ha : a < 512) (hb : b < 512) (h : Slots.rt i ^ a = Slots.rt i ^ b) : a = b := by
  have hp : IsPrimitiveRoot (1753 : Fq) 512 := Slots.zeta_order ▸ IsPrimitiveRoot.orderOf (1753 : Fq)
  have c : (2 * (i : ℕ) + 1).Coprime 512 := by
    rw [show 512 = 2 ^ 9 from rfl]; exact Nat.Coprime.pow_right _ (Nat.coprime_two_right.2 ⟨i, rfl⟩)
  exact (hp.pow_of_coprime _ c).pow_inj ha hb h
/-- Two offsets differ at each root. -/
theorem no_zeros {k k' : Fin 8192} (h : k ≠ k') : Slots.zeros (offset k - offset k') = ∅ := by
  refine eq_empty_of_forall_notMem fun i hi => h (Fin.ext ?_)
  have z := (mem_filter.1 hi).2
  have val (k : Fin 8192) (l : Fin 5) : Slots.ev (Slots.rt i) (Slots.elt (offset k) l) =
      (if l = 0 then Slots.rt i ^ (k.val % 512) else 0) + if l = 1 then Slots.rt i ^ (k.val / 512) else 0 := by
    have : Slots.ev (Slots.rt i) (Slots.elt (offset k) l) = Slots.ev (Slots.rt i) (Slots.elt (rot (k.val : ZMod 512) (unit 0)) l) +
        Slots.ev (Slots.rt i) (Slots.elt (rot (k.val / 512 : ℕ) (unit 1)) l) := by
      simp only [Slots.ev, Slots.elt, offset, Pi.add_apply, add_mul, sum_add_distrib]
    rw [this, ev_rot_unit, ev_rot_unit, ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (a := k.val / 512) (by omega)]
  have at' (l : Fin 5) : Slots.ev (Slots.rt i) (Slots.elt (offset k) l) = Slots.ev (Slots.rt i) (Slots.elt (offset k') l) :=
    sub_eq_zero.1 ((Slots.ev_sub _ _ _).symm.trans (z l))
  have a := at' 0; have b := at' 1
  simp only [val, if_true, zero_ne_one, one_ne_zero, if_false, add_zero, zero_add] at a b
  have := rt_pow_inj i (by omega) (by omega) a
  have := rt_pow_inj i (by omega) (by omega) b
  omega
theorem half_pow_le {m n : ℕ} (h : n ≤ m) : (2⁻¹ : ℝ≥0∞) ^ m ≤ 2⁻¹ ^ n := pow_le_pow_right_of_le_one' (by simp) h
theorem two_mul_half (a n : ℕ) : (2 : ℝ≥0∞) ^ a * 2⁻¹ ^ (a + n) = 2⁻¹ ^ n := by
  rw [pow_add, ← mul_assoc, ← mul_pow, ENNReal.mul_inv_cancel (by simp) (by simp), one_pow, one_mul]
theorem ofReal_bits (n : ℕ) : ENNReal.ofReal (bits n) = 2⁻¹ ^ n := by
  rw [bits, Real.rpow_neg two_pos.le, Real.rpow_natCast, ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow two_pos.le,
    ENNReal.inv_pow]; simp
/-- Some two offsets have images with a short difference. -/
def Near (A : Mat) : Prop := ∃ k : Fin 8192 × Fin 8192, k.1 ≠ k.2 ∧ Entropy.Short (A.app (offset k.1 - offset k.2))
theorem near_rare : mean (unif Mat) (fun A => ind (Near A)) ≤ 2⁻¹ ^ 301 := by
  refine (mean_mono _ fun A _ => (ind_mono fun ⟨k, h⟩ => ⟨k, mem_univ _, h⟩).trans (ind_exists_mem_le univ _)).trans ?_
  rw [mean_sum]
  refine (sum_le_card_nsmul _ _ (2⁻¹ ^ (26 + 301)) fun k _ => ?_).trans ?_
  · by_cases h : k.1 = k.2
    · exact mean_le _ fun A _ => (ind_neg fun e => e.1 h).trans_le zero_le
    · refine (mean_mono _ fun A _ => ind_mono And.right).trans ((short_image _).trans ?_)
      rw [no_zeros h, card_empty, show (1 / 4 : ℝ≥0∞) = 2⁻¹ ^ 2 by rw [← ENNReal.inv_pow]; norm_num, ← pow_mul, ← pow_mul]
      exact half_pow_le (by norm_num)
  · rw [card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, ← two_mul_half 26 301]
    norm_num
theorem injective_of_far {A : Mat} (h : ¬ Near A) (w : Digits) : Injective fun k => bucket (offsetBy A w k) := fun k k' e => by
  by_contra ne
  refine h ⟨(k, k'), ne, ?_⟩
  simpa only [offset, app_sub, app_add, app_rot, app_unit] using short_of_bucket e

/-- The residue of one place of a shift. -/
def residue (a : Fin 9) : Fq := ((-4 + a.val : ℤ) : Fq)
/-- The bound on the mass of one value at one offset. -/
def mass (A : Mat) : ℝ≥0∞ := eps + eps⁻¹ * clash (unif (Fin 9)) residue A
theorem mean_mass : mean (unif Mat) mass ≤ 2⁻¹ ^ 1000 := by
  refine le_trans ?_ numbers
  unfold mass
  rw [mean_add, mean_const, mean_mul]
  gcongr
  exact mean_clash _ _ (interval_residue (-4) (w := 8) (by norm_num) (by norm_num [q]))
theorem mass_le (A : Mat) (w : Digits) (w₁ : Vec 6 (ZMod 16)) (k : Fin 8192) :
    mean (unif Plus) (fun y => ind (bucket (offsetBy A (w + phase (A.app (modq y.int))) k) = w₁)) ≤ mass A := by
  have r (y : Plus) : modq y.int = fun k => residue (y k) := funext fun k => by simp [modq, Plus.int, residue]; ring
  rw [show unif Plus = _ from unif_pi]
  refine le_of_sq (sq_le_pair _ _ _ fun y y' h h' => ?_) eps_ne_zero eps_ne_top
  have e := h.trans h'.symm
  simp only [offsetBy, add_right_comm _ _ (phase (rot (k.val / 512 : ℕ) (column A 1)))] at e
  have := short_of_bucket e
  rwa [add_sub_add_right_eq_sub, ← app_sub, r, r] at this
end Spreading
open Spreading

theorem mostSpread : MostSpread := by
  have heavy : mean (unif Mat) (fun A => ind (2⁻¹ ^ 513 ≤ mass A)) ≤ 2⁻¹ ^ 301 := by
    have h := (markov (unif Mat) mass (2⁻¹ ^ 513)).trans (mean_mass.trans (half_pow_le (n := 513 + 301) (by norm_num)))
    rw [pow_add] at h
    exact (ENNReal.mul_le_mul_iff_right (by simp) (by simp)).1 h
  have e : bits 300 = bits (300 : ℕ) := by norm_num
  rw [MostSpread, ← mean_ind, e, ofReal_bits]
  refine (mean_mono _ (g' := fun A => ind (2⁻¹ ^ 513 ≤ mass A) + ind (Near A)) fun A _ => (ind_mono fun h => ?_).trans (ind_or_le _ _)).trans ?_
  · by_contra! n
    refine h fun w => ⟨fun w₁ => ?_, injective_of_far n.2 w⟩
    rw [← mean_ind, show bits 500 = bits (500 : ℕ) by norm_num, ofReal_bits]
    refine (mean_mono _ fun y _ => (ind_mono fun ⟨k, h⟩ => ⟨k, mem_univ _, h⟩).trans (ind_exists_mem_le univ _)).trans ?_
    rw [mean_sum]
    refine (sum_le_card_nsmul _ _ (2⁻¹ ^ (13 + 500)) fun k _ => (mass_le A w w₁ k).trans n.1.le).trans ?_
    rw [card_univ, Fintype.card_fin, nsmul_eq_mul, ← two_mul_half 13 500]
    norm_num
  · rw [mean_add]
    refine (add_le_add heavy near_rare).trans ?_
    rw [pow_succ, ← mul_add, ENNReal.inv_two_add_inv_two, mul_one]

end MoulinTables
