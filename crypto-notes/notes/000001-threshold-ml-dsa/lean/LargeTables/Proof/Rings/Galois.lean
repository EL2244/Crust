import LargeTables.Proof.Rings.Lanes
import LargeTables.Proof.Rings.Check

/-! # The rings GR(2^(n + 1), 8) on the polynomial of AES -/
noncomputable section
namespace LargeTables.Proof.Lanes
open Finset Function Classical Polynomial Module SeedEngine

instance (n : ℕ) : Fact (1 < 2 ^ (n + 1)) := ⟨Nat.one_lt_two_pow (Nat.succ_ne_zero n)⟩
def poly (n : ℕ) : (ZMod (2 ^ (n + 1)))[X] := X ^ 8 + (X ^ 4 + X ^ 3 + X + 1)
theorem poly_monic (n : ℕ) : (poly n).Monic := by unfold poly; monicity!
theorem poly_natDegree (n : ℕ) : (poly n).natDegree = 8 := by unfold poly; compute_degree!
abbrev GR (n : ℕ) := AdjoinRoot (poly n)
variable {n m : ℕ}
def z (n : ℕ) : GR n := AdjoinRoot.root _
theorem z_eq : z n ^ 8 = -(z n ^ 4 + z n ^ 3 + z n + 1) := by
  have : eval₂ (AdjoinRoot.of (poly n)) (z n) (X ^ 8 + (X ^ 4 + X ^ 3 + X + 1)) = 0 := AdjoinRoot.eval₂_root (poly n)
  simp only [eval₂_add, eval₂_pow, eval₂_X, eval₂_one] at this
  exact eq_neg_of_add_eq_zero_left this
def basis (n : ℕ) : Basis (Fin 8) (ZMod (2 ^ (n + 1))) (GR n) :=
  (AdjoinRoot.powerBasis' (poly_monic n)).basis.reindex (finCongr (by rw [AdjoinRoot.powerBasis'_dim, poly_natDegree]))
theorem basis_apply (t : Fin 8) : basis n t = z n ^ t.val := by simp [basis, PowerBasis.basis_eq_pow, z]
instance : Fintype (GR n) := Fintype.ofEquiv _ (basis n).equivFun.symm.toEquiv
/-- The element with these coordinates. -/
def el (n : ℕ) (a : Vec) : GR n := ∑ t, (a t : GR n) * z n ^ t.val
theorem el_eq (a : Vec) : el n a = (basis n).equivFun.symm fun t => (a t : ZMod (2 ^ (n + 1))) := by
  simp [el, basis_apply, Algebra.smul_def]
theorem repr_el (a : Vec) (k : Fin 8) : (basis n).repr (el n a) k = a k := by
  rw [el_eq, ← Basis.equivFun_apply, LinearEquiv.apply_symm_apply]
theorem el_repr (y : GR n) : el n (fun k => ((basis n).repr y k).val) = y :=
  (basis n).ext_elem fun k => by simp [repr_el]
theorem el_add (a b : Vec) : el n (a + b) = el n a + el n b := by simp [el, add_mul, sum_add_distrib]
theorem el_sub (a b : Vec) : el n (a - b) = el n a - el n b := by simp [el, sub_mul, sum_sub_distrib]
theorem el_smul (c : ℤ) (a : Vec) : el n (c • a) = c * el n a := by simp [el, mul_sum, mul_assoc]
theorem el_sum {ι : Type} (s : Finset ι) (a : ι → Vec) : el n (∑ i ∈ s, a i) = ∑ i ∈ s, el n (a i) := by
  simp only [el, Finset.sum_apply, Int.cast_sum, sum_mul]; exact sum_comm
theorem el_dbl (a : Vec) : el n (dbl a) = z n * el n a := by
  simp only [el, dbl, Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp
  linear_combination (-(a 7 : GR n)) * z_eq
theorem el_pw {k : ℕ} (h : k < 15) : el n (pw k) = z n ^ k := by
  induction k with
  | zero => simp [pw_zero, el, Pi.single_apply]
  | succ k ih => rw [show pw (k + 1) = dbl (pw k) from funext (pw_succ k (by omega)), el_dbl, ih (by omega), pow_succ' (z n)]
theorem el_mulv (a b : Vec) : el n (mulv a b) = el n a * el n b := by
  have : mulv a b = ∑ s : Fin 8, ∑ t : Fin 8, (a s * b t) • pw (s + t) := by funext k; simp [mulv]
  rw [this, el_sum, el, el, sum_mul_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [el_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [el_smul, el_pw (by omega), pow_add (z n)]; push_cast; ring
theorem el_one : el n (pw 0) = 1 := by rw [el_pw (by norm_num), pow_zero]
theorem two_pow : (2 : GR n) ^ (n + 1) = 0 := by
  have : ((2 ^ (n + 1) : ℕ) : ZMod (2 ^ (n + 1))) = 0 := ZMod.natCast_self _
  have e := congrArg (algebraMap (ZMod (2 ^ (n + 1))) (GR n)) this
  rwa [map_natCast, map_zero, Nat.cast_pow, Nat.cast_ofNat] at e
theorem el_congr {a b : Vec} (h : ∀ k, (2 : ℤ) ^ (n + 1) ∣ a k - b k) : el n a = el n b := by
  rw [el_eq, el_eq]; congr 1; funext k
  exact ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).2 (by exact_mod_cast h k)).symm

/-- The reduction of values. -/
def cut (h : m ≤ n) : ZMod (2 ^ (n + 1)) →+* ZMod (2 ^ (m + 1)) := ZMod.castHom (pow_dvd_pow 2 (Nat.succ_le_succ h)) _
theorem cut_eq (h : m ≤ n) (x : ZMod (2 ^ (n + 1))) : cut h x = x.val := by rw [cut, ZMod.castHom_apply, ZMod.natCast_val]
/-- The reduction of points. -/
def red (h : m ≤ n) : GR n →+* GR m := AdjoinRoot.lift ((algebraMap _ (GR m)).comp (cut h)) (z m) (by
  simp only [poly, eval₂_add, eval₂_pow, eval₂_X, eval₂_one]; rw [z_eq]; ring)
theorem red_z (h : m ≤ n) : red h (z n) = z m := AdjoinRoot.lift_root _
theorem red_el (h : m ≤ n) (a : Vec) : red h (el n a) = el m a := by simp [el, red_z]
theorem repr_red (h : m ≤ n) (y : GR n) (k : Fin 8) : (basis m).repr (red h y) k = cut h ((basis n).repr y k) := by
  conv_lhs => rw [← el_repr y, red_el, repr_el]
  rw [cut_eq]; simp
theorem red_smul (h : m ≤ n) (c : ZMod (2 ^ (n + 1))) (y : GR n) : red h (c • y) = cut h c • red h y := by
  rw [Algebra.smul_def, Algebra.smul_def, map_mul]; congr 1; exact AdjoinRoot.lift_of _
theorem red_onto (h : m ≤ n) : Surjective (red h) := fun y => ⟨el n _, (red_el h _).trans (el_repr y)⟩
theorem red_ker (y : GR n) (h : red (Nat.zero_le n) y = 0) : ((2 : ℕ) : GR n) ∣ y := by
  have even (k : Fin 8) : 2 ∣ ((basis n).repr y k).val := by
    have := repr_red (Nat.zero_le n) y k
    rw [h, map_zero, Finsupp.zero_apply, cut_eq] at this
    exact (ZMod.natCast_eq_zero_iff _ _).1 this.symm
  refine ⟨el n fun k => (((basis n).repr y k).val / 2 : ℕ), ?_⟩
  conv_lhs => rw [← el_repr y]
  rw [show ((2 : ℕ) : GR n) = ((2 : ℤ) : GR n) by norm_num, ← el_smul]
  congr 1; funext k
  have := even k
  simp only [Pi.smul_apply, smul_eq_mul]; omega

theorem digits_apart {a b : ℕ} (ha : a < 256) (hb : b < 256) (h : el 0 (digits a) = el 0 (digits b)) : a = b := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  by_cases hi : i < 8
  · have := congrArg (fun y => (basis 0).repr y ⟨i, hi⟩) h
    simp only [repr_el, digits] at this
    revert this; cases a.testBit i <;> cases b.testBit i <;> decide
  · have p : 256 ≤ 2 ^ i := (Nat.pow_le_pow_right two_pos (not_lt.1 hi) : 2 ^ 8 ≤ 2 ^ i)
    rw [Nat.testBit_lt_two_pow (ha.trans_le p), Nat.testBit_lt_two_pow (hb.trans_le p)]
theorem card_GR : Fintype.card (GR n) = (2 ^ (n + 1)) ^ 8 := by rw [Fintype.card_congr (basis n).equivFun.toEquiv]; simp
theorem exists_digits (y : GR 0) : ∃ a < 256, el 0 (digits a) = y := by
  have : Bijective fun a : Fin 256 => el 0 (digits a) := (Fintype.bijective_iff_injective_and_card _).2
    ⟨fun a b h => Fin.ext (digits_apart a.2 b.2 h), by rw [card_GR]; simp⟩
  obtain ⟨a, ha⟩ := this.2 y
  exact ⟨a, a.2, ha⟩
theorem digits_zero : el n (digits 0) = 0 := by simp [el, digits]
theorem isField : IsField (GR 0) where
  exists_pair_ne := ⟨el 0 (digits 0), el 0 (digits 1), fun h => by simpa using digits_apart (by norm_num) (by norm_num) h⟩
  mul_comm := mul_comm
  mul_inv_cancel {y} hy := by
    obtain ⟨a, ha, rfl⟩ := exists_digits y
    refine ⟨el 0 (digits (inv a)), ?_⟩
    rw [← el_mulv, ← el_one]
    exact el_congr fun k => by simpa using Int.dvd_of_emod_eq_zero (mul_inv a ha (by rintro rfl; exact hy digits_zero) k)
theorem isUnit_digits {a b : ℕ} (ha : a < 256) (hb : b < 256) (h : a ≠ b) : IsUnit (el n (digits a) - el n (digits b)) := by
  letI := isField.toField
  refine unit_of_red (p := 2) (red (Nat.zero_le n)) (red_onto _) red_ker ⟨n + 1, by simpa using two_pow⟩ ?_
  rw [map_sub, red_el, red_el, sub_ne_zero]
  exact fun e => h (digits_apart ha hb e)

end LargeTables.Proof.Lanes
