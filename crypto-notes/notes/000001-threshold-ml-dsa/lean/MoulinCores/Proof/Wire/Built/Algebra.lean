import MoulinCores.Statement.Wire.Built
import MoulinCores.Proof.Fit
import MoulinCores.Proof.Wire.Sums

/-! # Built messages: the two changes of places, and a shift of pads toward one signer -/
noncomputable section
namespace MoulinCores.Wire.First.Built
open Common Common.KeyOnly Common.Negacyclic SeedEngine Finset Function Classical
variable {p : Profile} {R : Rings p}

/-! ## The places of `Γ` -/
theorem half_two : R.upMask 2⁻¹ * 2 = 1 := by
  have h : ((2 : ℕ) : Fp) * ((2 : ℕ) : Fp)⁻¹ = 1 := ZMod.coe_mul_inv_eq_one 2 (by decide +kernel)
  rw [Nat.cast_ofNat] at h
  rw [← map_ofNat R.upMask 2, ← map_mul, mul_comm, h, map_one]
theorem val_neg {i : Fin 256} (h : i ≠ 0) : (-i).val = 256 - i.val ∧ 1 ≤ i.val := by
  have : i.val ≠ 0 := fun e => h (Fin.ext e)
  rw [Fin.val_neg, if_neg h]; omega
theorem ne_zero {i : Fin 256} (h : 1 ≤ i.val) : i ≠ 0 := by rintro rfl; simp at h
theorem odd_of_conj {a : Fin 256 → ℤ} (ha : conj a = a) {i : Fin 256} (hi : i ≠ 0) : a (-i) = -a i := by
  have := congrFun ha i; rw [conj, if_neg hi] at this; omega

def halve (x : Fin 256 → R.Λ .mask) (i : Fin 256) : R.Λ .mask := if 1 ≤ i.val ∧ i.val < 128 then R.upMask 2⁻¹ * (x i - x (-i)) else x i
theorem halve_bijective : Bijective (halve (R := R)) := by
  let back (g : Fin 256 → R.Λ .mask) (i : Fin 256) := if 1 ≤ i.val ∧ i.val < 128 then 2 * g i + g (-i) else g i
  have far {i : Fin 256} (h : 1 ≤ i.val ∧ i.val < 128) : ¬ (1 ≤ (-i).val ∧ (-i).val < 128) := by have := val_neg (ne_zero h.1); omega
  refine bijective_iff_has_inverse.2 ⟨back, fun x => funext fun i => ?_, fun x => funext fun i => ?_⟩
  · by_cases h : 1 ≤ i.val ∧ i.val < 128
    · simp only [back, halve, if_pos h, if_neg (far h)]
      linear_combination (x i - x (-i)) * half_two (R := R)
    · simp only [back, halve, if_neg h]
  · by_cases h : 1 ≤ i.val ∧ i.val < 128
    · simp only [back, halve, if_pos h, if_neg (far h)]
      linear_combination x i * half_two (R := R)
    · simp only [back, halve, if_neg h]
theorem spread_halve (x : Fin 256 → R.Λ .mask) : spread (halve x) = even x := funext fun i => by
  by_cases h0 : i = 0
  · subst h0; simp [spread, halve, even]
  obtain ⟨a, b⟩ := val_neg h0
  have := i.2
  rw [spread, even, if_neg h0]
  split_ifs with h₁ h₂
  · exact if_pos ⟨b, h₁⟩
  · obtain rfl : i = 128 := Fin.ext h₂
    rw [show (-128 : Fin 256) = 128 by decide, sub_self, mul_zero]
  · rw [halve, if_pos (by omega), neg_neg]; ring
theorem even_add (x y : Fin 256 → R.Λ .mask) : even (x + y) = even x + even y := funext fun i => by
  simp only [even, Pi.add_apply]; split_ifs
  · rfl
  · ring
theorem even_sum {ι : Type} (S : Finset ι) (x : ι → Fin 256 → R.Λ .mask) : even (∑ l ∈ S, x l) = ∑ l ∈ S, even (x l) := funext fun i => by
  simp only [even, Finset.sum_apply]; split_ifs
  · rfl
  · rw [← sum_sub_distrib, mul_sum]
theorem even_of_odd {x : Fin 256 → R.Λ .mask} (h : ∀ i, i ≠ 0 → x (-i) = -x i) : even x = x := funext fun i => by
  rw [even]; split_ifs with e
  · rw [e]
  · rw [h i e]; linear_combination x i * half_two (R := R)
theorem weigh_even (c : Chal) (x : Fin 256 → R.Λ .mask) :
    ∑ i, (mul c (conj c) i : ℤ) * even x i = ∑ i, (mul c (conj c) i : ℤ) * x i := by
  have odd {i : Fin 256} (hi : i ≠ 0) := odd_of_conj (conj_mul_conj c) hi
  generalize mul c (conj c) = a at odd
  let f (i : Fin 256) : R.Λ .mask := if i = 0 then 0 else R.upMask 2⁻¹ * a i * (x i + x (-i))
  have e (i : Fin 256) : (a i : R.Λ .mask) * x i = a i * even x i + f i := by
    simp only [even, f]; split_ifs with h
    · rw [h, add_zero]
    · linear_combination (-(a i : R.Λ .mask) * x i) * half_two (R := R)
  have n : ∑ i, f i = -∑ i, f i := by
    conv_lhs => rw [← Equiv.sum_comp (Equiv.neg (Fin 256))]
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [f, Equiv.neg_apply, neg_eq_zero, neg_neg]
    split_ifs with h
    · rw [neg_zero]
    · rw [odd h]; push_cast; ring
  have z : ∑ i, f i = 0 := by linear_combination R.upMask 2⁻¹ * n - (∑ i, f i) * half_two (R := R)
  simp only [e, sum_add_distrib, z, add_zero]
theorem spread_odd {β : Type} [AddGroup β] (g : Fin 256 → β) {i : Fin 256} (hi : i ≠ 0) : spread g (-i) = -spread g i := by
  obtain ⟨a, b⟩ := val_neg hi
  have := i.2
  simp only [spread, neg_neg]
  split_ifs <;> first | omega | simp
theorem fill_neg {H Λ : Type} [CommRing Λ] (π : SeedEngine.Points H Λ) (a : Λ) (B : Finset H) (v : Λ) (y : H → Λ) (j : H) :
    π.fill a B (-v) (fun l => -y l) j = -π.fill a B v y j := by
  simp only [SeedEngine.Points.fill, neg_mul, sum_neg_distrib, neg_add]
theorem fill_sum {H Λ ι : Type} [CommRing Λ] (π : SeedEngine.Points H Λ) (a : Λ) (B : Finset H) (S : Finset ι) (v : ι → Λ) (y : ι → H → Λ) (j : H) :
    ∑ c ∈ S, π.fill a B (v c) (y c) j = π.fill a B (∑ c ∈ S, v c) (fun l => ∑ c ∈ S, y c l) j := by
  simp only [SeedEngine.Points.fill, sum_add_distrib, sum_mul]
  rw [sum_comm]
theorem gamma_odd (C' : Finset p.Party) (j : p.Party) (m : Named R) (s : Vec 5 ℤ) (i : Fin 256) (hi : i ≠ 0) :
    R.pointOf C' j .mask ((fit m).holds.gamma (-i)) (R.upMask (cross s s (-i))) = -R.pointOf C' j .mask ((fit m).holds.gamma i) (R.upMask (cross s s i)) := by
  simp only [Rings.pointOf, fit, spread_odd _ hi, odd_of_conj (conj_cross s) hi, Int.cast_neg, map_neg]
  exact fill_neg ..

/-! ## The places of the cells -/
def zeta {β : Type} [CommRing β] (q : Fin 64 → β) (a : Fin 64) : β := ∑ c : Fin 64 with a.val &&& c.val = a.val, q c
/-- The two matrices, over the integers. -/
def under (a c : Fin 64) : ℤ := if a.val &&& c.val = a.val then 1 else 0
def parity (a : Fin 64) : ℕ := let n := a.val; n % 2 + n / 2 % 2 + n / 4 % 2 + n / 8 % 2 + n / 16 % 2 + n / 32 % 2
def above (c a : Fin 64) : ℤ := if a.val &&& c.val = c.val then if (parity a + parity c) % 2 = 0 then 1 else -1 else 0
theorem ones_eq : ∀ a, ones a = parity a := by decide +kernel
set_option maxHeartbeats 1600000 in
theorem over_under : ∀ c d : Fin 64, ∑ a, above c a * under a d = if c = d then 1 else 0 := fun c => by
  fin_cases c <;> decide +kernel
theorem under_over : ∀ a b : Fin 64, ∑ c, under a c * above c b = if a = b then 1 else 0 := fun a b => by
  have h : Matrix.of above * Matrix.of under = 1 := Matrix.ext fun c d => (over_under c d).trans (Matrix.one_apply ..).symm
  have h' : Matrix.of under * Matrix.of above = 1 := mul_eq_one_comm.1 h
  exact (Matrix.ext_iff.2 h' a b).trans (Matrix.one_apply ..)
theorem over_zero : ∀ c : Fin 64, above c 0 = if c = 0 then 1 else 0 := by decide +kernel
section
variable {β : Type} [CommRing β]
theorem zeta_eq (q : Fin 64 → β) (a : Fin 64) : zeta q a = ∑ c, (under a c : β) * q c := by
  rw [zeta, sum_filter]
  exact sum_congr rfl fun c _ => by rw [under]; split_ifs <;> simp
theorem cells_eq (e : β) (g : Fin 64 → β) (c : Fin 64) : cells e g c = ∑ a, (above c a : β) * update g 0 e a := by
  rw [cells, sum_filter]
  refine sum_congr rfl fun a _ => ?_
  rw [above, ones_eq, ones_eq]
  split_ifs with h₁ h₂
  · rw [(Nat.even_iff.2 h₂).neg_one_pow]; simp
  · rw [(Nat.odd_iff.2 (by omega)).neg_one_pow]; simp
  · simp
theorem compose {M M' : Fin 64 → Fin 64 → ℤ} (h : ∀ c d, ∑ a, M c a * M' a d = if c = d then 1 else 0) (q : Fin 64 → β) (c : Fin 64) :
    ∑ a, (M c a : β) * ∑ d, (M' a d : β) * q d = q c := by
  simp only [mul_sum, ← mul_assoc]
  rw [sum_comm]
  simp only [← sum_mul, ← Int.cast_mul, ← Int.cast_sum, h]
  simp
theorem zeta_zero (q : Fin 64 → β) : zeta q 0 = ∑ c, q c := by simp [zeta]
theorem zeta_cells (e : β) (g : Fin 64 → β) : zeta (cells e g) = update g 0 e := funext fun a => by
  simp only [zeta_eq, cells_eq]; exact compose under_over _ a
theorem sum_cells (e : β) (g : Fin 64 → β) : ∑ c, cells e g c = e := by rw [← zeta_zero, zeta_cells, update_self]
end
theorem zeta_bijective {β : Type} [CommRing β] : Bijective (zeta (β := β)) :=
  bijective_iff_has_inverse.2 ⟨fun g c => ∑ a, (above c a : β) * g a,
    fun q => funext fun c => by simp only [zeta_eq]; exact compose over_under q c,
    fun g => funext fun a => by simp only [zeta_eq]; exact compose under_over g a⟩
theorem cells_zeta {β : Type} [CommRing β] (e : β) (q : Fin 64 → β) : cells e (zeta q) = q - Pi.single 0 (∑ c, q c - e) := funext fun c => by
  have u (a : Fin 64) : update (zeta q) 0 e a = zeta q a - if a = 0 then ∑ c, q c - e else 0 := by
    by_cases h : a = 0
    · subst h; simp [zeta_zero]
    · simp [h]
  simp only [cells_eq, u, mul_sub, sum_sub_distrib, mul_ite, mul_zero, sum_ite_eq', mem_univ, if_true, zeta_eq, compose over_under, over_zero,
    Pi.sub_apply, Pi.single_apply]
  split_ifs <;> simp
theorem sum_points (hs : ∀ t s, (R.pts t).Slot (R.slot t s)) (C' : Finset p.Party) (j : p.Party) (m : Named R) {n : ℕ} (hn : n < 64) :
    ∑ c : Fin 64, R.pointOf C' j .pass ((fit m).holds.cells c) (if c.val = n then 1 else 0) = 1 := by
  have one : ∑ c : Fin 64, (if c.val = n then 1 else 0 : R.Λ .pass) = 1 := by
    rw [sum_eq_single ⟨n, hn⟩ (fun b _ h => if_neg fun e => h (Fin.ext e)) (by simp), if_pos rfl]
  simp only [Rings.pointOf, fit]
  rw [fill_sum, one]
  simp only [sum_cells]
  exact (SeedEngine.Points.Shares.eq_fill (hs .pass default) (SeedEngine.Points.Shares.const _ _ Set.univ _ 1) (Set.subset_univ _) trivial).symm
/-- The cell bits of a number are the image of the products of its bits. -/
theorem cells_true {β : Type} [CommRing β] (n c : Fin 64) :
    cells 1 (fun a : Fin 64 => if a.val &&& n.val = a.val then (1 : β) else 0) c = if c = n then 1 else 0 := by
  have z : (fun a : Fin 64 => if a.val &&& n.val = a.val then (1 : β) else 0) = zeta (Pi.single n 1) := funext fun a => by
    simp [zeta, Pi.single_apply]
  rw [z, cells_zeta]
  simp [Pi.single_apply]

/-! ## A star of pads -/
theorem signed_add {G : Type} [AddCommGroup G] (l i : p.Party) (x y : G) : signed l i (x + y) = signed l i x + signed l i y := by
  simp only [signed]; split_ifs
  · rfl
  · exact neg_add ..
theorem exists_star {G : Type} [AddCommGroup G] (H : Finset p.Party) {k : p.Party} (hk : k ∈ H) (x : p.Party → G) : ∃ Δ : Sym2 p.Party → G,
    (∀ (π : Sym2 p.Party → G), ∀ l ∈ H.erase k, ∑ i ∈ H.erase l, signed l i ((π + Δ) s(l, i)) = ∑ i ∈ H.erase l, signed l i (π s(l, i)) + x l) ∧
    ∀ π : Sym2 p.Party → G, ∑ i ∈ H.erase k, signed k i ((π + Δ) s(k, i)) = ∑ i ∈ H.erase k, signed k i (π s(k, i)) - ∑ l ∈ H.erase k, x l := by
  let Δ : Sym2 p.Party → G := Sym2.lift ⟨fun a b => (if b = k then signed a k (x a) else 0) + if a = k then signed b k (x b) else 0,
    fun a b => add_comm ..⟩
  refine ⟨Δ, fun π l hl => ?_, fun π => ?_⟩
  · have ne := (mem_erase.1 hl).1
    simp only [Pi.add_apply, signed_add, sum_add_distrib, add_right_inj]
    rw [sum_eq_single k (fun b _ h => by simp [Δ, h, ne, signed]) fun h => (h (mem_erase.2 ⟨ne.symm, hk⟩)).elim]
    simp only [Δ, Sym2.lift_mk, if_true, if_neg ne, add_zero, signed]
    split_ifs <;> simp
  · simp only [Pi.add_apply, signed_add, sum_add_distrib, sub_eq_add_neg, add_right_inj, ← sum_neg_distrib]
    refine sum_congr rfl fun i hi => ?_
    have ne := (mem_erase.1 hi).1
    simp only [Δ, Sym2.lift_mk, if_true, if_neg ne, zero_add, signed]
    rcases lt_or_gt_of_ne ne with h | h
    · rw [if_neg h.not_gt, if_pos h]
    · rw [if_pos h, if_neg h.not_gt]

end MoulinCores.Wire.First.Built
