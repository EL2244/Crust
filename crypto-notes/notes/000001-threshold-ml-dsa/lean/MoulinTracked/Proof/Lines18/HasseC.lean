import MoulinTracked.Proof.Lines18.HasseB

open Finset

set_option linter.unusedSectionVars false

namespace Hasse

section field
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

theorem cubic (h2 : ringChar F ≠ 2) (h3 : (3 : F) ≠ 0) {r s t : F} (h1 : r ≠ s) (h4 : r ≠ t) (h5 : s ≠ t) :
    (∑ u : F, quadraticChar F ((u - r) * (u - s) * (u - t))) ^ 2 ≤ 4 * Fintype.card F + 1 := by
  obtain ⟨m, hm⟩ : ∃ m, 3 * m = r + s + t := ⟨(r + s + t) / 3, mul_div_cancel₀ _ h3⟩
  have hd : 4 * ((r - m) * (s - m) + (r - m) * (t - m) + (s - m) * (t - m)) ^ 3 +
      27 * (-((r - m) * (s - m) * (t - m))) ^ 2 ≠ 0 := by
    have e : 4 * ((r - m) * (s - m) + (r - m) * (t - m) + (s - m) * (t - m)) ^ 3 +
        27 * (-((r - m) * (s - m) * (t - m))) ^ 2 = -((r - s) * (r - t) * (s - t)) ^ 2 := by
      obtain rfl : t = 3 * m - r - s := by linear_combination -hm
      ring
    rw [e]
    exact neg_ne_zero.2 (pow_ne_zero _ (mul_ne_zero (mul_ne_zero (sub_ne_zero.2 h1) (sub_ne_zero.2 h4)) (sub_ne_zero.2 h5)))
  have h := hasse h2 hd
  rw [← Equiv.sum_comp (Equiv.addRight m)]
  refine le_of_eq_of_le (congrArg (· ^ 2) (sum_congr rfl fun u _ => congrArg _ ?_)) h
  simp only [Equiv.coe_addRight]
  linear_combination u ^ 2 * hm

lemma cubic_abs (h2 : ringChar F ≠ 2) (h3 : (3 : F) ≠ 0) {N : ℤ} (hN0 : 0 ≤ N) (hN : 4 * (Fintype.card F : ℤ) + 1 < (N + 1) ^ 2)
    {c r s t : F} (hc : c ≠ 0) (h1 : r ≠ s) (h4 : r ≠ t) (h5 : s ≠ t) :
    |∑ u : F, quadraticChar F (c * ((u - r) * (u - s) * (u - t)))| ≤ N := by
  have h := abs_lt_of_sq_lt_sq ((cubic h2 h3 h1 h4 h5).trans_lt hN) (by linarith)
  rw [sum_congr rfl fun u _ => map_mul (quadraticChar F) c _, ← mul_sum, abs_mul]
  rcases quadraticChar_dichotomy hc with e | e <;> rw [e] <;> simp only [abs_one, abs_neg, one_mul] <;> omega

lemma quartic_abs (h2 : ringChar F ≠ 2) (h3 : (3 : F) ≠ 0) {N : ℤ} (hN0 : 0 ≤ N)
    (hN : 4 * (Fintype.card F : ℤ) + 1 < (N + 1) ^ 2) {i j k l : F} (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    |∑ x : F, quadraticChar F ((i - x) * (j - x) * (k - x) * (l - x))| ≤ N + 1 := by
  have di := sub_ne_zero.2 hil
  have dj := sub_ne_zero.2 hjl
  have dk := sub_ne_zero.2 hkl
  have inj : ∀ {p q : F}, p ≠ q → (p - l)⁻¹ ≠ (q - l)⁻¹ := fun h e => h (sub_left_injective (inv_injective e))
  have h := cubic_abs h2 h3 hN0 hN (c := -((i - l) * (j - l) * (k - l)))
    (neg_ne_zero.2 (mul_ne_zero (mul_ne_zero di dj) dk)) (inj hij) (inj hik) (inj hjk)
  have e : ∑ x : F, quadraticChar F ((i - x) * (j - x) * (k - x) * (l - x)) =
      ∑ u : F, quadraticChar F (-((i - l) * (j - l) * (k - l)) * ((u - (i - l)⁻¹) * (u - (j - l)⁻¹) * (u - (k - l)⁻¹))) - 1 := by
    rw [← ((Equiv.inv F).trans (Equiv.addLeft l)).sum_comp, ← add_sum_erase _ _ (mem_univ (0 : F)),
      ← add_sum_erase _ _ (mem_univ (0 : F))]
    have z : -((i - l) * (j - l) * (k - l)) * ((0 - (i - l)⁻¹) * (0 - (j - l)⁻¹) * (0 - (k - l)⁻¹)) = 1 := by
      field_simp; ring
    rw [z, map_one, add_sub_cancel_left]
    simp only [Equiv.trans_apply, Equiv.inv_apply, Equiv.coe_addLeft, inv_zero, add_zero, sub_self, mul_zero,
      quadraticChar_zero, zero_add]
    refine sum_congr rfl fun u hu => ?_
    have hu0 := ne_of_mem_erase hu
    rw [← mul_one (quadraticChar F (-_ * _)), ← quadraticChar_sq_one' (a := (u ^ 2)⁻¹) (by simpa using hu0), ← map_mul]
    congr 1
    field_simp
    ring
  rw [e]
  exact (abs_sub _ _).trans (by rw [abs_one]; linarith)

end field

variable (p : ℕ) [hp : Fact p.Prime]

def paley (i j : ℕ) : ℤ :=
  if i = j ∨ i = 0 then 1 else if j = 0 then -1 else quadraticChar (ZMod p) ((j : ZMod p) - (i : ZMod p))

def col (j : ℕ) (x : ZMod p) : ℤ := if j = 0 then -1 else quadraticChar (ZMod p) ((j : ZMod p) - x)

variable {p}

lemma paley_abs (i j : ℕ) : |paley p i j| ≤ 1 := by
  unfold paley
  split_ifs
  · simp
  · simp
  · rcases chi_cases ((j : ZMod p) - (i : ZMod p)) with h | h | h <;> simp [h]

lemma cast_ne {i j : ℕ} (hi : i ≤ p) (hj : j ≤ p) (i0 : i ≠ 0) (j0 : j ≠ 0) (h : i ≠ j) : (i : ZMod p) ≠ j := fun e => by
  have := (ZMod.natCast_eq_natCast_iff' i j p).1 e
  have hp0 := hp.out.pos
  rcases hi.eq_or_lt with rfl | hi' <;> rcases hj.eq_or_lt with rfl | hj'
  · exact h rfl
  · rw [Nat.mod_self, Nat.mod_eq_of_lt hj'] at this; omega
  · rw [Nat.mod_self, Nat.mod_eq_of_lt hi'] at this; omega
  · rw [Nat.mod_eq_of_lt hi', Nat.mod_eq_of_lt hj'] at this; omega

lemma sum_res (f : ZMod p → ℤ) : ∑ c ∈ range p, f ((c + 1 : ℕ) : ZMod p) = ∑ x, f x := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  rw [← Equiv.sum_comp (Equiv.addRight (1 : ZMod p))]
  refine sum_nbij' (fun c => (c : ZMod p)) ZMod.val (fun _ _ => mem_univ _) (fun x _ => mem_range.2 (ZMod.val_lt x))
    (fun c hc => ZMod.val_cast_of_lt (mem_range.1 hc)) (fun x _ => ZMod.natCast_zmod_val x) fun c _ => ?_
  simp

lemma col_sum (h3 : 3 < p) {N : ℤ} (hN0 : 0 ≤ N) (hN : 4 * (p : ℤ) + 1 < (N + 1) ^ 2) {i j k l : ℕ} (hi : i ≤ p) (hj : j ≤ p)
    (hk : k ≤ p) (hl : l ≤ p) (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    |∑ x, col p i x * col p j x * col p k x * col p l x| ≤ N + 1 := by
  have c2 : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  have c3 : (3 : ZMod p) ≠ 0 := fun e =>
    absurd (Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 3 p).1 (by exact_mod_cast e))) (by omega)
  have hN' : 4 * (Fintype.card (ZMod p) : ℤ) + 1 < (N + 1) ^ 2 := by rwa [ZMod.card]
  have three : ∀ {r s t : ℕ}, r ≤ p → s ≤ p → t ≤ p → r ≠ 0 → s ≠ 0 → t ≠ 0 → r ≠ s → r ≠ t → s ≠ t →
      |∑ x, col p r x * col p s x * col p t x * col p 0 x| ≤ N + 1 := fun {r s t} hr hs ht r0 s0 t0 a1 a2 a3 => by
    have h := cubic_abs c2 c3 hN0 hN' (c := -1) (by simp) (cast_ne hr hs r0 s0 a1) (cast_ne hr ht r0 t0 a2)
      (cast_ne hs ht s0 t0 a3)
    simp only [col, if_neg r0, if_neg s0, if_neg t0, if_true, ← map_mul, mul_neg, mul_one, sum_neg_distrib, abs_neg]
    refine le_trans (le_of_eq (congrArg _ (sum_congr rfl fun x _ => congrArg _ (by ring)))) (h.trans (by linarith))
  by_cases l0 : l = 0
  · subst l0; exact three hi hj hk hil hjl hkl hij hik hjk
  by_cases k0 : k = 0
  · subst k0
    exact le_of_eq_of_le (congrArg _ (sum_congr rfl fun x _ => by ring)) (three hi hj hl hik hjk l0 hij hil hjl)
  by_cases j0 : j = 0
  · subst j0
    exact le_of_eq_of_le (congrArg _ (sum_congr rfl fun x _ => by ring)) (three hi hk hl hij k0 l0 hik hil hkl)
  by_cases i0 : i = 0
  · subst i0
    exact le_of_eq_of_le (congrArg _ (sum_congr rfl fun x _ => by ring)) (three hj hk hl j0 k0 l0 hjk hjl hkl)
  simp only [col, if_neg i0, if_neg j0, if_neg k0, if_neg l0, ← map_mul]
  exact quartic_abs c2 c3 hN0 hN' (cast_ne hi hj i0 j0 hij) (cast_ne hi hk i0 k0 hik) (cast_ne hi hl i0 l0 hil)
    (cast_ne hj hk j0 k0 hjk) (cast_ne hj hl j0 l0 hjl) (cast_ne hk hl k0 l0 hkl)

theorem four_columns (h3 : 3 < p) {N : ℤ} (hN0 : 0 ≤ N) (hN : 4 * (p : ℤ) + 1 < (N + 1) ^ 2) {i j k l : ℕ} (hi : i ≤ p)
    (hj : j ≤ p) (hk : k ≤ p) (hl : l ≤ p) (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l)
    (hkl : k ≠ l) : |∑ c ∈ range (p + 1), paley p c i * paley p c j * paley p c k * paley p c l| ≤ N + 6 := by
  have h1 := col_sum h3 hN0 hN hi hj hk hl hij hik hil hjk hjl hkl
  rw [← sum_res fun x => col p i x * col p j x * col p k x * col p l x] at h1
  have off : ∀ c m : ℕ, c + 1 ≠ m → paley p (c + 1) m = col p m ((c + 1 : ℕ) : ZMod p) := fun c m h => by
    rw [paley, if_neg (by omega), col]
  have on : ∀ c : ℕ, col p (c + 1) ((c + 1 : ℕ) : ZMod p) = 0 := fun c => by simp [col]
  have h2 : ∀ c ∈ range p, |paley p (c + 1) i * paley p (c + 1) j * paley p (c + 1) k * paley p (c + 1) l -
      col p i (c + 1 : ℕ) * col p j (c + 1 : ℕ) * col p k (c + 1 : ℕ) * col p l (c + 1 : ℕ)| ≤
      if c ∈ ({i - 1, j - 1, k - 1, l - 1} : Finset ℕ) then 1 else 0 := fun c _ => by
    by_cases h : c + 1 = i ∨ c + 1 = j ∨ c + 1 = k ∨ c + 1 = l
    · rw [if_pos (by simp only [mem_insert, mem_singleton]; omega),
        show col p i (c + 1 : ℕ) * col p j (c + 1 : ℕ) * col p k (c + 1 : ℕ) * col p l (c + 1 : ℕ) = 0 by
          rcases h with rfl | rfl | rfl | rfl <;> simp only [on, zero_mul, mul_zero], sub_zero, abs_mul, abs_mul, abs_mul]
      exact mul_le_one₀ (mul_le_one₀ (mul_le_one₀ (paley_abs _ _) (abs_nonneg _) (paley_abs _ _)) (abs_nonneg _)
        (paley_abs _ _)) (abs_nonneg _) (paley_abs _ _)
    · rw [off c i (by omega), off c j (by omega), off c k (by omega), off c l (by omega), sub_self, abs_zero]
      split_ifs <;> norm_num
  have h4 := (abs_sum_le_sum_abs _ _).trans (sum_le_sum h2)
  rw [sum_sub_distrib, sum_ite_mem, sum_const, nsmul_eq_mul, mul_one] at h4
  have h5 : ((range p ∩ ({i - 1, j - 1, k - 1, l - 1} : Finset ℕ)).card : ℤ) ≤ 4 := by
    exact_mod_cast (card_le_card inter_subset_right).trans card_le_four
  rw [sum_range_succ', show paley p 0 i * paley p 0 j * paley p 0 k * paley p 0 l = 1 by simp [paley]]
  rw [abs_le] at h1 h4 ⊢
  constructor <;> linarith [h1.1, h1.2, h4.1, h4.2]

end Hasse
