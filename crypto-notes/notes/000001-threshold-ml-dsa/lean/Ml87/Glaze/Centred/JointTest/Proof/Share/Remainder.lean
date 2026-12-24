import Ml87.Glaze.Centred.JointTest.Proof.Share.Sized
-- A copy of `Glaze.Centred.JointTest.Proof.Share.Remainder` at the constants of ML-DSA-87.
/-! # The terms with unequal numbers of values and conjugates -/
noncomputable section
namespace JointTest.Share
open Finset Classical Ser
set_option linter.constructorNameAsVariable false
attribute [local irreducible] tuples
namespace Split

/-! ## Series with no negative coefficient -/
def Pos (f : Ser ℝ) : Prop := ∀ α, 0 ≤ f α
def Le (f g : Ser ℝ) : Prop := ∀ α, f α ≤ g α
variable {f g f' g' : Ser ℝ}
theorem Pos.mul (hf : Pos f) (hg : Pos g) : Pos (f * g) := fun _ => sum_nonneg fun _ _ => mul_nonneg (hf _) (hg _)
theorem Pos.pow (hf : Pos f) (r : ℕ) : Pos (f ^ r) := by
  induction r with
  | zero => intro α; rw [pow_zero, Ser.one_apply]; split_ifs <;> norm_num
  | succ r ih => rw [pow_succ]; exact ih.mul hf
theorem Le.mul (h : Le f f') (h' : Le g g') (hg : Pos g) (hf : Pos f') : Le (f * g) (f' * g') := fun _ =>
  sum_le_sum fun _ _ => mul_le_mul (h _) (h' _) (hg _) (hf _)
theorem Le.pow (h : Le f g) (hf : Pos f) (r : ℕ) : Le (f ^ r) (g ^ r) := by
  induction r with
  | zero => exact fun _ => by simp
  | succ r ih => rw [pow_succ, pow_succ]; exact ih.mul h hf (Pos.pow (fun α => (hf α).trans (h α)) r)
theorem expo_apply (f : Ser ℝ) (α : Deg) : expo f α = ∑ r ∈ range 21, (r.factorial : ℝ)⁻¹ * (f ^ r) α := by
  simp only [expo, Ser.sum_apply, Ser.smul_apply, Rat.smul_def, Rat.cast_inv, Rat.cast_natCast]
theorem Pos.expo (hf : Pos f) : Pos (expo f) := fun α => by
  rw [expo_apply]; exact sum_nonneg fun r _ => mul_nonneg (by positivity) (hf.pow r α)
/-- The series lives on equal numbers of values and conjugates. -/
def Even (f : Ser ℝ) : Prop := ∀ α, ¬ Level α → f α = 0
theorem level_sub {α β : Deg} (h : Level α) (h' : Level β) : Level (α - β) := fun i => by
  simp only [Pi.sub_apply, Prod.fst_sub, Prod.snd_sub, h i, h' i]
theorem Even.mul (hf : Even f) (hg : Even g) : Even (f * g) := fun α h => sum_eq_zero fun β hβ => by
  by_cases a : Level β
  · rw [hg _ fun b => h fun i => ?_, mul_zero]
    have := a i; have := b i; have := (mem_Iic.1 hβ i).1; have := (mem_Iic.1 hβ i).2
    simp only [Pi.sub_apply, Prod.fst_sub, Prod.snd_sub] at *
    omega
  · rw [hf _ a, zero_mul]
theorem Even.expo (hf : Even f) : Even (expo f) := fun α h => by
  have p (r : ℕ) : Even (f ^ r) := by
    induction r with
    | zero => exact fun β b => by rw [pow_zero, Ser.one_apply, if_neg fun e : β = 0 => b (e ▸ fun _ => rfl)]
    | succ r ih => rw [pow_succ]; exact ih.mul hf
  rw [expo_apply, sum_eq_zero fun r _ => by rw [p r α h, mul_zero]]

/-! ## The parts of the series of bounds -/
theorem omega_nonneg (n : ℕ) : 0 ≤ omega n := by unfold omega; split <;> norm_num
theorem big_nonneg (n : ℕ) : (0 : ℝ) ≤ big n := by
  have := omega_nonneg n
  unfold big; split_ifs
  · exact_mod_cast this
  · simp
def bulk (β : Deg) : ℝ := big (size β) / fact β
theorem bulk_nonneg (β : Deg) : 0 ≤ bulk β := div_nonneg (big_nonneg _) (Nat.cast_nonneg _)
/-- All terms with unequal numbers, those that count at `l`, and the terms with equal numbers. -/
def ν : Ser ℝ := fun β => if Level β then 0 else bulk β
def n (l : Fin 5 → Fin 256) : Ser ℝ := fun β => if Res l β then ν β else 0
def τ : Ser ℝ := cap Level
theorem ν_pos : Pos ν := fun β => by unfold ν; split_ifs; exacts [le_rfl, bulk_nonneg β]
theorem n_pos (l) : Pos (n l) := fun β => by unfold n; split_ifs; exacts [ν_pos β, le_rfl]
theorem n_le (l) : Le (n l) ν := fun β => by unfold n; split_ifs; exacts [le_rfl, ν_pos β]
theorem τ_pos : Pos τ := fun β => by
  have : (0 : ℝ) ≤ omega (size β) := by exact_mod_cast omega_nonneg _
  unfold τ cap; split_ifs; exacts [by positivity, le_rfl]
theorem level_zero : Level 0 := fun _ => rfl
theorem ν_zero : ν 0 = 0 := if_pos level_zero
theorem n_zero (l) : n l 0 = 0 := by rw [n, ν_zero, ite_self]
theorem τ_zero : τ 0 = 0 := by simp [τ, cap, size_zero, omega]
theorem split (h : Counts) {l} (hl : l ∈ tuples) : (τ + n l).Agree (cap (Res l)) := fun β b => by
  rw [Ser.add_apply, τ, cap, cap, n, ν]
  by_cases v : Level β
  · rw [if_pos v, if_pos v, ite_self, add_zero, if_pos (show Res l β by simp [Res, skew, v _])]
  · rw [if_neg v, if_neg v, zero_add]
    split_ifs with r
    · rw [bulk, big, if_pos (h.2.1 l hl β b v r)]
    · rfl
theorem part_step (m : ℕ) : (m : ℝ) * part m = ∑ j ∈ range (m + 1), m.choose j * (j * big j * part (m - j) : ℝ) := by
  cases m with
  | zero => simp
  | succ m =>
    rw [part, if_neg m.succ_ne_zero, sum_attach (range (m + 1)) fun j => ((m + 1 - 1).choose j : ℚ) * big (j + 1) * part (m + 1 - 1 - j),
      sum_range_succ' _ (m + 1)]
    push_cast
    simp only [zero_mul, mul_zero, add_zero, mul_sum, Nat.add_sub_add_right]
    refine sum_congr rfl fun j _ => ?_
    have : ((m + 1 : ℕ) : ℝ) * m.choose j = (m + 1).choose (j + 1) * (j + 1 : ℕ) := by exact_mod_cast Nat.add_one_mul_choose_eq m j
    push_cast at this
    linear_combination (big (j + 1) * part (m - j) : ℝ) * this
theorem all_agree : (expo τ * expo ν).Agree all := by
  have e : all = gauss (14 : ℝ) * sized (fun m => (part m : ℝ)) 1 := congrArg₂ conv (funext fun β => by
      simp only [pairs, gauss_apply, Rat.smul_def, Rat.cast_inv, Rat.cast_natCast, div_eq_inv_mul]) (funext fun β => by
      simp only [sized, mono_one, mul_one, Rat.smul_def, Rat.cast_inv, Rat.cast_natCast, div_eq_inv_mul])
  have b := (isExp_gauss (14 : ℝ)).mul (isExp_sized (κ := fun m => (big m : ℝ)) (m := fun m => (part m : ℝ)) (by rw [part]; simp)
    (fun m _ => part_step m) 1)
  rw [e]
  refine (((isExp_expo τ_zero).mul (isExp_expo ν_zero)).congr fun β _ => ?_).unique b
  change τ β + ν β = (if Level β ∧ size β = 2 then 14 else 0) + sized (fun m => (big m : ℝ)) 1 β
  simp only [τ, cap, ν, bulk, sized, mono_one, mul_one, Rat.smul_def, Rat.cast_inv, Rat.cast_natCast, div_eq_inv_mul]
  by_cases v : Level β
  · simp only [v, if_true, true_and, add_zero, big]
    by_cases two : size β = 2
    · have : fact β = 1 := prod_eq_one fun i _ => by
        have a := single_le_sum (f := fun i => (β i).1 + (β i).2) (fun _ _ => zero_le) (mem_univ i)
        have c := v i
        rw [← size, two] at a
        rw [← c, Nat.factorial_eq_one.2 (by omega), mul_one]
      simp [two, this, omega]
    · rw [if_neg two, zero_add]
      split_ifs with c
      · rfl
      · have : size β = 0 ∨ size β = 1 ∨ size β = 3 := by omega
        rcases this with c | c | c <;> simp [c, omega]
  · simp [v]

/-! ## Two blocks -/
theorem two (h : Counts) {a} {D : ℕ} (le : size (diag a) ≤ 20) (hD : ∀ i j, i ≠ j → a i * a j ≤ D) {ε : Deg} (hε : ε ≤ diag a) :
    ∑ l ∈ tuples, (n l * n l) ε ≤ D * 256 ^ 3 * (ν * ν) ε + 256 ^ 4 * twins ε := by
  simp only [Ser.mul_apply, twins, mul_sum, ← sum_add_distrib]
  rw [sum_comm]
  refine sum_le_sum fun β hβ => ?_
  have e : ∑ l ∈ tuples, n l β * n l (ε - β) = #{l ∈ tuples | Res l β ∧ Res l (ε - β)} * (ν β * ν (ε - β)) := by
    rw [← nsmul_eq_mul, ← sum_const, sum_filter]
    exact sum_congr rfl fun l _ => by simp only [n, ite_and, ite_mul, mul_ite, zero_mul, mul_zero]; split_ifs <;> rfl
  have p := mul_nonneg (ν_pos β) (ν_pos (ε - β))
  have q : (0 : ℝ) ≤ 256 ^ 4 * (twin β (ε - β) * bulk β * bulk (ε - β)) := by have := bulk_nonneg β; have := bulk_nonneg (ε - β); positivity
  change _ ≤ _ + 256 ^ 4 * (twin β (ε - β) * bulk β * bulk (ε - β))
  rw [e]
  by_cases c : Parallel β (ε - β)
  · refine le_add_of_nonneg_of_le (by positivity) ?_
    by_cases v : Level β
    · rw [show ν β = 0 from if_pos v, zero_mul, mul_zero]; exact q
    by_cases v' : Level (ε - β)
    · rw [show ν (ε - β) = 0 from if_pos v', mul_zero, mul_zero]; exact q
    have s := (size_mono hε).trans le
    have : (#{l ∈ tuples | Res l β ∧ Res l (ε - β)} : ℝ) ≤ twin β (ε - β) * 256 ^ 4 := by
      exact_mod_cast h.2.2.1 β _ ((size_mono (mem_Iic.1 hβ)).trans s) ((size_mono tsub_le_self).trans s) v v' c
    refine (mul_le_mul_of_nonneg_right this p).trans_eq ?_
    rw [show ν β = bulk β from if_neg v, show ν (ε - β) = bulk _ from if_neg v']; ring
  · have : (#{l ∈ tuples | Res l β ∧ Res l (ε - β)} : ℝ) ≤ D * 256 ^ 3 := by
      exact_mod_cast h.2.2.2 a D β _ hD (by rwa [add_tsub_cancel_of_le (mem_Iic.1 hβ)]) c
    exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right this p) q
theorem twins_pos : Pos twins := fun _ => sum_nonneg fun β _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (bulk_nonneg _)) (bulk_nonneg _)
theorem mul_expo (f k : Ser ℝ) (α : Deg) : (f * expo k) α = ∑ r ∈ range 21, (r.factorial : ℝ)⁻¹ * (f * k ^ r) α := by
  simp only [expo, mul_sum, mul_smul_comm, Ser.sum_apply, Ser.smul_apply, Rat.smul_def, Rat.cast_inv, Rat.cast_natCast]
end Split
open Split

theorem remainder (h : Counts) : Remainder := by
  intro A A₀ hA hA₀ a D le hD
  let T := expo τ
  let W : Ser ℝ := twins
  have Tp : Pos T := τ_pos.expo
  have Te : Split.Even T := Even.expo fun β v => if_neg v
  have a₀ : A₀ (diag a) = T (diag a) := hA₀.unique (isExp_expo τ_zero) _ le
  have each (l) (hl : l ∈ tuples) : A l (diag a) - A₀ (diag a) = ∑ r ∈ range 19, ((r + 2).factorial : ℝ)⁻¹ * (T * n l ^ (r + 2)) (diag a) := by
    have one : (T * n l) (diag a) = 0 := sum_eq_zero fun β _ => by
      by_cases v : Level β
      · rw [n, ν, if_pos (level_sub (fun _ => rfl) v), ite_self, mul_zero]
      · rw [Te β v, zero_mul]
    rw [(hA l hl).unique (((isExp_expo τ_zero).mul (isExp_expo (n_zero l))).congr (split h hl)) _ le, a₀, mul_expo, sum_range_succ', sum_range_succ']
    simp [T, one] at one ⊢
  have pow (r : ℕ) : ∑ l ∈ tuples, (T * n l ^ (r + 2)) (diag a) ≤
      D * 256 ^ 3 * (T * ν ^ (r + 2)) (diag a) + 256 ^ 4 * (W * T * ν ^ r) (diag a) := by
    have p := Tp.mul (ν_pos.pow r)
    calc _ ≤ ∑ l ∈ tuples, (n l * n l * (T * ν ^ r)) (diag a) := sum_le_sum fun l _ => by
          rw [show T * n l ^ (r + 2) = n l * n l * (T * n l ^ r) by ring]
          exact Le.mul (fun _ => le_rfl) (Le.mul (fun _ => le_rfl) ((n_le l).pow (n_pos l) r) ((n_pos l).pow r) Tp) (Tp.mul ((n_pos l).pow r))
            ((n_pos l).mul (n_pos l)) _
      _ ≤ _ := by
          rw [show T * ν ^ (r + 2) = ν * ν * (T * ν ^ r) by ring, mul_assoc W]
          generalize T * ν ^ r = U at p
          simp only [Ser.mul_apply _ U]
          rw [sum_comm, mul_sum, mul_sum, ← sum_add_distrib]
          refine sum_le_sum fun ε hε => ?_
          rw [← sum_mul, ← mul_assoc, ← mul_assoc, ← add_mul]
          exact mul_le_mul_of_nonneg_right (two h le hD (mem_Iic.1 hε)) (p _)
  have first : ∑ r ∈ range 19, ((r + 2).factorial : ℝ)⁻¹ * (T * ν ^ (r + 2)) (diag a) ≤ all (diag a) := by
    rw [← all_agree _ le, mul_expo, sum_range_succ' _ 20, sum_range_succ' (fun r => ((r + 1).factorial : ℝ)⁻¹ * (expo τ * ν ^ (r + 1)) (diag a)) 19]
    exact le_add_of_le_of_nonneg (le_add_of_le_of_nonneg le_rfl (mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (Tp.mul (ν_pos.pow _) _)))
      (mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (Tp.mul (ν_pos.pow _) _))
  have second : ∑ r ∈ range 19, ((r + 2).factorial : ℝ)⁻¹ * (W * T * ν ^ r) (diag a) ≤ 2⁻¹ * conv twins all (diag a) := by
    have p (r : ℕ) := (twins_pos.mul Tp).mul (ν_pos.pow r) (diag a)
    rw [show conv twins all (diag a) = (W * T * expo ν) (diag a) by rw [mul_assoc]; exact (((Agree.refl W).mul all_agree) _ le).symm, mul_expo, mul_sum]
    refine (sum_le_sum fun r _ => ?_).trans (sum_le_sum_of_subset_of_nonneg (range_mono (show 19 ≤ 21 by norm_num)) fun r _ _ =>
      mul_nonneg (by norm_num) (mul_nonneg (by positivity) (p r)))
    rw [← mul_assoc, ← mul_inv]
    refine mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) ?_) (p r)
    rw [Nat.factorial_succ, Nat.factorial_succ]
    have : 2 * r.factorial ≤ (r + 1 + 1) * ((r + 1) * r.factorial) := Nat.mul_le_mul (by omega) (Nat.le_mul_of_pos_left _ r.succ_pos)
    exact_mod_cast this
  rw [sum_congr rfl each, sum_comm]
  refine (sum_le_sum fun r _ => (mul_sum ..).ge.trans (mul_le_mul_of_nonneg_left (pow r) (by positivity))).trans ?_
  simp only [mul_add, sum_add_distrib, mul_left_comm (_ : ℝ)⁻¹, ← mul_sum]
  have D0 : (0 : ℝ) ≤ D * 256 ^ 3 := by positivity
  linarith [mul_le_mul_of_nonneg_left first D0]

end JointTest.Share
