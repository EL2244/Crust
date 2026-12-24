import Rejected.Entropy
import Complete.Binom
/-! Strips of values of LowBits, the Fourier bound for them, and the number of coefficients in the second strip. -/
open Finset Real
namespace Rejected.Strips
noncomputable section
open Classical Fips
open MlDsa.Complete (below below_add below_mono below_nonneg)

/-- Each place has weight a j true or a j false. The sum over the choices with fewer than k places true. -/
def few {J : Type} (a : J → Bool → ℝ) (s : Finset J) (k : ℕ) : ℝ :=
  ∑ t ∈ s.powerset, if t.card < k then ∏ j ∈ s, a j (decide (j ∈ t)) else 0
theorem few_insert {J : Type} (a : J → Bool → ℝ) {s : Finset J} {i : J} (hi : i ∉ s) (k : ℕ) :
    few a (insert i s) (k + 1) = a i false * few a s (k + 1) + a i true * few a s k := by
  unfold few
  rw [sum_powerset_insert hi, mul_sum, mul_sum]
  refine congrArg₂ (· + ·) (sum_congr rfl fun t ht => ?_) (sum_congr rfl fun t ht => ?_)
  · have n : i ∉ t := fun h => hi (mem_powerset.1 ht h)
    rw [prod_insert hi, decide_eq_false n]
    split_ifs
    · rfl
    · rw [mul_zero]
  · have n : i ∉ t := fun h => hi (mem_powerset.1 ht h)
    rw [prod_insert hi, decide_eq_true (mem_insert_self i t), card_insert_of_notMem n]
    have e : ∏ j ∈ s, a j (decide (j ∈ insert i t)) = ∏ j ∈ s, a j (decide (j ∈ t)) := prod_congr rfl fun j hj => by
      refine congrArg (a j) (decide_eq_decide.2 ⟨fun h => (mem_insert.1 h).resolve_left fun e => hi (e ▸ hj), fun h => mem_insert_of_mem h⟩)
    rw [e]
    by_cases c : t.card < k
    · rw [if_pos c, if_pos (by omega)]
    · rw [if_neg c, if_neg (by omega), mul_zero]
/-- The first weight is at least the chance of no success in n j trials. -/
theorem le_few {J : Type} {e : ℚ} (h0 : 0 ≤ e) (h1 : e ≤ 1) (a : J → Bool → ℝ) (n : J → ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hs : ∀ j, a j false + a j true = ρ) (ht : ∀ j, 0 ≤ a j true) (hf : ∀ j, ρ * (((1 - e) ^ n j : ℚ) : ℝ) ≤ a j false) (s : Finset J) :
    ∀ k, ρ ^ s.card * (below e k (∑ j ∈ s, n j) : ℚ) ≤ few a s k := by
  have zero : ∀ (s : Finset J) (m : ℕ), ρ ^ s.card * (below e 0 m : ℚ) ≤ few a s 0 := fun s m => by
    rw [show below e 0 m = 0 by simp [below], Rat.cast_zero, mul_zero]
    exact le_of_eq (sum_eq_zero fun t _ => if_neg (Nat.not_lt_zero _)).symm
  induction s using Finset.induction_on with
  | empty =>
    intro k
    cases k with
    | zero => exact zero _ _
    | succ k =>
      unfold few
      rw [powerset_empty, sum_singleton, if_pos (by simp), prod_empty]
      simp [below]
  | insert i s hi ih =>
    intro k
    cases k with
    | zero => exact zero _ _
    | succ k =>
      rw [few_insert a hi, sum_insert hi, card_insert_of_notMem hi, pow_succ, Nat.add_comm (n i)]
      have b : ((below e (k + 1) (∑ j ∈ s, n j + n i) : ℚ) : ℝ) ≤ _ := Rat.cast_le.2 (below_add h0 h1 k (∑ j ∈ s, n j) (n i))
      have m : ((below e k (∑ j ∈ s, n j) : ℚ) : ℝ) ≤ (below e (k + 1) (∑ j ∈ s, n j) : ℚ) := Rat.cast_le.2 (below_mono h0 h1 k _)
      have l0 : (0 : ℝ) ≤ (((1 - e) ^ n i : ℚ) : ℝ) := by
        have : (0 : ℚ) ≤ (1 - e) ^ n i := Rat.pow_nonneg (by grind)
        exact_mod_cast this
      rw [Rat.cast_add, Rat.cast_mul, Rat.cast_mul, Rat.cast_sub 1, Rat.cast_one] at b
      have i1 := ih (k + 1)
      have i0 := ih k
      have f := hf i
      have t := ht i
      have u := hs i
      have p : 0 ≤ ρ ^ s.card := pow_nonneg hρ _
      generalize (((1 - e) ^ n i : ℚ) : ℝ) = l at *
      generalize ((below e (k + 1) (∑ j ∈ s, n j + n i) : ℚ) : ℝ) = x at *
      generalize ((below e (k + 1) (∑ j ∈ s, n j) : ℚ) : ℝ) = y at *
      generalize ((below e k (∑ j ∈ s, n j) : ℚ) : ℝ) = z at *
      generalize ρ ^ s.card = r at *
      have c1 := mul_le_mul_of_nonneg_left i1 (le_trans (mul_nonneg hρ l0) f)
      have c0 := mul_le_mul_of_nonneg_left i0 t
      have c2 := mul_le_mul_of_nonneg_left b (mul_nonneg p hρ)
      have c3 := mul_nonneg p (mul_nonneg (sub_nonneg.2 f) (sub_nonneg.2 m))
      have e1 : a i true = ρ - a i false := by linarith
      rw [e1] at c0 ⊢
      have : r * ρ * (l * y + (1 - l) * z) + r * ((a i false - ρ * l) * (y - z)) = a i false * (r * y) + (ρ - a i false) * (r * z) := by ring
      linarith
theorem few_univ {J : Type} [Fintype J] [DecidableEq J] (a : J → Bool → ℝ) (k : ℕ) :
    few a univ k = ∑ γ : J → Bool, if (univ.filter fun j => γ j = true).card < k then ∏ j, a j (γ j) else 0 := by
  unfold few
  refine sum_nbij' (fun t j => decide (j ∈ t)) (fun γ => univ.filter fun j => γ j = true) (fun _ _ => mem_univ _)
    (fun _ _ => mem_powerset.2 (subset_univ _)) (fun t _ => by ext j; simp) (fun γ _ => by funext j; simp) fun t _ => ?_
  rw [show (univ.filter fun j => decide (j ∈ t) = true) = t by ext j; simp]
  congr!

variable {g m : ℕ} (hg : ((g : ℤ) = 95232 ∧ (m : ℤ) = 44) ∨ ((g : ℤ) = 261888 ∧ (m : ℤ) = 16))
/-- 1 where LowBits lies between lo and hi. -/
def strip (g : ℕ) (lo hi : ℤ) (x : Zq) : ℝ := if lo ≤ lowBits g x ∧ lowBits g x ≤ hi then 1 else 0
theorem strip_nonneg (lo hi : ℤ) (x : Zq) : 0 ≤ strip g lo hi x := by unfold strip; split_ifs <;> norm_num
include hg
theorem strip_eq {lo hi : ℤ} (h1 : -(g : ℤ) < lo) (h2 : hi ≤ g) (x : Zq) :
    strip g lo hi x = ∑ n ∈ range m, if x ∈ ival q (2 * g * n + lo) (2 * g * n + hi) then (1 : ℝ) else 0 := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := decA hg x.val (by positivity) (val_lt x)
  have key : ∀ n ∈ range m, x ∈ ival q (2 * g * n + lo) (2 * g * n + hi) ↔
      n = (decI g x.val).1.toNat ∧ lo ≤ lowBits g x ∧ lowBits g x ≤ hi := fun n hn => by
    have hn' : (n : ℤ) < m := by exact_mod_cast mem_range.1 hn
    rw [Cells.mem_ival]
    rw [(bits_eq hg _).2]
    rw [decompose_eq]
    constructor
    · rintro ⟨t, b, c, rfl⟩
      have d := decB hg n (t - 2 * g * n) (by omega) hn' (by split_ifs <;> omega) (by omega)
      rw [add_sub_cancel] at d
      rw [ZMod.val_intCast, hq, d]
      exact ⟨by simp, by dsimp only; omega, by dsimp only; omega⟩
    · rintro ⟨rfl, b, c⟩
      rw [Int.toNat_of_nonneg a1]
      refine ⟨2 * g * (decI g x.val).1 + (decI g x.val).2, by omega, by omega, ?_⟩
      generalize 2 * g * (decI g x.val).1 + (decI g x.val).2 = t at a5
      rcases a5 with a5 | a5
      · rw [← a5, cast_val]
      · rw [← cast_val x, a5, Int.cast_add _ 8380417, cast_q, add_zero]
  rw [sum_eq_single (decI g x.val).1.toNat (fun n hn e => if_neg fun h => e ((key n hn).1 h).1)
    fun h => absurd (mem_range.2 (by omega)) h]
  unfold strip
  exact if_congr (by rw [key _ (mem_range.2 (by omega))]; simp) rfl rfl
theorem strip_sum {lo hi : ℤ} (h1 : -(g : ℤ) < lo) (h2 : hi ≤ g) (h3 : lo ≤ hi + 1) :
    ∑ x, strip g lo hi x = m * ((hi + 1 - lo : ℤ) : ℝ) := by
  rw [sum_congr rfl fun x _ => strip_eq hg h1 h2 x, sum_comm, sum_congr rfl (g := fun _ => ((hi + 1 - lo : ℤ) : ℝ)) fun n _ => ?_,
    sum_const, card_range, nsmul_eq_mul]
  rw [sum_boole, show (univ.filter fun x => x ∈ ival q (2 * g * n + lo) (2 * g * n + hi)) = ival q (2 * g * n + lo) (2 * g * n + hi) by ext; simp,
    card_ival (by rw [hq]; omega), ← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
  congr 1; omega
theorem strip_tv {lo hi : ℤ} (h1 : -(g : ℤ) < lo) (h2 : hi ≤ g) : tv (fun x => (strip g lo hi x : ℂ)) ≤ 2 * m := by
  have e : ∀ x, (strip g lo hi x : ℂ) = ∑ n ∈ range m, Boxes.ind (ival q (2 * g * n + lo) (2 * g * n + hi)) x := fun x => by
    rw [strip_eq hg h1 h2, Complex.ofReal_sum]
    refine sum_congr rfl fun n _ => ?_
    unfold Boxes.ind
    split_ifs
    · exact Complex.ofReal_one
    · exact Complex.ofReal_zero
  unfold tv
  simp only [e]
  simp only [← sum_sub_distrib]
  refine le_trans (sum_le_sum fun x _ => norm_sum_le _ _) ?_
  rw [sum_comm]
  refine le_trans (sum_le_sum (g := fun _ => (2 : ℝ)) fun n _ => Boxes.tv_ind ⟨_, _, rfl⟩) ?_
  rw [sum_const, card_range, nsmul_eq_mul, mul_comm]

/-- **A y − v falls into two disjoint strips at each place, into the second at fewer than k places.** -/
theorem strips {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] {b : ℝ} (hb : 0 < b)
    (S : I → Finset Zq) (hS : ∀ i, IsIval (S i)) (hlen : ∀ i, b ≤ (S i).card) (lo hi : J → Bool → ℤ)
    (h1 : ∀ j c, -(g : ℤ) < lo j c) (h2 : ∀ j c, hi j c ≤ g) (h3 : ∀ j c, lo j c ≤ hi j c + 1)
    (h4 : ∀ j, hi j false < lo j true ∨ hi j true < lo j false) (A : J → I → Zq) (v : J → Zq) (k : ℕ) :
    few (fun j c => m * ((hi j c + 1 - lo j c : ℤ) : ℝ) / q) univ k - Delta (2 * g / 3) b A ≤
      avg (Fintype.piFinset S) fun y => if ∃ γ : J → Bool, (univ.filter fun j => γ j = true).card < k ∧
        ∀ j, lo j (γ j) ≤ lowBits g (app A y j - v j) ∧ lowBits g (app A y j - v j) ≤ hi j (γ j) then 1 else 0 := by
  have q0 : (0 : ℝ) < q := by rw [q_val]; norm_num
  have gm : (0 : ℝ) < g ∧ (4 : ℝ) * m * g ≤ 3 * q := by
    rw [q_val]
    rcases hg with ⟨a, b⟩ | ⟨a, b⟩
    · rw [show g = 95232 by omega, show m = 44 by omega]; norm_num
    · rw [show g = 261888 by omega, show m = 16 by omega]; norm_num
  have key := Pass.box1 (C := Bool) (a := 2 * g / 3) (b := b) (by linarith [gm.1]) hb S hS hlen
    (fun j c => strip g (lo j c) (hi j c)) (fun _ => (q : ℝ)) (fun j c x => strip_nonneg _ _ _)
    (fun j => by
      rw [sum_comm]
      refine le_trans (sum_le_sum (g := fun _ => (1 : ℝ)) fun x _ => ?_) (by rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul, mul_one])
      rw [Fintype.sum_bool]
      have := h4 j
      unfold strip
      split_ifs
      · omega
      all_goals norm_num)
    (fun j => by
      rw [Fintype.sum_bool, le_div_iff₀ (by linarith [gm.1])]
      have a := strip_tv hg (h1 j true) (h2 j true)
      have b := strip_tv hg (h1 j false) (h2 j false)
      have c := mul_le_mul_of_nonneg_right (add_le_add a b) (le_of_lt gm.1)
      linarith [gm.2]) A v
  rw [prod_eq_one (fun _ _ => div_self q0.ne'), mul_one] at key
  have u : ∀ γ : J → Bool, avg univ (fun U : J → Zq => ∏ j, strip g (lo j (γ j)) (hi j (γ j)) (U j)) =
      ∏ j, m * ((hi j (γ j) + 1 - lo j (γ j) : ℤ) : ℝ) / q := fun γ => by
    unfold avg
    rw [← Fintype.piFinset_univ, ← prod_univ_sum, Fintype.card_piFinset, Nat.cast_prod, ← prod_div_distrib]
    exact prod_congr rfl fun j _ => by rw [strip_sum hg (h1 ..) (h2 ..) (h3 ..), card_univ, ZMod.card]
  simp only [u] at key
  rw [few_univ, sub_le_iff_le_add]
  refine le_trans ?_ (add_le_add (le_refl _) key)
  have w : ∑ γ : J → Bool, (if (univ.filter fun j => γ j = true).card < k then
      avg (Fintype.piFinset S) (fun y => ∏ j, strip g (lo j (γ j)) (hi j (γ j)) (app A y j - v j)) else 0) ≤
      avg (Fintype.piFinset S) fun y => if ∃ γ : J → Bool, (univ.filter fun j => γ j = true).card < k ∧
        ∀ j, lo j (γ j) ≤ lowBits g (app A y j - v j) ∧ lowBits g (app A y j - v j) ≤ hi j (γ j) then 1 else 0 := by
    rw [← sum_filter]
    unfold avg
    rw [← sum_div, sum_comm]
    refine div_le_div_of_nonneg_right (sum_le_sum fun y _ => ?_) (Nat.cast_nonneg _)
    have z : ∀ γ : J → Bool, (¬ ∀ j, lo j (γ j) ≤ lowBits g (app A y j - v j) ∧ lowBits g (app A y j - v j) ≤ hi j (γ j)) →
        ∏ j, strip g (lo j (γ j)) (hi j (γ j)) (app A y j - v j) = 0 := fun γ h => by
      obtain ⟨j, hj⟩ := not_forall.1 h
      exact prod_eq_zero (mem_univ j) (if_neg hj)
    split_ifs with c
    · obtain ⟨γ, c1, c2⟩ := c
      rw [sum_eq_single γ (fun γ' _ ne => z γ' fun h => ne (funext fun j => ?_)) fun h => absurd (mem_filter.2 ⟨mem_univ γ, c1⟩) h]
      · exact le_of_eq (prod_eq_one fun j _ => if_pos (c2 j))
      · have a := h j
        have b := c2 j
        have d := h4 j
        cases e : γ j <;> cases e' : γ' j <;> rw [e] at b <;> rw [e'] at a <;> first | rfl | omega
    · exact le_of_eq (sum_eq_zero fun γ hγ => z γ fun h => c ⟨γ, (mem_filter.1 hγ).2, h⟩)
  refine le_trans ?_ (add_le_add w (le_refl _))
  rw [← sum_add_distrib]
  refine sum_le_sum fun γ _ => ?_
  split_ifs
  · rw [abs_sub_comm]
    exact le_trans (le_of_eq (by ring)) (add_le_add (le_refl _) (le_abs_self _))
  · rw [zero_add]; exact abs_nonneg _
end
end Rejected.Strips
