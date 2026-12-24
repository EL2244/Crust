import Signer.LatBoxB
/-! One attempt and its simulation on vectors modulo q, for any shift and any bound B on z within a fixed range. -/
open Finset Real
namespace Rejected.Lat
noncomputable section
open Classical Fips
attribute [local irreducible] box ival Fintype.piFinset

/-- z, if no test fails. -/
def shown (fz : Idx 4 → Bool) (fr : Idx 4 → Bool) (z : Vec 4) : Option (Vec 4) :=
  if (∀ i, fz i = false) ∧ ∀ j, fr j = false then some z else none

theorem D_nonneg (A : Mat 4 4) : 0 ≤ D A := Bridge.Delta_nonneg (by norm_num) (by norm_num) _
theorem D_mean : avg univ D ≤ 1 / 2 ^ 426 := by
  have := Numeric.mean_le_check2 32 4 4 (2 * 95232) 3 (2 * 131072) 3 426 _ (by omega) (by omega) (by omega) (by omega) Numeric.first_check
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_ofNat, Nat.cast_ofNat, Nat.cast_ofNat, Nat.cast_ofNat,
    div_self (show (65536 : ℝ) ≠ 0 by norm_num)] at this
  unfold avg D
  rw [card_univ]
  exact this
theorem app_add (A : Idx 4 → Idx 4 → Zq) (x y : Vec 4) : app A (x + y) = app A x + app A y := funext fun j => by
  show ∑ i, A j i * (x i + y i) = ∑ i, A j i * x i + ∑ i, A j i * y i
  rw [← sum_add_distrib]; exact sum_congr rfl fun i _ => mul_add _ _ _
theorem split (G : Vec 4 → (Idx 4 → Bool) → (Idx 4 → Bool) → Option (Vec 4) → ℝ) (w : Vec 4) (fz fr) (z : Vec 4) :
    G w fz fr (shown fz fr z) = (if (∀ i, fz i = false) ∧ ∀ j, fr j = false then 0 else G w fz fr none) +
      if ∀ i, fz i = false then if ∀ j, fr j = false then G w (fun _ => false) (fun _ => false) (some z) else 0 else 0 := by
  unfold shown
  by_cases a : ∀ i, fz i = false
  · by_cases b : ∀ j, fr j = false
    · rw [if_pos ⟨a, b⟩, if_pos ⟨a, b⟩, if_pos a, if_pos b, zero_add, funext a, funext b]
    · rw [if_neg fun h => b h.2, if_neg fun h => b h.2, if_pos a, if_neg b, add_zero]
  · rw [if_neg fun h => a h.1, if_neg fun h => a h.1, if_neg a, add_zero]
/-- a₁ = c s₁ and a₂ = c s₂. -/
theorem close (A : Mat 4 4) (a₁ : Vec 4) (a₂ v : Vec 4) (h₁ : ∀ i, size (a₁ i) ≤ 78) (h₂ : ∀ j, size (a₂ j) ≤ 78) (B : ℤ)
    (hB : 65458 ≤ B ∧ B ≤ 130994) (G : Vec 4 → (Idx 4 → Bool) → (Idx 4 → Bool) → Option (Vec 4) → ℝ)
    (hG : ∀ a b c d, 0 ≤ G a b c d ∧ G a b c d ≤ 1) :
    avg (box (-131071) 131072) (fun y => G (hi6 (app (flat A) y + v)) (fZ B (y + a₁)) (fR (app (flat A) y + v - a₂))
        (shown (fZ B (y + a₁)) (fR (app (flat A) y + v - a₂)) (y + a₁))) ≤
      avg (box (-131071) 131072) (fun y => avg (box (-(B - 1)) (B - 1)) fun z =>
        G (hi6 (app (flat A) z + v - (app (flat A) a₁ + a₂))) (fZ B y) (fR (app (flat A) z + v - (app (flat A) a₁ + a₂)))
          (shown (fZ B y) (fR (app (flat A) z + v - (app (flat A) a₁ + a₂))) z)) + 2 * D A := by
  let g : (Idx 4 → Bool) → Vec 4 × (Idx 4 → Bool) → ℝ := fun β x =>
    if (∀ i, β i = false) ∧ ∀ j, x.2 j = false then 0 else G x.1 β x.2 none
  have hg : ∀ a b, 0 ≤ g a b ∧ g a b ≤ 1 := fun a b => by
    by_cases c : (∀ i, a i = false) ∧ ∀ j, b.2 j = false
    · simp only [g, if_pos c]; exact ⟨le_rfl, zero_le_one⟩
    · simp only [g, if_neg c]; exact hG _ _ _ _
  let u : Vec 4 := v - (app (flat A) a₁ + a₂)
  let H : Vec 4 → ℝ := fun z => if ∀ j, fR (app (flat A) z + u) j = false then
    G (hi6 (app (flat A) z + u)) (fun _ => false) (fun _ => false) (some z) else 0
  have r := real_fail A v h₁ h₂ hB g hg
  have s := sim_fail A u hB g hg
  have p := pass_eq h₁ hB H
  have e1 : ∀ y, app (flat A) (y + a₁) + u = app (flat A) y + v - a₂ := fun y => funext fun j => by
    simp only [u, app_add, Pi.add_apply, Pi.sub_apply]; ring
  have L : avg (box (-131071) 131072) (fun y => G (hi6 (app (flat A) y + v)) (fZ B (y + a₁)) (fR (app (flat A) y + v - a₂))
        (shown (fZ B (y + a₁)) (fR (app (flat A) y + v - a₂)) (y + a₁))) =
      avg (box (-131071) 131072) (fun y => g (fZ B (y + a₁)) (hi6 (app (flat A) y + v), fR (app (flat A) y + v - a₂))) +
      avg (box (-131071) 131072) (fun y => if ∀ i, fZ B (y + a₁) i = false then H (y + a₁) else 0) := by
    rw [← avg_add]
    refine avg_congr fun y _ => (split G _ _ _ _).trans (congrArg (HAdd.hAdd _) ?_)
    by_cases a : ∀ i, fZ B (y + a₁) i = false
    · rw [if_pos a, if_pos a]
      simp only [H, e1]
      by_cases b : ∀ j, fR (app (flat A) y + v - a₂) j = false
      · rw [if_pos b, if_pos b]
        refine congrArg (G · _ _ _) (funext fun j => ?_)
        have c := b j
        unfold fR at c
        rw [decide_eq_false_iff_not, not_le] at c
        have := Cells.high_stable hγ (β := 78) (r := (app (flat A) y + v - a₂) j) (u := a₂ j) (by omega) (h₂ j)
        rw [Pi.sub_apply, sub_add_cancel] at this
        exact this
      · rw [if_neg b, if_neg b]
    · rw [if_neg a, if_neg a]
  have R : avg (box (-131071) 131072) (fun y => avg (box (-(B - 1)) (B - 1)) fun z =>
        G (hi6 (app (flat A) z + v - (app (flat A) a₁ + a₂))) (fZ B y) (fR (app (flat A) z + v - (app (flat A) a₁ + a₂)))
          (shown (fZ B y) (fR (app (flat A) z + v - (app (flat A) a₁ + a₂))) z)) =
      avg (box (-131071) 131072) (fun y => avg (box (-(B - 1)) (B - 1)) fun z =>
        g (fZ B y) (hi6 (app (flat A) z + u), fR (app (flat A) z + u))) +
      avg (box (-131071) 131072) (fun y => avg (box (-(B - 1)) (B - 1)) fun z => if ∀ i, fZ B y i = false then H z else 0) := by
    rw [← avg_add]
    refine avg_congr fun y _ => ?_
    rw [← avg_add]
    refine avg_congr fun z _ => ?_
    rw [add_sub_assoc]
    exact split G _ _ _ _
  rw [L, R, p]
  linarith
theorem ratio {a b n m : ℕ} (hb : (0 : ℝ) < b) (h : a ^ n * 2 ^ m ≤ b ^ n) : ((a : ℝ) / b) ^ n ≤ 1 / 2 ^ m := by
  rw [div_pow, div_le_div_iff₀ (pow_pos hb _) (pow_pos (by norm_num) _), one_mul]
  exact_mod_cast h
theorem entropy_of (A : Mat 4 4) (v w : Vec 4) (lo hi : ℤ) (hl : (2 * 131072 / 3 : ℝ) ≤ (ival q lo hi).card) (n m : ℕ)
    (hc : n = 4 * 256) (h : 190465 ^ n * 2 ^ m ≤ q ^ n) :
    prob (box lo hi) (fun y => hi6 (app (flat A) y + v) = w) ≤ (1 + D A) / 2 ^ m := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have main := Entropy.one (a := 2 * 95232 / 3) (b := 2 * 131072 / 3) (by norm_num) (by norm_num)
    (fun _ : Idx 4 => ival q lo hi) (fun _ => ⟨_, _, rfl⟩) (fun _ => hl)
    (fun j : Idx 4 => cell 95232 (w j)) (fun j => (Cells.cell_spec hγ _).1)
    (fun j hj => by have := cell_len _ hj; linarith) (flat A) (-v)
  have hp : ∏ j : Idx 4, ((cell 95232 (w j)).card : ℝ) / q ≤ (((190465 : ℕ) : ℝ) / q) ^ n := by
    have hc : n = (univ : Finset (Idx 4)).card := by rw [card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, hc]
    rw [hc, ← prod_const]
    exact prod_le_prod₀ (fun j _ => div_nonneg (Nat.cast_nonneg _) hq0.le) fun j _ =>
      div_le_div_of_nonneg_right (Nat.cast_le.2 (Entropy.card_cell_le hγ (w j))) hq0.le
  have hn := ratio hq0 h
  rw [Cells.prob_congr (s := box lo hi) (s' := Fintype.piFinset fun _ : Idx 4 => ival q lo hi)
    (p' := fun y => ∀ j, app (flat A) y j - (-v) j ∈ cell 95232 (w j)) (by unfold box; rfl)
    (fun y _ => by
      rw [funext_iff]
      refine forall_congr' fun j => ?_
      rw [Pi.neg_apply, sub_neg_eq_add, Cells.mem_cell]; rfl), div_eq_mul_one_div]
  have h1 := (abs_le.1 main).2
  have h2 := mul_le_mul_of_nonneg_left (hp.trans hn) (add_nonneg zero_le_one (D_nonneg A))
  unfold D at h2 ⊢
  linarith
theorem entropy (A : Mat 4 4) (v w : Vec 4) :
    prob (box (-131071) 131072) (fun y => hi6 (app (flat A) y + v) = w) ≤ (1 + D A) / 2 ^ 5589 :=
  entropy_of A v w _ _ (by rw [card_S]; norm_num) 1024 5589 rfl (by decide +kernel)
theorem entropy_inner (A : Mat 4 4) (v w : Vec 4) (B : ℤ) (hB : 65458 ≤ B ∧ B ≤ 130994) :
    prob (box (-(B - 1)) (B - 1)) (fun y => hi6 (app (flat A) y + v) = w) ≤ (1 + D A) / 2 ^ 5589 :=
  entropy_of A v w _ _ (by
    have a : 87382 ≤ (ival q (-(B - 1)) (B - 1)).card := by have := card_I hB; omega
    have c := (Nat.cast_le (α := ℝ)).2 a
    rw [Nat.cast_ofNat] at c
    linarith) 1024 5589 rfl (by decide +kernel)
theorem guess (B : ℤ) (hB : 65458 ≤ B ∧ B ≤ 130994) (r : Vec 4 → Vec 4) (F : Vec 4 → (Idx 4 → Bool) → Vec 4 → ℝ) (C : ℝ)
    (h0 : ∀ a b z, 0 ≤ F a b z) (hC : ∀ a b, ∑ z ∈ box (-(B - 1)) (B - 1), F a b z ≤ C) :
    avg (box (-(B - 1)) (B - 1)) (fun z => F (hi6 (r z)) (fR (r z)) z) ≤ C / 2 ^ 6000 := by
  let K : Finset (Vec 4 × (Idx 4 → Bool)) := (Fintype.piFinset fun _ : Idx 4 => ival q 0 43) ×ˢ univ
  have C0 : 0 ≤ C := (sum_nonneg fun z _ => h0 0 (fun _ => false) z).trans (hC _ _)
  have hK : K.card = 44 ^ 1024 * 2 ^ 1024 := by
    rw [card_product, Fintype.card_piFinset, prod_const, card_univ, card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, card_ival (by rw [hq]; omega),
      show ((43 : ℤ) + 1 - 0).toNat = 44 by omega]
  have a : ∑ z ∈ box (-(B - 1)) (B - 1), F (hi6 (r z)) (fR (r z)) z ≤ K.card * C := by
    refine (sum_le_sum fun z _ => single_le_sum (s := K) (f := fun k => F k.1 k.2 z) (a := (hi6 (r z), fR (r z)))
      (fun k _ => h0 _ _ _) (mem_product.2 ⟨Fintype.mem_piFinset.2 fun j => ?_, mem_univ _⟩)).trans ?_
    · obtain ⟨a1, a2, -⟩ := decA (g := 95232) (D := 44) (Or.inl ⟨rfl, rfl⟩) (r z j).val (Int.natCast_nonneg _) (val_lt _)
      refine Cells.mem_ival.2 ⟨_, a1, by omega, ?_⟩
      show highBits 95232 (r z j) = _
      rw [(bits_eq (D := 44) (.inl ⟨rfl, rfl⟩) _).1]
      rw [decompose_eq]; rfl
    · rw [sum_comm, ← nsmul_eq_mul, ← sum_const]
      exact sum_le_sum fun k _ => hC _ _
  have n : K.card * 2 ^ 6000 ≤ (box (-(B - 1)) (B - 1)).card := by
    rw [hK]; exact Nat.le_trans (by decide +kernel) (card_box hB)
  have n' : (K.card : ℝ) * 2 ^ 6000 ≤ (box (-(B - 1)) (B - 1)).card := by
    have := (Nat.cast_le (α := ℝ)).2 n
    rwa [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at this
  have c : (0 : ℝ) < (box (-(B - 1)) (B - 1)).card :=
    Nat.cast_pos.2 (Nat.lt_of_lt_of_le (Nat.pow_pos (Nat.pow_pos (by decide))) (card_box hB))
  have t : (0 : ℝ) < 2 ^ 6000 := pow_pos (by norm_num) _
  unfold avg
  rw [div_le_div_iff₀ c t]
  generalize (2 : ℝ) ^ 6000 = x at n' t ⊢
  have b := mul_le_mul_of_nonneg_right a t.le
  have d := mul_le_mul_of_nonneg_left n' C0
  linarith
end
end Rejected.Lat
