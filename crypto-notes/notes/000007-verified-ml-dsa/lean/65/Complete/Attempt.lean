import Complete.Defs
import Complete.Strips
/-! The chance that an attempt is accepted, for a fixed challenge, and the chance of a matrix with a large Fourier term. -/
namespace MlDsa.Complete
open Finset Skel Skel.Dist Classical Signer Signer.Spec Signer.Lat Rejected.Lat
open Rejected (Idx Zq avg prob app ival)
open Problems (Mat polysQ matLaw)
open Sig.Polys (Rq coef toq matVec)
open Sig.Encode (weight weightTo ones)
attribute [local irreducible] Rejected.Lat.box Rejected.ival Rejected.Lat.D maskLaw matLaw Lat.rejA Rejected.flat

/-- No hint is set if the low part stays inside its range. -/
theorem no_hint {a r : Int} (h : (Rounding.lowBits 261888 r).natAbs < 261888) (h' : (Rounding.lowBits 261888 r + Sig.cmod a 8380417).natAbs < 261888) :
    Rounding.makeHint 261888 (-a) (r + a) = false := by
  simp only [Rounding.makeHint_eq]
  rw [show r + a + -a = r by omega, bne_eq_false_iff_eq]
  have x := Rounding.decompose_cases Sig.Polys.valid r
  have y := Rounding.decompose_cases Sig.Polys.valid (r + a)
  have c := Sig.cmod_q a
  have e : (r + a) % 8380417 = (r % 8380417 + Sig.cmod a 8380417) % 8380417 := by omega
  rw [e] at y
  have h0 : 0 ≤ r % 8380417 ∧ r % 8380417 < 8380417 := by omega
  generalize Rounding.highBits 261888 r = r1 at *
  generalize Rounding.lowBits 261888 r = r0 at *
  generalize Rounding.highBits 261888 (r + a) = v1 at *
  generalize Rounding.lowBits 261888 (r + a) = v0 at *
  generalize r % 8380417 = u at *
  generalize Sig.cmod a 8380417 = w at *
  have c' : -4190208 ≤ w ∧ w ≤ 4190208 := ⟨c.1, c.2.1⟩
  clear e c
  have e : (u + w) % 8380417 = u + w ∨ (u + w) % 8380417 = u + w - 8380417 ∨ (u + w) % 8380417 = u + w + 8380417 := by omega
  have hy : 0 ≤ (u + w) % 8380417 ∧ (u + w) % 8380417 < 8380417 := by omega
  generalize (u + w) % 8380417 = z at *
  rcases e with rfl | rfl | rfl <;> omega

theorem list_range (f : Nat → Nat) (n : Nat) : ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]; simp
theorem range_rows (f : Nat → Nat) (k : Nat) : ∑ n ∈ range (256 * k), f n = ∑ i ∈ range k, ∑ j ∈ range 256, f (256 * i + j) := by
  induction k with
  | zero => rw [Nat.mul_zero, range_zero, sum_empty, sum_empty]
  | succ k ih => rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ _ k]
theorem sum_idx (f : Nat → Nat → Nat) (k : Nat) : ∑ i ∈ range k, ∑ j ∈ range 256, f i j = ∑ j : Idx k, f j.1 j.2 := by
  rw [Fintype.sum_prod_type, ← Fin.sum_univ_eq_sum_range fun i => ∑ j ∈ range 256, f i j]
  exact sum_congr rfl fun i _ => (Fin.sum_univ_eq_sum_range (f i) 256).symm
theorem length_filter (p : Nat → Bool) (n : Nat) : ((List.range n).filter p).length = ∑ j ∈ range n, if p j = true then 1 else 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.length_append, ih, sum_range_succ]
    cases e : p n <;> simp [e]
theorem weightTo_eq (h : Nat → Nat → Bool) (n : Nat) :
    weightTo h n = ∑ i ∈ range n, ∑ j ∈ range 256, if h i j = true then 1 else 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [weightTo, ih, sum_range_succ, ones, length_filter]
theorem weight_le (h : Nat → Nat → Bool) (γ : Idx 6 → Bool) (e : ∀ j : Idx 6, γ j = false → h j.1 j.2 = false) :
    weight h ≤ (univ.filter fun j => γ j = true).card := by
  rw [Sig.Encode.weight_to, weightTo_eq, sum_idx fun i j => if h i j = true then 1 else 0, card_filter]
  refine sum_le_sum fun j _ => ?_
  cases c : γ j
  · rw [e j c]
  · split <;> simp

/-- The values of LowBits that pass, and set no hint (false) or may set one (true), beside the coefficient x of c t₀. -/
def lo (x : Int) : Bool → Int
  | false => if 0 ≤ x then -261691 else -261691 + (x.natAbs - 196 : Nat)
  | true => if 0 ≤ x then 261691 - (x.natAbs - 196 : Nat) + 1 else -261691
def hi (x : Int) : Bool → Int
  | false => if 0 ≤ x then 261691 - (x.natAbs - 196 : Nat) else 261691
  | true => if 0 ≤ x then 261691 else -261691 + (x.natAbs - 196 : Nat) - 1
theorem strip_facts {x : Int} (h : x.natAbs ≤ xmax) : (∀ c, -261691 ≤ lo x c ∧ hi x c ≤ 261691 ∧ lo x c ≤ hi x c + 1) ∧
    (hi x false < lo x true ∨ hi x true < lo x false) ∧ hi x false + 1 - lo x false = (523383 - (x.natAbs - 196) : Nat) ∧
    hi x true + 1 - lo x true = 523383 - (523383 - (x.natAbs - 196) : Nat) ∧ -261888 < lo x false + x ∧ hi x false + x < 261888 ∧ x.natAbs < 261888 := by
  have : xmax < 261888 := by decide
  refine ⟨fun c => ?_, ?_⟩
  · cases c <;> simp only [lo, hi] <;> split <;> omega
  · simp only [lo, hi]; split <;> omega

/-- r lies in the strips, in the second at most at ω places. -/
def Inside (x : Idx 6 → Int) (r : V 6) : Prop := ∃ γ : Idx 6 → Bool, (univ.filter fun j => γ j = true).card < 56 ∧
  ∀ j, lo (x j) (γ j) ≤ Rejected.lowBits 261888 (r j) ∧ Rejected.lowBits 261888 (r j) ≤ hi (x j) (γ j)
theorem ok_of {A : Mat} {s t₀ y : Nat → Int} {c : Sig.NP Int} (hx : ∀ n < 1536, (times c t₀ n).natAbs ≤ xmax)
    (hz : ∀ i, fZ 524092 (ofZ 5 y + c1 c s) i = false)
    (hr : Inside (fun j => times c t₀ (256 * j.1 + j.2)) (app (Rejected.flat (rejA A)) (ofZ 5 y) - c2 c s)) : ok A s t₀ c y = true := by
  have ez : toZ 5 (fun l => polysQ y l + toq c * polysQ s l) = ofZ 5 y + c1 c s := by rw [toZ_add, toZ_polysQ]; rfl
  have cz := cent_idx fun l => polysQ y l + toq c * polysQ s l
  rw [ez] at cz
  have er : toZ 6 (fun i => matVec A (polysQ y) i - toq c * polysQ s (5 + i)) = app (Rejected.flat (rejA A)) (ofZ 5 y) - c2 c s := by
    rw [toZ_sub, toZ_matVec, toZ_polysQ]; rfl
  rw [← er] at hr
  have hx' : ∀ j : Idx 6, (times c t₀ (256 * j.1 + j.2)).natAbs ≤ xmax := fun j => hx _ (by have := j.1.2; have := j.2.2; omega)
  unfold ok
  dsimp only
  generalize (fun i => matVec A (polysQ y) i - toq c * polysQ s (5 + i)) = r at hr ⊢
  obtain ⟨γ, g1, g2⟩ := hr
  dsimp only at g2
  have z := (lst_or 5 _).2 hz
  have w : weight (hint (fun i => toq c * polysQ t₀ i) r) < 56 := by
    refine Nat.lt_of_le_of_lt (weight_le _ γ fun j e => ?_) g1
    have a := g2 j
    have f := strip_facts (hx' j)
    have f1 := f.1 false
    rw [e] at a
    unfold Lat.toZ at a
    rw [low_cast (Sig.Polys.coef_range _ _)] at a
    have t : times c t₀ (256 * j.1 + j.2) = Sig.cmod (coef (toq c * polysQ t₀ j.1) j.2) 8380417 := by
      unfold times cent; rw [flat_idx]
    unfold hint
    exact no_hint (by omega) (by rw [← t]; omega)
  have p : ∀ j, fR (toZ 6 r) j = false := fun j => by
    have a := g2 j
    have f := (strip_facts (hx' j)).1 (γ j)
    unfold fR
    exact decide_eq_false (not_le.2 (abs_lt.2 ⟨by omega, by omega⟩))
  have m : xmax < 261888 := by decide
  have h : hintOk (fun i => toq c * polysQ t₀ i) r := ⟨fun n hn => Nat.lt_of_le_of_lt (hx n hn) m, Nat.le_of_lt_succ w⟩
  have fz := failZ_eq 0 cz
  rw [show ((0 : Fin (2 ^ 18)) : Nat) = 0 from rfl, Nat.cast_zero, sub_zero] at fz
  rw [fz, z, failR_eq, (lst_or 6 _).2 p, decide_eq_true h]
  rfl

theorem card_ratio : ((box (-(524092 - 1)) (524092 - 1)).card : ℝ) / (box (-524287) 524288).card = (passZ : ℚ) := by
  have a : ((ival Rejected.q (-(524092 - 1)) (524092 - 1)).card : ℝ) = 1048183 := by
    have := card_I (B := 524092) ⟨by omega, by omega⟩
    rw [show (ival Rejected.q (-(524092 - 1)) (524092 - 1)).card = 1048183 by omega]; rfl
  have c (lo hi : ℤ) : (box lo hi).card = (ival Rejected.q lo hi).card ^ 1280 := by
    unfold box
    rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  rw [c, c, passZ, Rat.cast_pow, Rat.cast_div, Rat.cast_ofNat, Rat.cast_ofNat, Nat.cast_pow, Nat.cast_pow, a, card_S, ← div_pow]

/-- On vectors modulo q: a₁ = c s₁, a₂ = c s₂, and x holds the coefficients of c t₀. -/
theorem inner (W : Weights) (A : Rejected.Mat 6 5) (x : Idx 6 → Int) (hx : ∀ j, (x j).natAbs ≤ xmax) {a₁ : V 5}
    (h₁ : ∀ i, Rejected.size (a₁ i) ≤ 196) (a₂ : V 6) :
    ((passZ : ℚ) : ℝ) * ((passR : ℚ) * (below e 56 (∑ j, wt (x j).natAbs) : ℚ) - D A) ≤ avg (box (-524287) 524288) fun f =>
      if (∀ i, fZ 524092 (f + a₁) i = false) ∧ Inside x (app (Rejected.flat A) f - a₂) then 1 else 0 := by
  have f := fun j => strip_facts (hx j)
  have s := Rejected.Strips.strips (g := 261888) (m := 16) (by simp) (b := 2 * 524288 / 3) (by norm_num)
    (fun _ : Idx 5 => ival Rejected.q (-(524092 - 1)) (524092 - 1)) (fun _ => ⟨_, _, rfl⟩)
    (fun _ => by
      have := card_I (B := 524092) ⟨by omega, by omega⟩
      rw [show (ival Rejected.q (-(524092 - 1)) (524092 - 1)).card = 1048183 by omega]; norm_num)
    (fun j => lo (x j)) (fun j => hi (x j)) (fun j c => by have := (f j).1 c; omega) (fun j c => by have := (f j).1 c; omega)
    (fun j c => ((f j).1 c).2.2) (fun j => (f j).2.1) (Rejected.flat A) (app (Rejected.flat A) a₁ + a₂) 56
  have b := Rejected.Strips.le_few (e := e) (by decide +kernel) (by decide +kernel)
    (fun j c => ((16 : ℕ) : ℝ) * ((hi (x j) c + 1 - lo (x j) c : ℤ) : ℝ) / Rejected.q) (fun j => wt (x j).natAbs)
    (ρ := 16 * 523383 / 8380417) (by norm_num)
    (fun j => by
      rw [← add_div, ← mul_add, ← Int.cast_add, (f j).2.2.1, (f j).2.2.2.1, add_sub_cancel, Rejected.q_val]; norm_num)
    (fun j => by
      have : (0 : ℤ) ≤ hi (x j) true + 1 - lo (x j) true := by have := (f j).1 true; omega
      have : (0 : ℝ) ≤ ((hi (x j) true + 1 - lo (x j) true : ℤ) : ℝ) := by exact_mod_cast this
      exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) this) (Nat.cast_nonneg _))
    (fun j => by
      have w : ((((1 - e) ^ wt (x j).natAbs * 523383 : ℚ)) : ℝ) ≤ _ := Rat.cast_le.2 (W _ (hx j))
      rw [Rat.cast_mul, Rat.cast_natCast, Rat.cast_ofNat] at w
      rw [(f j).2.2.1, Int.cast_natCast, Rejected.q_val, Nat.cast_ofNat, Nat.cast_ofNat]
      linarith) univ 56
  have r : ((passR : ℚ) : ℝ) = (16 * 523383 / 8380417 : ℝ) ^ (univ : Finset (Idx 6)).card := by
    rw [card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, passR, Rat.cast_pow, Rat.cast_div, Rat.cast_mul]
    rfl
  have i0 : ((box (-(524092 - 1)) (524092 - 1)).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Nat.pos_iff_ne_zero.1 (Nat.lt_of_lt_of_le (Nat.pow_pos (Nat.pow_pos Nat.two_pos)) (card_box (B := 524092) ⟨by omega, by omega⟩)))
  have p := pass_sum h₁ (B := 524092) ⟨by omega, by omega⟩ fun z =>
    if Inside x (app (Rejected.flat A) z - (app (Rejected.flat A) a₁ + a₂)) then 1 else 0
  have t : avg (box (-524287) 524288) (fun f => if (∀ i, fZ 524092 (f + a₁) i = false) ∧ Inside x (app (Rejected.flat A) f - a₂) then 1 else 0) =
      (passZ : ℚ) * avg (box (-(524092 - 1)) (524092 - 1)) fun z =>
        if Inside x (app (Rejected.flat A) z - (app (Rejected.flat A) a₁ + a₂)) then 1 else 0 := by
    unfold avg
    rw [← p, ← card_ratio, div_mul_div_comm, mul_comm ((box (-524287) 524288).card : ℝ), mul_div_mul_left _ _ i0]
    refine congrArg (· / _) (sum_congr rfl fun y _ => ?_)
    rw [app_add, show ∀ u v w : V 6, u + v - (v + w) = u - w from fun u v w => by ring]
    by_cases c : ∀ i, fZ 524092 (y + a₁) i = false
    · rw [if_pos c]; exact if_congr (and_iff_right c) rfl rfl
    · rw [if_neg c]; exact if_neg fun h => c h.1
  rw [t, r]
  refine mul_le_mul_of_nonneg_left (le_trans (sub_le_sub_right b _) ?_) (by rw [← card_ratio]; exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  unfold D box
  exact s

theorem attempt (W : Weights) : Attempt := fun A s t₀ c hA hs hc hx => by
  obtain ⟨h1, h2⟩ := size_c hs hc
  have hx' : ∀ j : Idx 6, (times c t₀ (256 * j.1 + j.2)).natAbs ≤ xmax := fun j => hx _ (by have := j.1.2; have := j.2.2; omega)
  have hn : ((List.range 1536).map fun n => wt (times c t₀ n).natAbs).sum = ∑ j : Idx 6, wt (times c t₀ (256 * j.1 + j.2)).natAbs := by
    rw [list_range, show 1536 = 256 * 6 from rfl, range_rows, sum_idx fun i j => wt (times c t₀ (256 * i + j)).natAbs]
  have G := mask_avg fun f => if (∀ i, fZ 524092 (f + c1 c s) i = false) ∧
    Inside (fun j => times c t₀ (256 * j.1 + j.2)) (app (Rejected.flat (rejA A)) f - c2 c s) then 1 else 0
  refine Rat.le_trans ((Rat.cast_le (K := ℝ)).1 (le_of_le_of_eq ?_ G.symm)) (E_mono _ fun y => ?_)
  rotate_left
  · split
    · next h => rw [ok_of hx h.1 h.2]; exact Rat.le_refl
    · exact ind_nonneg _
  rw [hn]
  have key := inner W (rejA A) (fun j => times c t₀ (256 * j.1 + j.2)) hx' h1 (c2 c s)
  have d := D_nonneg (rejA A)
  have z : (0 : ℝ) ≤ (passZ : ℚ) := by rw [← card_ratio]; exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  unfold Even at hA
  rw [Rat.cast_mul, Rat.cast_sub, Rat.cast_mul]
  refine le_trans (mul_le_mul_of_nonneg_left (by linarith) z) (le_trans key (avg_mono _ fun f => le_of_eq ?_))
  split_ifs
  · exact Rat.cast_one.symm
  · exact Rat.cast_zero.symm

theorem uneven : Uneven := by
  refine (Rat.cast_le (K := ℝ)).1 ?_
  unfold Dist.Pr Even
  rw [mat_avg fun M => ind (decide (¬ 2 * D M ≤ ((1 / 2 ^ 300 : Rat) : ℝ)))]
  have m := D_mean
  have p := pos_pow2 300
  refine le_trans (avg_mono _ (g := fun M => 2 * (2 ^ 300 * D M) + 0) fun M => ?_) ?_
  · have d := D_nonneg M
    have z : (0 : ℝ) < 2 ^ 300 := by positivity
    by_cases h : 2 * D M ≤ ((1 / 2 ^ 300 : Rat) : ℝ)
    · rw [decide_eq_false (not_not.2 h), ind_false, Rat.cast_zero]
      exact add_nonneg (mul_nonneg zero_le_two (mul_nonneg z.le d)) le_rfl
    · rw [decide_eq_true h, ind_true, Rat.cast_one]
      rw [cast_pow2, Rat.cast_one, not_le, div_lt_iff₀ z] at h
      linarith
  · rw [avg_lin ⟨fun _ _ _ => 0, mem_univ _⟩, add_zero]
    have e : avg univ (fun M : Rejected.Mat 6 5 => 2 ^ 300 * D M) = 2 ^ 300 * avg univ D := by
      unfold avg; rw [← mul_sum, mul_div_assoc]
    have n : ((2 * (2 ^ 300 * (1 / 2 ^ 551)) : ℚ) : ℝ) ≤ ((1 / 2 ^ 240 : ℚ) : ℝ) := Rat.cast_le.2 (by decide +kernel)
    rw [e]
    refine le_trans ?_ n
    rw [Rat.cast_mul, Rat.cast_mul, cast_pow2, Rat.cast_pow, Rat.cast_one, Rat.cast_ofNat]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left m (by positivity)) (by norm_num)
end MlDsa.Complete
