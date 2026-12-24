import LowerBounds.Joint.Statement.Sides
import LowerBounds.Joint.Proof.Rect
import LowerBounds.Joint.Proof.Entropy

/-! # Two sides and a tag

Two views give shares of a short value. A tag cuts the outcomes into cells, and in each cell any share of the first side
occurs with any share of the second. Then the two ranges add up to at most the width. The second view fixes the tag,
and the first leaves few values of it. -/

open Finset Function

set_option linter.unusedSectionVars false

namespace LowerBounds.Joint

open Var
open Real (logb log log_pos logb_prod logb_inv log_le_sub_one_of_pos log_div)

/-- Intervals for the value, given the tag and the share of one side. -/
structure Boxes {Ω T₁ T₂ G : Type} (g₁ : Ω → T₁) (g₂ : Ω → T₂) (tag : Ω → G) {n : ℕ} (W : Fin n → ℤ)
    (Y : Ω → Fin n → ℤ) where
  lo₁ : G → T₁ → Fin n → ℤ
  lo₂ : G → T₂ → Fin n → ℤ
  r₁ : G → Fin n → ℤ
  r₂ : G → Fin n → ℤ
  pos₁ : ∀ t k, 0 ≤ r₁ t k
  pos₂ : ∀ t k, 0 ≤ r₂ t k
  add : ∀ t k, r₁ t k + r₂ t k ≤ W k
  mem₁ : ∀ ω k, lo₁ (tag ω) (g₁ ω) k ≤ Y ω k ∧ Y ω k ≤ lo₁ (tag ω) (g₁ ω) k + r₁ (tag ω) k
  mem₂ : ∀ ω k, lo₂ (tag ω) (g₂ ω) k ≤ Y ω k ∧ Y ω k ≤ lo₂ (tag ω) (g₂ ω) k + r₂ (tag ω) k

variable {Ω T₁ T₂ G : Type} [Fintype Ω] {g₁ : Ω → T₁} {g₂ : Ω → T₂} {tag : Ω → G} {n : ℕ} {q W : ℤ}
  {Y : Ω → Fin n → ℤ} {w : Ω → ℝ}

theorem exists_boxes [Nonempty Ω] {W : Fin n → ℤ} (y₁ : T₁ → Fin n → ℤ) (y₂ : T₂ → Fin n → ℤ)
    (hY : ∀ ω k, Y ω k ≡ y₁ (g₁ ω) k + y₂ (g₂ ω) k [ZMOD q]) (hW : ∀ k, Width (W k) fun ω => (Y ω k : ℝ))
    (hq : ∀ k, 2 * W k < q)
    (mix : ∀ ω ω', tag ω = tag ω' → ∃ ν, tag ν = tag ω ∧ y₁ (g₁ ν) = y₁ (g₁ ω) ∧ y₂ (g₂ ν) = y₂ (g₂ ω')) :
    Nonempty (Boxes g₁ g₂ tag W Y) := by
  classical
  choose a ha using hW
  have hI : ∀ k ω, ⌈a k⌉ ≤ Y ω k ∧ Y ω k ≤ ⌈a k⌉ + W k := fun k ω => ⟨Int.ceil_le.2 (ha k ω).1, by
    have := (ha k ω).2; have := Int.le_ceil (a k)
    have : (Y ω k : ℝ) ≤ (⌈a k⌉ + W k : ℤ) := by push_cast; linarith
    exact_mod_cast this⟩
  have W0 : ∀ k, 0 ≤ W k := fun k => by have := hI k (Classical.arbitrary Ω); omega
  let v : Fin n → Ω → Bool → ℤ := fun k ω s => if s then y₁ (g₁ ω) k else y₂ (g₂ ω) k
  let F : Fin n → (Bool → ℤ) → ℤ := fun k x => ⌈a k⌉ + (x true + x false - ⌈a k⌉) % q
  have eF : ∀ k ω, F k (v k ω) = Y ω k := fun k ω => by
    have i := hI k ω; have := W0 k; have := hq k
    have : (y₁ (g₁ ω) k + y₂ (g₂ ω) k - ⌈a k⌉) % q = Y ω k - ⌈a k⌉ :=
      ((hY ω k).symm.sub_right _).eq.trans (Int.emod_eq_of_lt (by omega) (by omega))
    simp only [F, v, if_true, Bool.false_eq_true, if_false, this]; ring
  have hR := fun t k => ranges (X := fun _ : Bool => ℤ) (A := (univ.filter fun ω => tag ω = t).image (v k)) (a := ⌈a k⌉)
    (fun x hx x' hx' s => by
      obtain ⟨ω, hω, rfl⟩ := mem_image.1 hx; obtain ⟨ω', hω', rfl⟩ := mem_image.1 hx'
      have e := (mem_filter.1 hω).2; have e' := (mem_filter.1 hω').2
      cases s
      · obtain ⟨ν, e1, e2, e3⟩ := mix ω ω' (e.trans e'.symm)
        exact mem_image.2 ⟨ν, mem_filter.2 ⟨mem_univ _, e1.trans e⟩, funext fun s => by cases s <;> simp [v, e2, e3]⟩
      · obtain ⟨ν, e1, e2, e3⟩ := mix ω' ω (e'.trans e.symm)
        exact mem_image.2 ⟨ν, mem_filter.2 ⟨mem_univ _, e1.trans e'⟩, funext fun s => by cases s <;> simp [v, e2, e3]⟩)
    (W0 k) (hq k) (fun s x => x s) (fun _ _ _ _ _ e => e) (F k)
    (fun x hx => by
      obtain ⟨ω, -, rfl⟩ := mem_image.1 hx
      rw [eF]; simpa [v] using hY ω k)
    fun x hx => by obtain ⟨ω, -, rfl⟩ := mem_image.1 hx; rw [eF]; exact hI k ω
  choose lo r h1 h2 h3 h4 using hR
  refine ⟨⟨fun t x k => lo t k false fun _ => y₁ x k, fun t x k => lo t k true fun _ => y₂ x k, fun t k => r t k false,
    fun t k => r t k true, fun _ _ => h2 .., fun _ _ => h2 .., fun t k => ?_, fun ω k => ?_, fun ω k => ?_⟩⟩
  · have := h3 t k; simp only [Fintype.univ_bool, mem_singleton, Bool.true_eq_false, not_false_eq_true, sum_insert,
      sum_singleton] at this; omega
  · have := h4 (tag ω) k false _ (mem_image_of_mem _ (mem_filter.2 ⟨mem_univ ω, rfl⟩))
    rwa [eF, ← h1 _ k false _ (y₁ (g₁ ω) k), show update (v k ω) false (y₁ (g₁ ω) k) = fun _ => y₁ (g₁ ω) k from
      funext fun s => by cases s <;> simp [v]] at this
  · have := h4 (tag ω) k true _ (mem_image_of_mem _ (mem_filter.2 ⟨mem_univ ω, rfl⟩))
    rwa [eF, ← h1 _ k true _ (y₂ (g₂ ω) k), show update (v k ω) true (y₂ (g₂ ω) k) = fun _ => y₂ (g₂ ω) k from
      funext fun s => by cases s <;> simp [v]] at this

/-- The entropy given a view, less the advice, is at most that of a box of the mean side. -/
theorem box_side {T : Type} (hw : ∀ ω, 0 ≤ w ω) (h1 : ∑ ω, w ω = 1) (hn : 0 < n) (g : Ω → T) (lo : G → T → Fin n → ℤ)
    (r : G → Fin n → ℤ) (r0 : ∀ t k, 0 ≤ r t k)
    (mem : ∀ ω k, lo (tag ω) (g ω) k ≤ Y ω k ∧ Y ω k ≤ lo (tag ω) (g ω) k + r (tag ω) k) (N : T → ℝ)
    (N0 : ∀ t, 0 < N t) (hN : ∀ t, ∃ S : Finset G, (∀ ω, g ω = t → tag ω ∈ S) ∧ (S.card : ℝ) ≤ N t) :
    (2 : ℝ) ^ ((condEnt w g Y - ∑ ω, w ω * logb 2 (N (g ω))) / n) ≤ (∑ ω, w ω * ∑ k, ((r (tag ω) k : ℝ) + 1)) / n := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have l2 : 0 < log 2 := log_pos one_lt_two
  have rp : ∀ t k, (1 : ℝ) ≤ r t k + 1 := fun t k => by
    have : (0 : ℝ) ≤ r t k := by exact_mod_cast r0 t k
    linarith
  have in1 : ∀ ω k, boxGuess (lo (tag ω) (g ω) k) (r (tag ω) k) (Y ω k) = 1 / (r (tag ω) k + 1) :=
    fun ω k => if_pos (mem ω k)
  have cst : ∀ c : ℝ, ∑ ω, w ω * ∑ _k : Fin n, c = n * c := fun c => by rw [← sum_mul, h1]; simp
  obtain ⟨E, hE⟩ : ∃ E, E = ∑ ω, w ω * ∑ k, ((r (tag ω) k : ℝ) + 1) := ⟨_, rfl⟩
  have E1 : n * 1 ≤ E := by
    rw [hE, ← cst]; exact sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (sum_le_sum fun k _ => rp ..) (hw ω)
  have c0 : 0 < E / n := div_pos (by linarith) n0
  rw [← hE]
  refine (Real.le_logb_iff_rpow_le one_lt_two c0).1 ((div_le_iff₀ n0).2 ?_)
  have b := condEnt_le_advice hw g Y tag N N0 hN (fun x t y => ∏ k, boxGuess (lo t x k) (r t k) (y k))
    (fun x t y => prod_nonneg fun k _ => boxGuess_nonneg (r0 t k) _ _)
    (fun x t => prod_guess (fun k => boxGuess (lo t x k) (r t k)) (fun k _ => boxGuess_nonneg (r0 t k) _ _)
      fun k => boxGuess_sum (r0 t k) _)
    fun ω => prod_pos fun k _ => (in1 ω k).symm ▸ one_div_pos.2 (zero_lt_one.trans_le (rp _ k))
  simp only [mul_sub, sum_sub_distrib] at b
  rw [sub_eq_add_neg _ (∑ ω, w ω * logb 2 (∏ k, _)), ← sum_neg_distrib] at b
  refine (sub_le_iff_le_add'.2 b).trans ((sum_le_sum (g := fun ω => w ω * ∑ _k : Fin n, (logb 2 (E / n) - 1 / log 2) +
    w ω * (∑ k, ((r (tag ω) k : ℝ) + 1)) / (E / n * log 2)) fun ω _ => ?_).trans (le_of_eq ?_))
  · rw [← mul_neg, mul_div_assoc, ← mul_add, sum_div, ← sum_add_distrib, prod_congr rfl fun k _ => in1 ω k,
      logb_prod _ _ fun k _ => (one_div_pos.2 (zero_lt_one.trans_le (rp _ k))).ne', ← sum_neg_distrib]
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun k _ => ?_) (hw ω)
    have x0 := zero_lt_one.trans_le (rp (tag ω) k)
    have := log_le_sub_one_of_pos (div_pos x0 c0)
    rw [log_div x0.ne' c0.ne'] at this
    rw [one_div, logb_inv, neg_neg, logb, logb, ← div_div, ← sub_div, ← add_div]
    exact div_le_div_of_nonneg_right (by linarith) l2.le
  · rw [sum_add_distrib, cst, ← sum_div, ← hE]
    have : E ≠ 0 := by linarith
    field_simp; ring

theorem Boxes.entropy (Bx : Boxes g₁ g₂ tag (fun _ => W) Y) (hw : ∀ ω, 0 ≤ w ω) (h1 : ∑ ω, w ω = 1) (hn : 0 < n) (N : T₁ → ℝ)
    (N0 : ∀ t, 0 < N t) (hN : ∀ t, ∃ S : Finset G, (∀ ω, g₁ ω = t → tag ω ∈ S) ∧ (S.card : ℝ) ≤ N t)
    (h₂ : ∀ ω ω', g₂ ω = g₂ ω' → tag ω = tag ω') :
    (2 : ℝ) ^ (condEnt w g₂ Y / n) + 2 ^ ((condEnt w g₁ Y - ∑ ω, w ω * logb 2 (N (g₁ ω))) / n) ≤ W + 2 := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have a := box_side hw h1 hn g₁ Bx.lo₁ Bx.r₁ Bx.pos₁ Bx.mem₁ N N0 hN
  have b := box_side hw h1 hn g₂ Bx.lo₂ Bx.r₂ Bx.pos₂ Bx.mem₂ (fun _ => 1) (fun _ => one_pos) fun t => by
    by_cases e : ∃ ω₀, g₂ ω₀ = t
    · obtain ⟨ω₀, rfl⟩ := e
      exact ⟨{tag ω₀}, fun ω e => mem_singleton.2 (h₂ _ _ e), by simp⟩
    · exact ⟨∅, fun ω c => absurd ⟨ω, c⟩ e, by simp⟩
  simp only [Real.logb_one, mul_zero, sum_const_zero, sub_zero] at b
  refine (add_le_add b a).trans ?_
  rw [← add_div, ← sum_add_distrib, div_le_iff₀ n0, ← one_mul (_ * (n : ℝ)), ← h1, sum_mul]
  refine sum_le_sum fun ω _ => ?_
  rw [← mul_add, ← sum_add_distrib]
  refine mul_le_mul_of_nonneg_left ((sum_le_sum (g := fun _ => (W : ℝ) + 2) fun k _ => ?_).trans
    (le_of_eq (by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]))) (hw ω)
  have : ((Bx.r₁ (tag ω) k + Bx.r₂ (tag ω) k : ℤ) : ℝ) ≤ W := by exact_mod_cast Bx.add _ k
  push_cast at this; linarith

/-- The inequality of means, in the form that is used twice below. -/
theorem prod_le_of_sum_le {x : Fin n → ℝ} {m : ℝ} (x0 : ∀ k, 0 ≤ x k) (h : ∑ k, x k ≤ n * m) : ∏ k, x k ≤ m ^ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have am := Real.geom_mean_le_arith_mean_weighted univ (fun _ : Fin n => (n : ℝ)⁻¹) x (fun _ _ => by positivity)
    (by simp; field_simp) fun k _ => x0 k
  rw [Real.finset_prod_rpow _ _ (fun k _ => x0 k), ← mul_sum] at am
  have p0 : 0 ≤ ∏ k, x k := prod_nonneg fun k _ => x0 k
  rw [← Real.rpow_inv_natCast_pow p0 hn.ne']
  exact pow_le_pow_left₀ (by positivity) (am.trans (by rw [inv_mul_le_iff₀ n0]; exact h)) n

theorem Boxes.accepted (Bx : Boxes g₁ g₂ tag (fun _ => W) Y) (hw : ∀ ω, 0 ≤ w ω) (h1 : ∑ ω, w ω = 1) {N : ℕ}
    (hN : ∀ t, ∃ S : Finset G, (∀ ω, g₁ ω = t → tag ω ∈ S) ∧ S.card ≤ N)
    (h₂ : ∀ ω ω', g₂ ω = g₂ ω' → tag ω = tag ω') {β : ℤ} (β0 : 0 ≤ β) {z : Ω → Fin n → ℤ} {pass : Ω → Prop}
    (hz : ∀ ω k, pass ω → |z ω k - Y ω k| ≤ β) {D V a : ℝ} (D0 : 0 ≤ D) (V0 : 0 < V) (d₁ : Dominated w g₁ pass z D V)
    (d₂ : Dominated w g₂ pass z D V) (a0 : 0 ≤ a) (a1 : a ≤ W + 2 + 4 * β) :
    pr w pass ≤ D * (a ^ n + N * (W + 2 + 4 * β - a) ^ n) / V := by
  classical
  let box : (Fin n → ℤ) → (Fin n → ℤ) → Finset (Fin n → ℤ) := fun lo r =>
    Fintype.piFinset fun k => Icc (lo k - β) (lo k + r k + β)
  have cardb : ∀ lo r, (∀ k, 0 ≤ r k) → ((box lo r).card : ℝ) = ∏ k, ((r k : ℝ) + 1 + 2 * β) := fun lo r hr => by
    rw [Fintype.card_piFinset, Nat.cast_prod]
    refine prod_congr rfl fun k _ => ?_
    have := hr k
    have : ((Icc (lo k - β) (lo k + r k + β)).card : ℤ) = r k + 1 + 2 * β := by
      rw [Int.card_Icc_of_le _ _ (by omega)]; ring
    exact_mod_cast this
  have inb : ∀ ω lo r, pass ω → (∀ k, lo k ≤ Y ω k ∧ Y ω k ≤ lo k + r k) → z ω ∈ box lo r := fun ω lo r hp h =>
    Fintype.mem_piFinset.2 fun k => by have := abs_le.1 (hz ω k hp); have := h k; rw [mem_Icc]; omega
  have x0 : ∀ {r : ℤ}, 0 ≤ r → (0 : ℝ) ≤ r + 1 + 2 * β := fun h => by exact_mod_cast (by omega)
  let wide : G → Prop := fun t => a ^ n < ∏ k, ((Bx.r₂ t k : ℝ) + 1 + 2 * β)
  have small : ∀ t, wide t → ∏ k, ((Bx.r₁ t k : ℝ) + 1 + 2 * β) ≤ (W + 2 + 4 * β - a) ^ n := fun t ht => by
    refine prod_le_of_sum_le (fun k => x0 (Bx.pos₁ t k)) ?_
    have s := lt_of_not_ge fun c => not_le.2 ht (prod_le_of_sum_le (fun k => x0 (Bx.pos₂ t k)) c)
    have := sum_le_sum (s := univ) (f := fun k => (Bx.r₁ t k : ℝ) + 1 + 2 * β + (Bx.r₂ t k + 1 + 2 * β))
      (g := fun _ => (W : ℝ) + 2 + 4 * β) fun k _ => by
        have : ((Bx.r₁ t k + Bx.r₂ t k : ℤ) : ℝ) ≤ W := by exact_mod_cast Bx.add t k
        push_cast at this; linarith
    rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    linarith
  choose S S1 S2 using hN
  let E₁ : T₁ → Finset (Fin n → ℤ) := fun x => ((S x).filter wide).biUnion fun t => box (Bx.lo₁ t x) (Bx.r₁ t)
  let E₂ : T₂ → Finset (Fin n → ℤ) := fun x =>
    ((univ.filter fun ω => g₂ ω = x ∧ ¬ wide (tag ω)).image tag).biUnion fun t => box (Bx.lo₂ t x) (Bx.r₂ t)
  have c₁ : ∀ x, ((E₁ x).card : ℝ) ≤ N * (W + 2 + 4 * β - a) ^ n := fun x => by
    refine (Nat.cast_le.2 card_biUnion_le).trans ?_
    rw [Nat.cast_sum]
    refine (sum_le_card_nsmul _ _ _ fun t ht => (cardb _ _ (Bx.pos₁ t)).trans_le (small t (mem_filter.1 ht).2)).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 ((card_filter_le _ _).trans (S2 x))) (pow_nonneg (by linarith) n)
  have c₂ : ∀ x, ((E₂ x).card : ℝ) ≤ a ^ n := fun x => by
    refine (Nat.cast_le.2 card_biUnion_le).trans ?_
    rw [Nat.cast_sum]
    refine (sum_le_card_nsmul _ _ (a ^ n) fun t ht => (cardb _ _ (Bx.pos₂ t)).trans_le ?_).trans ?_
    · obtain ⟨ω, hω, rfl⟩ := mem_image.1 ht
      exact not_lt.1 (mem_filter.1 hω).2.2
    · rw [nsmul_eq_mul]
      refine mul_le_of_le_one_left (pow_nonneg a0 n) (Nat.cast_le_one.2 (card_le_one.2 fun t ht t' ht' => ?_))
      obtain ⟨ω, hω, rfl⟩ := mem_image.1 ht; obtain ⟨ω', hω', rfl⟩ := mem_image.1 ht'
      exact h₂ _ _ ((mem_filter.1 hω).2.1.trans (mem_filter.1 hω').2.1.symm)
  have mean : ∀ (f : Ω → ℝ) (c : ℝ), (∀ ω, f ω ≤ c) → D * (∑ ω, w ω * f ω) / V ≤ D * c / V := fun f c h =>
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ((sum_le_sum fun ω _ =>
      mul_le_mul_of_nonneg_left (h ω) (hw ω)).trans (by rw [← sum_mul, h1, one_mul])) D0) V0.le
  have b₁ := (d₁ E₁).trans (mean _ _ fun ω => c₁ _)
  have b₂ := (d₂ E₂).trans (mean _ _ fun ω => c₂ _)
  rw [mul_add, add_div]
  refine le_trans ?_ (add_le_add b₂ b₁)
  unfold pr
  rw [← sum_add_distrib]
  refine sum_le_sum fun ω _ => ?_
  have := hw ω
  by_cases hp : pass ω
  · by_cases c : wide (tag ω)
    · have : z ω ∈ E₁ (g₁ ω) := mem_biUnion.2 ⟨tag ω, mem_filter.2 ⟨S1 _ ω rfl, c⟩, inb ω _ _ hp (Bx.mem₁ ω)⟩
      simp only [hp, this, true_and, if_true]; split_ifs <;> linarith
    · have : z ω ∈ E₂ (g₂ ω) := mem_biUnion.2
        ⟨tag ω, mem_image_of_mem _ (mem_filter.2 ⟨mem_univ _, rfl, c⟩), inb ω _ _ hp (Bx.mem₂ ω)⟩
      simp only [hp, this, true_and, if_true]; split_ifs <;> linarith
  · simp [hp]

theorem pr_union_le (hw : ∀ ω, 0 ≤ w ω) {E E₁ E₂ : Ω → Prop} (h : ∀ ω, E ω → E₁ ω ∨ E₂ ω) :
    pr w E ≤ pr w E₁ + pr w E₂ := by
  unfold pr
  rw [← sum_add_distrib]
  refine sum_le_sum fun ω _ => ?_
  have := hw ω; have := h ω
  split_ifs <;> first | linarith | tauto

theorem Boxes.caught {W β : Fin n → ℤ} (Bx : Boxes g₁ g₂ tag W Y) (hw : ∀ ω, 0 ≤ w ω) {N : ℕ}
    (hN : ∀ t, ∃ S : Finset G, (∀ ω, g₁ ω = t → tag ω ∈ S) ∧ S.card ≤ N)
    (h₂ : ∀ ω ω', g₂ ω = g₂ ω' → tag ω = tag ω') (β0 : ∀ k, 0 ≤ β k) {z : Ω → Fin n → ℤ} {pass : Ω → Prop}
    (hz : ∀ ω k, pass ω → |z ω k - Y ω k| ≤ β k) {θ c₁ c₂ : ℝ}
    (d₂ : Uncaught w g₂ pass z 1 (θ ^ n * ∏ k, ((W k : ℝ) + 2 + 4 * β k)) c₂)
    (d₁ : Uncaught w g₁ pass z N ((1 - θ) ^ n * ∏ k, ((W k : ℝ) + 2 + 4 * β k)) c₁) : pr w pass ≤ c₂ + c₁ := by
  classical
  let box : (Fin n → ℤ) → (Fin n → ℤ) → (Fin n → ℤ) × (Fin n → ℤ) := fun lo r =>
    (fun k => lo k - β k, fun k => lo k + r k + β k)
  have cardb : ∀ lo r, (∀ k, 0 ≤ r k) → ((Fintype.piFinset fun k => Icc ((box lo r).1 k) ((box lo r).2 k)).card : ℝ) =
      ∏ k, ((r k : ℝ) + 1 + 2 * β k) := fun lo r hr => by
    rw [Fintype.card_piFinset, Nat.cast_prod]
    refine prod_congr rfl fun k _ => ?_
    have := hr k; have := β0 k
    have : ((Icc (lo k - β k) (lo k + r k + β k)).card : ℤ) = r k + 1 + 2 * β k := by
      rw [Int.card_Icc_of_le _ _ (by omega)]; ring
    exact_mod_cast this
  have inb : ∀ ω lo r, pass ω → (∀ k, lo k ≤ Y ω k ∧ Y ω k ≤ lo k + r k) →
      ∀ k, (box lo r).1 k ≤ z ω k ∧ z ω k ≤ (box lo r).2 k := fun ω lo r hp h k => by
    have := abs_le.1 (hz ω k hp); have := h k; simp only [box]; omega
  have x0 : ∀ {r : ℤ} k, 0 ≤ r → (0 : ℝ) < r + 1 + 2 * β k := fun k h => by have := β0 k; exact_mod_cast (by omega)
  have add : ∀ t k, (Bx.r₁ t k : ℝ) + 1 + 2 * β k + (Bx.r₂ t k + 1 + 2 * β k) ≤ W k + 2 + 4 * β k := fun t k => by
    have : ((Bx.r₁ t k + Bx.r₂ t k : ℤ) : ℝ) ≤ W k := by exact_mod_cast Bx.add t k
    push_cast at this; linarith
  have s0 : ∀ t k, (0 : ℝ) < W k + 2 + 4 * β k := fun t k =>
    (add_pos (x0 k (Bx.pos₁ t k)) (x0 k (Bx.pos₂ t k))).trans_le (add t k)
  have am : ∀ t (x : Fin n → ℝ) (m : ℝ), (∀ k, 0 < x k) → ∑ k, x k / (W k + 2 + 4 * β k) ≤ n * m →
      ∏ k, x k ≤ m ^ n * ∏ k, ((W k : ℝ) + 2 + 4 * β k) := fun t x m hx h => by
    have := prod_le_of_sum_le (fun k => (div_pos (hx k) (s0 t k)).le) h
    rwa [prod_div_distrib, div_le_iff₀ (prod_pos fun k _ => s0 t k)] at this
  let wide : G → Prop := fun t => θ ^ n * ∏ k, ((W k : ℝ) + 2 + 4 * β k) < ∏ k, ((Bx.r₂ t k : ℝ) + 1 + 2 * β k)
  have small : ∀ t, wide t → ∏ k, ((Bx.r₁ t k : ℝ) + 1 + 2 * β k) ≤ (1 - θ) ^ n * ∏ k, ((W k : ℝ) + 2 + 4 * β k) :=
    fun t ht => by
      refine am t _ _ (fun k => x0 k (Bx.pos₁ t k)) ?_
      have s := lt_of_not_ge fun c => not_le.2 ht (am t _ _ (fun k => x0 k (Bx.pos₂ t k)) c)
      have := sum_le_sum (s := univ) (g := fun _ => (1 : ℝ)) (f := fun k =>
        ((Bx.r₁ t k : ℝ) + 1 + 2 * β k) / (W k + 2 + 4 * β k) + (Bx.r₂ t k + 1 + 2 * β k) / (W k + 2 + 4 * β k))
        fun k _ => by rw [← add_div, div_le_one (s0 t k)]; exact add t k
      rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at this
      linarith
  choose S S1 S2 using hN
  have b₁ := d₁ (fun x => ((S x).filter wide).image fun t => box (Bx.lo₁ t x) (Bx.r₁ t)) fun x =>
    ⟨card_image_le.trans ((card_filter_le _ _).trans (S2 x)), fun b hb => by
      obtain ⟨t, ht, rfl⟩ := mem_image.1 hb
      exact (cardb _ _ (Bx.pos₁ t)).trans_le (small t (mem_filter.1 ht).2)⟩
  have b₂ := d₂ (fun x => ((univ.filter fun ω => g₂ ω = x ∧ ¬ wide (tag ω)).image tag).image
    fun t => box (Bx.lo₂ t x) (Bx.r₂ t)) fun x => ⟨card_image_le.trans (card_le_one.2 fun t ht t' ht' => by
      obtain ⟨ω, hω, rfl⟩ := mem_image.1 ht; obtain ⟨ω', hω', rfl⟩ := mem_image.1 ht'
      exact h₂ _ _ ((mem_filter.1 hω).2.1.trans (mem_filter.1 hω').2.1.symm)), fun b hb => by
      obtain ⟨t, ht, rfl⟩ := mem_image.1 hb
      obtain ⟨ω, hω, rfl⟩ := mem_image.1 ht
      exact (cardb _ _ (Bx.pos₂ _)).trans_le (not_lt.1 (mem_filter.1 hω).2.2)⟩
  refine le_trans (pr_union_le hw fun ω hp => ?_) (add_le_add b₂ b₁)
  by_cases c : wide (tag ω)
  · exact .inr ⟨hp, _, mem_image_of_mem _ (mem_filter.2 ⟨S1 _ ω rfl, c⟩), inb ω _ _ hp (Bx.mem₁ ω)⟩
  · exact .inl ⟨hp, _, mem_image_of_mem _ (mem_image_of_mem _ (mem_filter.2 ⟨mem_univ ω, rfl, c⟩)),
      inb ω _ _ hp (Bx.mem₂ ω)⟩

end LowerBounds.Joint
