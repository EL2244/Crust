import LowerBounds.Joint.Statement.NearWrap
import LowerBounds.Joint.Proof.Plain

/-! # Alternating sums over blocks of inputs

Colour the inputs with `D + 1` colours. The alternating sum over the colour classes has mean square `2^(D+1)` times the mass of
the parts that meet every class. It is a multiple of `q`, and it is not zero only near the ends of the interval. -/

open Finset Function

set_option linter.unusedSectionVars false

namespace LowerBounds.Joint.Var

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*} [∀ i, Fintype (X i)] {w : ∀ i, X i → ℝ}

/-- The average over the inputs in `A`. -/
def avgOn (w : ∀ i, X i → ℝ) (A : Finset ι) (f : (∀ i, X i) → ℝ) (u : ∀ i, X i) : ℝ := ∑ v, pw w v * f (mix A u v)

theorem avgOn_insert (hw : IsDist w) {A : Finset ι} {i : ι} (hi : i ∉ A) (f : (∀ i, X i) → ℝ) :
    avgOn w (insert i A) f = avgOn w A (avg w i f) := by
  funext u
  unfold avgOn
  rw [mean_avg hw i fun v => f (mix (insert i A) u v)]
  refine sum_congr rfl fun v _ => congrArg _ (sum_congr rfl fun x _ => congrArg _ (congrArg f (funext fun j => ?_)))
  by_cases c : j = i
  · subst c; simp [mix]
  · by_cases d : j ∈ A <;> simp [mix, Finset.piecewise, c, d]

theorem comp_E {V : Type*} [AddCommGroup V] [Module ℝ V] {B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {E : ι → V →ₗ[ℝ] V} (h : Proj B E) :
    ∀ (l : List ι) (U : Finset ι) (v : V) (i : ι), i ∈ l → E i (comp E l U v) = if i ∈ U then 0 else comp E l U v
  | [], _, _, _, hi => absurd hi (by simp)
  | j :: l, U, v, i, hi => by
    by_cases c : i = j
    · subst c
      by_cases u : i ∈ U <;> simp only [comp, u, if_true, if_false] <;> rw [← comp_comm h]
      · rw [map_sub, h.idem, comp_sub, sub_self]
      · rw [h.idem]
    · have ih := fun x => comp_E h l U x i ((List.mem_cons.1 hi).resolve_left c)
      by_cases u : j ∈ U <;> simp only [comp, u, if_true, if_false] <;> exact ih _

theorem avgOn_hoef (hw : IsDist w) (V : Finset ι) (f : (∀ i, X i) → ℝ) (A : Finset ι) :
    avgOn w A (hoef w V f) = if Disjoint V A then hoef w V f else 0 := by
  induction A using Finset.induction_on with
  | empty => funext u; simp [avgOn, mix, ← sum_mul, pw_sum hw]
  | insert i A hi ih =>
    rw [avgOn_insert hw hi, hoef, comp_E (proj_avg hw) _ V f i (by simp)]
    by_cases c : i ∈ V
    · rw [if_pos c, if_neg (by simp [c])]; funext u; simp [avgOn]
    · rw [if_neg c]; simpa [c, hoef] using ih

theorem Kf_eq (hw : IsDist w) (f : (∀ i, X i) → ℝ) (A : Finset ι) :
    Kf w f A = ∑ V, if Disjoint V A then ∑ ω, pw w ω * hoef w V f ω ^ 2 else 0 := by
  have e : Kf w f A = ∑ u, pw w u * (f u * avgOn w A f u) := by
    unfold Kf Ep avgOn; rw [Fintype.sum_prod_type]
    exact sum_congr rfl fun u _ => by simp only [mul_sum]; exact sum_congr rfl fun v _ => by ring
  have lin : avgOn w A f = ∑ V, avgOn w A (hoef w V f) := by
    funext u
    conv_lhs => rw [← hoef_sum (w := w) f]
    simp only [avgOn, Finset.sum_apply, mul_sum]; exact sum_comm
  rw [e, lin]
  simp only [avgOn_hoef hw, Finset.sum_apply, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun V _ => ?_
  split_ifs
  · conv_lhs => rw [← hoef_sum (w := w) f]
    simp only [Finset.sum_apply, sum_mul, mul_sum, hoef_sum]
    rw [sum_comm, sum_eq_single V (fun U _ h => hoef_orth hw U V h f f) (by simp)]
    simp only [sq]
  · simp

variable {β : Type*} [Fintype β] [DecidableEq β]

/-- The inputs whose colour lies in `S`. -/
def cls (c : ι → β) (S : Finset β) : Finset ι := univ.filter fun i => c i ∈ S

/-- The alternating sum over sets of colours. -/
def alt (c : ι → β) (f : (∀ i, X i) → ℝ) (p : (∀ i, X i) × (∀ i, X i)) : ℝ :=
  ∑ S : Finset β, (-1) ^ S.card * f (mix (cls c S) p.1 p.2)

theorem sign_symmDiff (S T : Finset β) : (-1 : ℝ) ^ (symmDiff S T).card = (-1) ^ T.card * (-1) ^ S.card := by
  have h1 := card_sdiff_add_card_inter S T
  have h2 := card_sdiff_add_card_inter T S
  rw [inter_comm] at h2
  rw [symmDiff_def, sup_eq_union, card_union_of_disjoint disjoint_sdiff_sdiff, ← pow_add,
    show T.card + S.card = (S \ T).card + (T \ S).card + 2 * (S ∩ T).card by omega, pow_add _ _ (2 * _), pow_mul]
  simp

theorem sum_symmDiff (T : Finset β) (g : Finset β → ℝ) : ∑ S, g (symmDiff S T) = ∑ S, g S :=
  Equiv.sum_comp (Involutive.toPerm (fun S => symmDiff S T) fun S => symmDiff_symmDiff_cancel_right T S) g

theorem alt_sw (c : ι → β) (f : (∀ i, X i) → ℝ) (T : Finset β) (p : (∀ i, X i) × (∀ i, X i)) :
    alt c f (sw (cls c T) p) = (-1) ^ T.card * alt c f p := by
  unfold alt
  rw [mul_sum, ← sum_symmDiff T]
  refine sum_congr rfl fun S _ => ?_
  rw [sign_symmDiff, mul_assoc]
  congr 3
  funext j
  by_cases a : c j ∈ S <;> by_cases b : c j ∈ T <;> simp [mix, sw, cls, Finset.piecewise, mem_symmDiff, a, b]

theorem Ep_alt_sq (hw : IsDist w) (c : ι → β) (f : (∀ i, X i) → ℝ) : Ep w (fun p => alt c f p ^ 2) =
    2 ^ Fintype.card β * ∑ V : Finset ι, if ∀ b, ∃ i ∈ V, c i = b then ∑ ω, pw w ω * hoef w V f ω ^ 2 else 0 := by
  have lin : ∀ F : Finset β → (∀ i, X i) × (∀ i, X i) → ℝ, Ep w (fun p => ∑ S, F S p) = ∑ S, Ep w (F S) := fun F => by
    simp only [Ep, mul_sum]; exact sum_comm
  have one : ∀ T : Finset β, Ep w (fun p => alt c f p * ((-1) ^ T.card * f (mix (cls c T) p.1 p.2))) =
      Ep w fun p => alt c f p * f p.1 := fun T => by
    rw [← Ep_sw (cls c T) fun p => alt c f p * f p.1]
    congr 1; funext p
    rw [comp_apply, alt_sw]; simp only [sw]; ring
  have e1 : Ep w (fun p => alt c f p ^ 2) = 2 ^ Fintype.card β * Ep w fun p => alt c f p * f p.1 := by
    have : (fun p => alt c f p ^ 2) = fun p => ∑ T : Finset β, alt c f p * ((-1) ^ T.card * f (mix (cls c T) p.1 p.2)) :=
      funext fun p => by rw [← mul_sum, sq]; rfl
    rw [this, lin]; simp [one]
  have e2 : Ep w (fun p => alt c f p * f p.1) = ∑ S : Finset β, (-1) ^ S.card * Kf w f (cls c S) := by
    simp only [alt, sum_mul]
    rw [lin]
    exact sum_congr rfl fun S _ => by simp only [Kf, Ep, mul_sum]; exact sum_congr rfl fun p _ => by ring
  rw [e1, e2]
  simp only [Kf_eq hw, mul_sum]
  rw [sum_comm]
  simp only [← mul_sum]
  congr 1
  refine sum_congr rfl fun V _ => ?_
  have d : ∀ S, Disjoint V (cls c S) ↔ S ⊆ (V.image c)ᶜ := fun S => by
    simp only [cls, disjoint_left, mem_filter, mem_univ, true_and, subset_iff, mem_compl, mem_image, not_exists, not_and]
    exact ⟨fun h b hb i hi e => h hi (e ▸ hb), fun h i hi hb => h hb i hi rfl⟩
  simp only [d, mul_ite, mul_zero, ← sum_filter, ← sum_mul]
  rw [show univ.filter (fun S => S ⊆ (V.image c)ᶜ) = ((V.image c)ᶜ).powerset by ext; simp]
  have := congrArg (Int.cast : ℤ → ℝ) (sum_powerset_neg_one_pow_card (x := (V.image c)ᶜ))
  push_cast at this
  rw [this, ite_mul, one_mul, zero_mul]
  exact if_congr (by simp [eq_univ_iff_forall]) rfl rfl

theorem alt_multiple {q : ℝ} {D : ℕ} {Y : (∀ i, X i) → ℝ} (h : CongDeg id q D Y) (c : ι → Fin (D + 1))
    (p : (∀ i, X i) × (∀ i, X i)) : ∃ k : ℤ, alt c Y p = q * k := by
  obtain ⟨φ, h1, h2, h3⟩ := h
  choose k hk using h3
  refine ⟨∑ S : Finset (Fin (D + 1)), (-1) ^ S.card * k (mix (cls c S) p.1 p.2), ?_⟩
  have z : ∀ e, alt c (φ e) p = 0 := fun e => by
    by_cases he : D < e.card
    · simp [alt, h2 e he]
    obtain ⟨b, -, hb⟩ := exists_mem_notMem_of_card_lt_card (s := e.image c) (t := univ)
      (card_image_le.trans_lt (by simp; omega))
    have := sum_symmDiff {b} fun S => (-1) ^ S.card * φ e (mix (cls c S) p.1 p.2)
    rw [sum_congr rfl fun S _ => show (-1) ^ (symmDiff S {b}).card * φ e (mix (cls c (symmDiff S {b})) p.1 p.2) =
      -((-1) ^ S.card * φ e (mix (cls c S) p.1 p.2)) from by
        rw [sign_symmDiff, h1 e _ (mix (cls c S) p.1 p.2) fun i hi => by
          have : c i ≠ b := fun x => hb (mem_image.2 ⟨i, hi, x⟩)
          by_cases a : c i ∈ S <;> simp [mix, cls, Finset.piecewise, mem_symmDiff, a, this]]
        simp, sum_neg_distrib] at this
    unfold alt; linarith
  have : alt c Y p = ∑ e, alt c (φ e) p + q * ∑ S : Finset (Fin (D + 1)), (-1) ^ S.card * (k (mix (cls c S) p.1 p.2) : ℝ) := by
    simp only [alt, hk, mul_add, sum_add_distrib, mul_sum]
    rw [sum_comm]; congr 1
    exact sum_congr rfl fun _ _ => by ring
  rw [this]; simp [z]

theorem alt_sq_le {q lo W a : ℝ} {D : ℕ} {Y : (∀ i, X i) → ℝ} (hI : ∀ ω, lo ≤ Y ω ∧ Y ω ≤ lo + W) (h : CongDeg id q D Y)
    (h2 : 2 ^ D * W < 2 * q) (ha : 2 ^ D * W - q < 2 ^ (D + 1) * a) (c : ι → Fin (D + 1)) (p : (∀ i, X i) × (∀ i, X i)) :
    alt c Y p ^ 2 ≤ q ^ 2 / (2 ^ (D + 1) * a - (2 ^ D * W - q)) *
      ∑ S : Finset (Fin (D + 1)), nearEnds lo W a (Y (mix (cls c S) p.1 p.2)) := by
  obtain ⟨k, hk⟩ := alt_multiple h c p
  have den := sub_pos.2 ha
  have n0 : 0 ≤ ∑ S : Finset (Fin (D + 1)), nearEnds lo W a (Y (mix (cls c S) p.1 p.2)) :=
    sum_nonneg fun S _ => le_max_left _ _
  have sg : ∑ S : Finset (Fin (D + 1)), (-1 : ℝ) ^ S.card = 0 := by
    have := congrArg (Int.cast : ℤ → ℝ) (sum_powerset_neg_one_pow_card (x := (univ : Finset (Fin (D + 1)))))
    rw [if_neg univ_nonempty.ne_empty, powerset_univ] at this
    exact_mod_cast this
  have key : ∀ s : ℝ, s = 1 ∨ s = -1 → 2 ^ (D + 1) * a - (2 ^ D * W - s * alt c Y p) ≤
      ∑ S : Finset (Fin (D + 1)), nearEnds lo W a (Y (mix (cls c S) p.1 p.2)) ∧ s * alt c Y p ≤ 2 ^ D * W := fun s hs => by
    have e : ∑ S : Finset (Fin (D + 1)), (W / 2 - s * ((-1) ^ S.card * (Y (mix (cls c S) p.1 p.2) - (lo + W / 2)))) =
        2 ^ D * W - s * alt c Y p := by
      simp only [sum_sub_distrib, ← mul_sum, mul_sub, ← sum_mul, sg, alt, sum_const, card_univ, Fintype.card_finset,
        Fintype.card_fin, nsmul_eq_mul]
      push_cast; ring
    have pt : ∀ S : Finset (Fin (D + 1)), min (Y (mix (cls c S) p.1 p.2) - lo) (lo + W - Y (mix (cls c S) p.1 p.2)) ≤
        W / 2 - s * ((-1) ^ S.card * (Y (mix (cls c S) p.1 p.2) - (lo + W / 2))) := fun S => by
      rcases neg_one_pow_eq_or ℝ S.card with t | t <;> rcases hs with rfl | rfl <;> rw [t] <;>
        linarith [min_le_right (Y (mix (cls c S) p.1 p.2) - lo) (lo + W - Y (mix (cls c S) p.1 p.2)),
          min_le_left (Y (mix (cls c S) p.1 p.2) - lo) (lo + W - Y (mix (cls c S) p.1 p.2))]
    rw [← e]
    constructor
    · rw [show (2 : ℝ) ^ (D + 1) * a = ∑ _S : Finset (Fin (D + 1)), a by simp, ← sum_sub_distrib]
      exact sum_le_sum fun S _ => le_trans (by linarith [pt S]) (le_max_right _ _)
    · have := sum_nonneg (s := univ) fun S _ => (le_min (sub_nonneg.2 (hI _).1) (sub_nonneg.2 (hI _).2)).trans (pt S)
      linarith
  have W0 : 0 ≤ 2 ^ D * W := mul_nonneg (by positivity) (by linarith [(hI p.1).1, (hI p.1).2])
  have q0 : 0 < q := by linarith
  have b1 := (key 1 (.inl rfl)).2; have b2 := (key (-1) (.inr rfl)).2
  have kb : -2 < k ∧ k < 2 := by
    rw [hk] at b1 b2
    exact ⟨by have : (-2 : ℝ) < k := by nlinarith
              exact_mod_cast this, by have : (k : ℝ) < 2 := by nlinarith
                                      exact_mod_cast this⟩
  rw [div_mul_eq_mul_div, le_div_iff₀ den]
  obtain rfl | rfl | rfl : k = -1 ∨ k = 0 ∨ k = 1 := by omega
  · have := (key (-1) (.inr rfl)).1
    rw [hk] at this ⊢; push_cast at this ⊢; nlinarith [sq_nonneg q]
  · rw [hk]; simpa using mul_nonneg (sq_nonneg q) n0
  · have := (key 1 (.inl rfl)).1
    rw [hk] at this ⊢; push_cast at this ⊢; nlinarith [sq_nonneg q]

theorem colourings (D : ℕ) (V : Finset ι) :
    ∑ c : ι → Fin (D + 1), (if ∀ b, ∃ i ∈ V, c i = b then (1 : ℝ) else 0) = (D + 1) ^ Fintype.card ι * allColours D V.card := by
  have ie : ∀ c : ι → Fin (D + 1), (if ∀ b, ∃ i ∈ V, c i = b then (1 : ℝ) else 0) =
      ∑ S : Finset (Fin (D + 1)), (-1) ^ S.card * ∏ i, if i ∈ V ∧ c i ∈ S then 0 else 1 := fun c => by
    have := congrArg (Int.cast : ℤ → ℝ) (sum_powerset_neg_one_pow_card (x := (V.image c)ᶜ))
    push_cast at this
    rw [if_congr (show (∀ b, ∃ i ∈ V, c i = b) ↔ (V.image c)ᶜ = ∅ by simp [eq_univ_iff_forall]) rfl rfl, ← this,
      show ((V.image c)ᶜ).powerset = univ.filter (fun S => S ⊆ (V.image c)ᶜ) by ext; simp, sum_filter]
    refine sum_congr rfl fun S _ => ?_
    split_ifs with h
    · rw [prod_eq_one fun i _ => if_neg fun x => mem_compl.1 (h x.2) (mem_image_of_mem c x.1), mul_one]
    · obtain ⟨b, hb, hn⟩ := not_subset.1 h
      obtain ⟨i, hi, rfl⟩ := mem_image.1 (not_not.1 (mem_compl.not.1 hn))
      rw [prod_eq_zero (f := fun i => if i ∈ V ∧ c i ∈ S then (0 : ℝ) else 1) (mem_univ i) (if_pos ⟨hi, hb⟩), mul_zero]
  have D0 : (D + 1 : ℝ) ≠ 0 := by positivity
  simp only [ie]
  rw [sum_comm]
  have cnt : ∀ S : Finset (Fin (D + 1)), ∑ c : ι → Fin (D + 1), ∏ i, (if i ∈ V ∧ c i ∈ S then (0 : ℝ) else 1) =
      (D + 1) ^ Fintype.card ι * (1 - S.card / (D + 1)) ^ V.card := fun S => by
    rw [← Fintype.prod_sum fun i (b : Fin (D + 1)) => if i ∈ V ∧ b ∈ S then (0 : ℝ) else 1,
      prod_congr rfl (g := fun i => (D + 1 : ℝ) * if i ∈ V then 1 - (S.card : ℝ) / (D + 1) else 1) fun i _ => by
        by_cases hi : i ∈ V
        · have : ∀ b, (if b ∈ S then (0 : ℝ) else 1) = 1 - if b ∈ S then 1 else 0 := fun b => by split_ifs <;> simp
          simp only [hi, true_and, if_true, this, sum_sub_distrib]; simp; field_simp
        · simp [hi]]
    rw [prod_mul_distrib, prod_const, prod_ite_mem, univ_inter, prod_const, card_univ]
  simp only [← mul_sum, cnt]
  rw [← powerset_univ, sum_powerset_apply_card fun j => (-1 : ℝ) ^ j * ((D + 1) ^ Fintype.card ι * (1 - j / (D + 1)) ^ V.card),
    allColours, mul_sum, card_univ, Fintype.card_fin]
  exact sum_congr rfl fun j _ => by rw [nsmul_eq_mul]; ring

theorem near_wrap (hw : IsDist w) {q lo W a C : ℝ} {D : ℕ} {Y : (∀ i, X i) → ℝ} (hI : ∀ ω, lo ≤ Y ω ∧ Y ω ≤ lo + W)
    (h : CongDeg id q D Y) (h2 : 2 ^ D * W < 2 * q) (ha : 2 ^ D * W - q < 2 ^ (D + 1) * a) (C0 : 0 ≤ C)
    (hC : ∀ v ≤ Fintype.card ι, (v : ℝ) - D ≤ C * allColours D v) (m : ℝ) :
    ∑ h, ∑ ω, pw w ω * (Y ω - avg w h Y ω) ^ 2 ≤ ∑ ω, pw w ω * (D * (Y ω - m) ^ 2 +
      C * (q ^ 2 / (2 ^ (D + 1) * a - (2 ^ D * W - q)) * nearEnds lo W a (Y ω))) := by
  set g : (∀ i, X i) → ℝ := Y - fun _ => m with hg
  set s : Finset ι → ℝ := fun V => ∑ ω, pw w ω * hoef w V Y ω ^ 2 with hs
  set η := ∑ ω, pw w ω * (q ^ 2 / (2 ^ (D + 1) * a - (2 ^ D * W - q)) * nearEnds lo W a (Y ω)) with hη
  have s0 : ∀ V, 0 ≤ s V := fun V => sum_nonneg fun ω _ => mul_nonneg (pw_nonneg hw ω) (sq_nonneg _)
  have each : ∀ c : ι → Fin (D + 1), ∑ V : Finset ι, (if ∀ b, ∃ i ∈ V, c i = b then (1 : ℝ) else 0) * s V ≤ η := fun c => by
    have b := Ep_mono hw (alt_sq_le hI h h2 ha c)
    rw [Ep_alt_sq hw] at b
    have e : Ep w (fun p => q ^ 2 / (2 ^ (D + 1) * a - (2 ^ D * W - q)) *
        ∑ S : Finset (Fin (D + 1)), nearEnds lo W a (Y (mix (cls c S) p.1 p.2))) = 2 ^ Fintype.card (Fin (D + 1)) * η := by
      have := fun S => Ep_mix hw (fun ω => q ^ 2 / (2 ^ (D + 1) * a - (2 ^ D * W - q)) * nearEnds lo W a (Y ω)) (cls c S)
      simp only [Ep, mul_sum] at this ⊢
      rw [sum_comm, sum_congr rfl fun S _ => this S]; simp [hη, mul_sum]
    rw [e] at b
    refine le_trans (le_of_eq (sum_congr rfl fun V _ => ?_)) (le_of_mul_le_mul_left b (by positivity))
    by_cases x : ∀ b, ∃ i ∈ V, c i = b
    · rw [if_pos x, if_pos x, one_mul]
    · rw [if_neg x, if_neg x, zero_mul]
  have avg' : ∑ V : Finset ι, allColours D V.card * s V ≤ η := by
    have := sum_le_sum (s := univ) fun c _ => each c
    rw [sum_comm] at this
    simp only [← sum_mul, colourings, sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, mul_assoc,
      ← mul_sum] at this
    push_cast at this
    exact le_of_mul_le_mul_left this (by positivity)
  have e1 : ∑ h, ∑ ω, pw w ω * (Y ω - avg w h Y ω) ^ 2 = ∑ V : Finset ι, V.card * s V := by
    rw [← order_eq hw]; exact sum_congr rfl fun h _ => by rw [condVar_eq hw, form_sq]; rfl
  have e2 := hoef_norm hw g
  have e3 : ∑ V : Finset ι, V.card * s V ≤ ∑ V : Finset ι, (D * ∑ ω, pw w ω * hoef w V g ω ^ 2 + C * (allColours D V.card * s V)) :=
    sum_le_sum fun V _ => by
      rcases Nat.eq_zero_or_pos V.card with z | z
      · have : allColours D 0 = 0 := by
          have := congrArg (Int.cast : ℤ → ℝ) (Int.alternating_sum_range_choose_of_ne (n := D + 1) (by omega))
          simpa [allColours] using this
        rw [z, this]
        have := sum_nonneg (s := univ) fun ω _ => mul_nonneg (pw_nonneg hw ω) (sq_nonneg (hoef w V g ω))
        simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero]; positivity
      · rw [hg, hoef_const hw m V z]
        nlinarith [hC V.card (card_le_univ V), s0 V]
  rw [e1]
  refine e3.trans ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, e2]
  simp only [mul_add, sum_add_distrib, mul_left_comm _ (D : ℝ), mul_left_comm _ C, ← mul_sum]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left avg' C0)

end LowerBounds.Joint.Var

namespace LowerBounds.Joint
open Var

theorem claimNearWrap : ClaimNearWrap := by
  intro ι _ _ X _ K _ M A B π q lo W a C D Y hp hI ⟨φ, h1, h2, h3⟩ hq ha C0 hC
  refine (Protocol.plain_bound hp Y (fun z => D * (Y z - π.mean Y) ^ 2 +
    C * (q ^ 2 / (2 ^ (D + 1) * a - (2 ^ D * W - q)) * nearEnds lo W a (Y z))) fun κ t w' r hw hr =>
      near_wrap hw (fun ω => hI _) ⟨fun e ω => φ e (κ, fun i => r i (ω i)), fun e ω ω' he => h1 _ _ _ fun i hi =>
        Protocol.see_cell (hr ω) (hr ω') (congrArg (r i) (he i hi)), fun e he => by simp only [h2 e he]; rfl,
        fun ω => h3 _⟩ hq ha C0 hC _).trans (le_of_eq ?_)
  simp only [Protocol.var, Protocol.mean, mul_add, sum_add_distrib, mul_sum, sum_div]
  congr 1 <;> exact sum_congr rfl fun _ _ => by ring

theorem claimStockDegreeThree : ClaimStockDegreeThree := by
  intro ι _ _ X _ K _ M A B π lo Y hT hp hI hY hm
  have := claimNearWrap π 8380417 lo (2 ^ 20 - 1) 1023 15.5 3 Y hp hI hY (by norm_num) (by norm_num) (by norm_num)
    fun v hv => by
      have hv := hv.trans hT
      interval_cases v <;> norm_num [allColours, sum_range_succ, Nat.choose]
  norm_num at this hm ⊢
  linarith

end LowerBounds.Joint
