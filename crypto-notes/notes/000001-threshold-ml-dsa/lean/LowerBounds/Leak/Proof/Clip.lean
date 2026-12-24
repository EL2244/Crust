import LowerBounds.Leak.Proof.Cube
import LowerBounds.Leak.Proof.Average
/-! # The clipped estimate

Half a unit below the true coefficient, each look pulls the score up by 1/2 on average if the nonce is small, and never
pulls it down. A turned sign moves the score of one attempt by a bounded amount. -/
noncomputable section
namespace LowerBounds.Leak
open Classical Finset Common
open scoped ENNReal NNReal
attribute [local irreducible] Ball
variable {ℓ τ : ℕ} {ν : PMF Poly} {St α : Type}

theorem clip_mono (K : ℝ) {x y : ℝ} (h : x ≤ y) : clip K x ≤ clip K y := max_le_max le_rfl (min_le_min le_rfl h)
theorem clip_neg {K : ℝ} (hK : 0 ≤ K) (x : ℝ) : clip K (-x) = -clip K x := by
  simp only [clip, max_def, min_def]; split_ifs <;> linarith
theorem clip_sub_le (K x y : ℝ) : clip K x - clip K y ≤ |x - y| := by
  have := le_abs_self (x - y)
  have := abs_nonneg (x - y)
  simp only [clip, max_def, min_def]; split_ifs <;> linarith
theorem clip_sub_le' {K : ℝ} (hK : 0 ≤ K) (x y : ℝ) : clip K x - clip K y ≤ 2 * K := by
  simp only [clip, max_def, min_def]; split_ifs <;> linarith
theorem clip_of_le {K x : ℝ} (h : |x| ≤ K) : clip K x = x := by
  have := abs_le.1 h
  simp only [clip, max_def, min_def]; split_ifs <;> linarith

/-- What masks the look through place `e`: a nonce coefficient and the other terms of `c s`. -/
def mask (A : Fin 256 → ℝ) (m : Fin 256 → Fin 256 → ℝ) (e : Fin 256) (c : Poly) : ℝ :=
  A e + ∑ f ∈ univ.erase e, c f * m e f
/-- The pull of the look through place `e`. -/
def pull (K : ℝ) (A : Fin 256 → ℝ) (m : Fin 256 → Fin 256 → ℝ) (e : Fin 256) (c : Poly) : ℝ :=
  if c e ≠ 0 then clip K (c e * mask A m e c + 1 / 2) else 0

variable {K S B : ℝ} {A : Fin 256 → ℝ} {m : Fin 256 → Fin 256 → ℝ}

theorem mask_flip_same (e : Fin 256) (c : Poly) : mask A m e (flip e c) = mask A m e c := by
  unfold mask; congr 1
  exact sum_congr rfl fun f hf => by rw [flip_ne (mem_erase.1 hf).1]
theorem mask_flip_ne {e f : Fin 256} (h : e ≠ f) (c : Poly) : mask A m f c - mask A m f (flip e c) = 2 * (c e * m f e) := by
  have he : e ∈ univ.erase f := by simp [h]
  have : ∑ g ∈ (univ.erase f).erase e, (flip e c g : ℝ) * m f g = ∑ g ∈ (univ.erase f).erase e, (c g : ℝ) * m f g :=
    sum_congr rfl fun g hg => by rw [flip_ne (mem_erase.1 hg).1]
  unfold mask
  rw [← add_sum_erase _ _ he, ← add_sum_erase _ (fun g => (flip e c g : ℝ) * m f g) he, this, flip_same]
  push_cast; ring
theorem abs_le_one {c : Poly} (hc : c ∈ Ball τ) (e : Fin 256) : |(c e : ℝ)| ≤ 1 := by
  rcases (mem_ball.1 hc).1 e with a | a | a <;> simp [a]

theorem pull_diff (hK : 0 ≤ K) (hm : ∀ e f, |m e f| ≤ S) {c : Poly} (hc : c ∈ Ball τ) (e : Fin 256) :
    ∑ f, pull K A m f c - ∑ f, pull K A m f (flip e c) ≤ 2 * (K + τ * S) := by
  have hS : 0 ≤ S := (abs_nonneg _).trans (hm 0 0)
  have h1 : ∀ f, pull K A m f c - pull K A m f (flip e c) ≤ (if f = e then 2 * K else 0) + (c f : ℝ) ^ 2 * (2 * S) := by
    intro f
    have h0 : 0 ≤ (c f : ℝ) ^ 2 * (2 * S) := by positivity
    simp only [pull, flip_ne_zero]
    by_cases hz : c f ≠ 0
    · rw [if_pos hz, if_pos hz]
      by_cases hf : f = e
      · rw [if_pos hf]; linarith [clip_sub_le' hK (c f * mask A m f c + 1 / 2) (flip e c f * mask A m f (flip e c) + 1 / 2)]
      · rw [if_neg hf, flip_ne hf, sq_of_ball hc, if_pos hz]
        refine (clip_sub_le _ _ _).trans ?_
        rw [add_sub_add_right_eq_sub, ← mul_sub, mask_flip_ne (Ne.symm hf), abs_mul, abs_mul, abs_mul, abs_two]
        have h2 : |(c e : ℝ)| * |m f e| ≤ 1 * S := mul_le_mul (abs_le_one hc e) (hm _ _) (abs_nonneg _) zero_le_one
        have h3 := mul_le_mul (abs_le_one hc f) (mul_le_mul_of_nonneg_left h2 zero_le_two) (by positivity) zero_le_one
        linarith
    · rw [if_neg hz, if_neg hz]; split_ifs <;> linarith
  rw [← sum_sub_distrib]
  refine (sum_le_sum fun f _ => h1 f).trans (le_of_eq ?_)
  rw [sum_add_distrib, ← sum_mul, sum_sq_of_ball hc]; simp; ring

theorem pull_mean (hB : 0 ≤ B) (hm : ∀ e f, |m e f| ≤ S) (hK : B + τ * S + 1 ≤ K) {G : Prop} (hG : G → ∀ e, |A e| ≤ B)
    {c : Poly} (hc : c ∈ Ball τ) {e : Fin 256} (he : c e ≠ 0) :
    (if G then 1 else 0) ≤ pull K A m e c + pull K A m e (flip e c) := by
  have hS : 0 ≤ S := (abs_nonneg _).trans (hm 0 0)
  have hK0 : 0 ≤ K := le_trans (by positivity) hK
  rw [pull, pull, if_pos he, if_pos ((flip_ne_zero e e c).2 he), mask_flip_same, flip_same]
  push_cast
  set x := (c e : ℝ) * mask A m e c with hx
  rw [neg_mul, ← hx]
  split_ifs with g
  · have h1 : |∑ f ∈ univ.erase e, (c f : ℝ) * m e f| ≤ τ * S := by
      rw [← sum_sq_of_ball hc, sum_mul]
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun f _ => ?_).trans
        (sum_le_sum_of_subset_of_nonneg (erase_subset e univ) fun f _ _ => by positivity))
      rw [abs_mul, abs_of_ball hc]; exact mul_le_mul_of_nonneg_left (hm _ _) (sq_nonneg _)
    have h2 : |x| ≤ 1 * (B + τ * S) := by
      rw [hx, abs_mul]
      exact mul_le_mul (abs_le_one hc e) ((abs_add_le _ _).trans (add_le_add (hG g e) h1)) (abs_nonneg _) zero_le_one
    have h3 := abs_le.1 h2
    rw [clip_of_le (abs_le.2 ⟨by linarith, by linarith⟩), clip_of_le (abs_le.2 ⟨by linarith, by linarith⟩)]
    linarith
  · have h1 := clip_neg hK0 (x - 1 / 2)
    have h2 := clip_mono K (show x - 1 / 2 ≤ x + 1 / 2 by linarith)
    rw [show -x + 1 / 2 = -(x - 1 / 2) by ring, h1]; linarith

theorem clip_step (hν : Fair ν) (hB : 0 ≤ B) (hm : ∀ e f, |m e f| ≤ S) (hK : B + τ * S + 1 ≤ K) {G : Prop}
    (hG : G → ∀ e, |A e| ≤ B) {θ : ℝ} (hθ : 0 ≤ θ) :
    mean ν (fun c => ENNReal.ofReal (Real.exp (if c ∈ Ball τ then -θ * ∑ e, pull K A m e c +
      (θ * τ / 2 * (if G then 1 else 0) - θ ^ 2 * τ * (K + τ * S) ^ 2 / 2) else 0))) ≤ 1 := by
  have hS : 0 ≤ S := (abs_nonneg _).trans (hm 0 0)
  have hK0 : 0 ≤ K := le_trans (by positivity) hK
  set κ := θ * τ / 2 * (if G then 1 else 0) - θ ^ 2 * τ * (K + τ * S) ^ 2 / 2 with hκ
  set F : Poly → ℝ := fun c => -θ * ∑ e, pull K A m e c + κ with hF
  refine (mean_le_of_Ec (τ := τ) _ (fun c => 1 * Real.exp (F c) + 0 * Real.exp (F c) + -1)
    (fun c _ => by linarith [Real.exp_pos (F c)]) (fun c hc => by rw [if_pos hc]; simp [hF])
    (fun c hc => by simp [hc])).trans ?_
  rw [← ENNReal.ofReal_one]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← Ec_avgL hν _ univ.toList]
  have : Ec ν τ (avgL univ.toList fun c => 1 * Real.exp (F c) + 0 * Real.exp (F c) + -1) ≤ Ec ν τ fun _ => 0 * 1 := by
    refine Ec_mono fun c0 h0 => ?_
    let I : Poly → Prop := fun c => c ∈ Ball τ ∧ ∀ e, (c e ≠ 0 ↔ c0 e ≠ 0)
    have hI : ∀ e c, I c → I (flip e c) := fun e c h =>
      ⟨flip_mem_ball e h.1, fun f => (flip_ne_zero e f c).trans (h.2 f)⟩
    have hc0 : I c0 := ⟨h0, fun _ => Iff.rfl⟩
    have h1 := mcdiarmid hI (f := F) (d := fun e => (c0 e : ℝ) ^ 2 * (θ * (K + τ * S))) (fun e c hc => by
      rw [sq_of_ball h0]
      by_cases he : c0 e ≠ 0
      · have := mul_le_mul_of_nonneg_left (pull_diff (A := A) hK0 hm (flip_mem_ball e hc.1) e) hθ
        rw [flip_flip] at this
        rw [if_pos he]; simp only [hF]; linarith
      · rw [if_neg he, flip_of_zero (not_not.1 (mt (hc.2 e).1 he))]; simp) univ.toList c0 hc0
    have h2 : ((univ : Finset (Fin 256)).toList.map fun e => ((c0 e : ℝ) ^ 2 * (θ * (K + τ * S))) ^ 2 / 2).sum =
        θ ^ 2 * τ * (K + τ * S) ^ 2 / 2 := by
      generalize K + τ * S = D
      rw [sum_map_toList, ← sum_sq_of_ball h0, mul_sum, sum_mul, sum_div]
      refine sum_congr rfl fun e _ => ?_
      rw [sq_of_ball h0]; split_ifs <;> ring
    have h3 : (τ : ℝ) / 2 * (if G then 1 else 0) ≤ avgL univ.toList (fun c => ∑ e, pull K A m e c) c0 := by
      rw [avgL_sum, ← sum_sq_of_ball h0, sum_div, sum_mul]
      refine sum_le_sum fun e _ => le_avgL hI (e := e) (fun c hc => ?_) (by simp) hc0
      rw [sq_of_ball h0]
      by_cases he : c0 e ≠ 0
      · rw [if_pos he]; linarith [pull_mean hB hm hK hG hc.1 ((hc.2 e).2 he)]
      · have : ¬c e ≠ 0 := mt (hc.2 e).1 he
        simp only [pull, flip_ne_zero, if_neg he, if_neg this]; simp
    have h4 := avgL_lin (-θ) 0 κ (fun c => ∑ e, pull K A m e c) (fun _ => 0) univ.toList c0
    simp only [zero_mul, add_zero] at h4
    have h5 := mul_le_mul_of_nonneg_left h3 hθ
    rw [h2, hF, h4] at h1
    have h6 := h1.trans (Real.exp_le_one_iff.2 (by rw [hκ]; linarith))
    rw [avgL_lin]; linarith
  rw [Ec_mul] at this
  linarith

theorem sum_ite_eq_countP {β : Type} (p : β → Prop) : ∀ L : List β,
    (L.map fun x => if p x then (1 : ℝ) else 0).sum = L.countP fun x => p x
  | [] => by simp
  | x :: L => by
    rw [List.map_cons, List.sum_cons, sum_ite_eq_countP p L, List.countP_cons]
    by_cases h : p x <;> simp [h, add_comm]

theorem score_anti (K : ℝ) (V : List (Poly × Vec ℓ ℤ)) (i : Fin (ℓ * 256)) {u u' : ℝ} (h : u ≤ u') :
    score K V i u' ≤ score K V i u :=
  List.sum_le_sum fun _ _ => sum_le_sum fun _ _ => clip_mono K (by linarith)

/-- The score of one attempt, half a unit beside the true value, as a sum of pulls. -/
theorem score_eq (hK : 0 ≤ K) {c : Poly} (hc : c ∈ Ball τ) (y s : Vec ℓ ℤ) (i : Fin (ℓ * 256)) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) :
    σ * ∑ e with c e ≠ 0, clip K ((scale (conj (Pi.single e (c e))) (y + scale c s) i : ℤ) - (s i - σ / 2)) =
      ∑ e, pull K (fun e => σ * coef y i.divNat (ix i.modNat + ix e))
        (fun e f => σ * coef s i.divNat (ix i.modNat + ix e - ix f)) e c := by
  rw [sum_filter, mul_sum]
  refine sum_congr rfl fun e _ => ?_
  unfold pull
  split_ifs with he
  · have h1 : (c e : ℝ) ^ 2 = 1 := by rw [sq_of_ball hc, if_pos he]
    have h2 : scale (conj (Pi.single e (c e))) (y + scale c s) i =
        c e * coef (y + scale c s) i.divNat (ix i.modNat + ix e) := by
      rw [scale_conj, sum_eq_single e] <;> simp +contextual
    rw [h2, look_eq, mask]
    push_cast
    simp only [mul_left_comm _ σ, ← mul_sum]
    generalize (∑ f ∈ univ.erase e, (c f : ℝ) * (coef s i.divNat (ix i.modNat + ix e - ix f) : ℤ)) = R
    rcases hσ with rfl | rfl
    · rw [one_mul]; congr 1; linear_combination (s i : ℝ) * h1
    · rw [neg_one_mul, ← clip_neg hK]; congr 1; linear_combination -(s i : ℝ) * h1
  · simp

theorem clip_side (hν : Fair ν) (P : Signer St α Poly) (y : α → Vec ℓ ℤ) (s : Vec ℓ ℤ) {S B : ℕ} {g : ℝ} (hg : 0 < g)
    (hs : size s ≤ S) (i : Fin (ℓ * 256)) (Q : ℕ) (st : St) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    (P.run ν Q st).toOuterMeasure {L | (∀ p ∈ L, p.2 ∈ Ball τ) ∧ (g * Q ≤ L.countP fun p => size (y p.1) ≤ B) ∧
        σ * score (B + τ * S + 1) (shown y s L) i (s i - σ / 2) ≤ 0} ≤
      ENNReal.ofReal (Real.exp (-(τ * Q * g ^ 2) / (8 * (B + 2 * τ * S + 1) ^ 2))) := by
  have hσ1 : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
  set D : ℝ := B + 2 * τ * S + 1 with hD
  have hD0 : 0 < D := by positivity
  have hD' : (B + τ * S + 1 + τ * S : ℝ) = D := by rw [hD]; ring
  have hθ : 0 ≤ g / (2 * D ^ 2) := by positivity
  rw [neg_div]
  refine tail P ν (fun p => if p.2 ∈ Ball τ then -(g / (2 * D ^ 2)) * ∑ e, pull (B + τ * S + 1)
      (fun e => σ * coef (y p.1) i.divNat (ix i.modNat + ix e))
      (fun e f => σ * coef s i.divNat (ix i.modNat + ix e - ix f)) e p.2 +
      (g / (2 * D ^ 2) * τ / 2 * (if size (y p.1) ≤ B then 1 else 0) -
        (g / (2 * D ^ 2)) ^ 2 * τ * (B + τ * S + 1 + τ * S) ^ 2 / 2) else 0) (fun st => ?_) Q st _ _ ?_
  · refine (mean_mono _ fun p _ => ?_).trans (mean_const _ 1).le
    have := clip_step (τ := τ) (K := B + τ * S + 1) (A := fun e => σ * coef (y p.1) i.divNat (ix i.modNat + ix e))
      (m := fun e f => σ * coef s i.divNat (ix i.modNat + ix e - ix f)) hν (Nat.cast_nonneg B)
      (fun e f => by rw [abs_mul, hσ1, one_mul]; exact abs_coef_real hs _ _) le_rfl (G := size (y p.1) ≤ B)
      (fun h e => by rw [abs_mul, hσ1, one_mul]; exact abs_coef_real h _ _) hθ
    convert this
  · rintro L ⟨hL, hc, h⟩ hn
    rw [List.map_congr_left fun p hp => if_pos (hL p hp), List.sum_map_add, sum_map_sub, List.sum_map_mul_left,
      List.sum_map_mul_left, hn, hD']
    have e1 := sum_ite_eq_countP (fun p : α × Poly => size (y p.1) ≤ B) L
    rw [score, shown, List.map_map, ← List.sum_map_mul_left] at h
    simp only [Function.comp] at h
    rw [List.map_congr_left fun p hp =>
      score_eq (K := B + τ * S + 1) (by positivity) (hL p hp) (y p.1) s i hσ] at h
    have h1 := mul_le_mul_of_nonneg_left h hθ
    have h2 := mul_le_mul_of_nonneg_left hc (show 0 ≤ g / (2 * D ^ 2) * τ / 2 by positivity)
    have h3 : τ * Q * g ^ 2 / (8 * D ^ 2) =
        g / (2 * D ^ 2) * τ / 2 * (g * Q) - Q * ((g / (2 * D ^ 2)) ^ 2 * τ * D ^ 2 / 2) := by field_simp; ring
    have e2 : (L.map fun p => if size (y p.1) ≤ B then (1 : ℝ) else 0).sum =
        (L.countP fun p => size (y p.1) ≤ B : ℕ) := by convert e1
    rw [h3, e2]
    linarith

theorem anyNonce : AnyNonce := by
  intro ℓ τ Q S B g St α P st ν y s hg hν hs
  have := prob_union (P.run ν Q st) {L | clipped (B + τ * S + 1) S (shown y s L) ≠ s ∧ (∀ p ∈ L, p.2 ∈ Ball τ) ∧
      g * Q ≤ L.countP fun p => size (y p.1) ≤ B} _ _ _ (Real.exp_pos _).le ?_
    (fun i => clip_side (τ := τ) hν P y s (B := B) hg hs i Q st (Or.inl rfl))
    (fun i => clip_side (τ := τ) hν P y s (B := B) hg hs i Q st (Or.inr rfl))
  · simpa using this
  rintro L - ⟨hne, hR, hc⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
  refine ⟨i, ?_⟩
  by_contra h
  simp only [Set.mem_ofPred_eq, eq_true hR, hc, true_and, not_or, not_le] at h
  apply hi
  have hb := abs_le.1 ((abs_le_size s i).trans (show (size s : ℤ) ≤ S by exact_mod_cast hs))
  have : {a ∈ (Ico (-S) S : Finset ℤ) | 0 < score (B + τ * S + 1) (shown y s L) i ((a : ℤ) + 1 / 2)} = Ico (-S : ℤ) (s i) := by
    ext a
    simp only [mem_filter, mem_Ico]
    by_cases ha : a < s i
    · have h1 : ((a : ℝ) + 1) ≤ s i := by exact_mod_cast ha
      have := score_anti (B + τ * S + 1) (shown y s L) i (show (a : ℝ) + 1 / 2 ≤ s i - 1 / 2 by linarith)
      exact ⟨fun x => ⟨x.1.1, ha⟩, fun x => ⟨⟨x.1, by omega⟩, by linarith [h.1]⟩⟩
    · have h1 : (s i : ℝ) ≤ a := by exact_mod_cast not_lt.1 ha
      have := score_anti (B + τ * S + 1) (shown y s L) i (show (s i : ℝ) - -1 / 2 ≤ a + 1 / 2 by linarith)
      exact ⟨fun x => by linarith [h.2, x.2], fun x => absurd x.2 ha⟩
  rw [clipped, this, Int.card_Ico]
  omega

end LowerBounds.Leak
