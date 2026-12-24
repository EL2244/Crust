import Moulin.Proof.Lift
import Moulin.Proof.CoverAlgebra
import Common.Tools.Ring
import Common.Tools.Norm
/-! # The coordinator's signature verifies -/
noncomputable section
namespace Moulin.Correct
open Common Finset

theorem q_zero : (8380417 : Fq) = 0 := by exact_mod_cast ZMod.natCast_self q
theorem val_of_int {x : Fq} {m : ℤ} (hx : x = (m : Fq)) (h0 : 0 ≤ m) (h1 : m < 8380417) : (x.val : ℤ) = m := by
  rw [hx, ZMod.val_intCast]; exact Int.emod_eq_of_lt h0 h1

/-- If `r` lies within 523,775 of `523,776 w`, the hint that marks a wrong high part brings UseHint back to `w`. -/
theorem useHint_back {r : Fq} {w : ZMod 16} {e : ℤ} {h : Bool} (hr : r = 523776 * (w.val : Fq) + e)
    (e0 : -523776 < e) (e1 : e < 523776) (hh : h = true ↔ useHint false r ≠ w) : useHint h r = w := by
  cases h with
  | false => by_contra c; simpa using hh.2 c
  | true =>
    have ne := hh.1 rfl
    have hw : w.val < 16 := ZMod.val_lt w
    have hv : (r.val : ℤ) = 523776 * w.val + e ∨ (r.val : ℤ) = 523776 * w.val + e + 8380417 := by
      by_cases c : 0 ≤ 523776 * (w.val : ℤ) + e
      · exact .inl (val_of_int (by push_cast; exact hr) c (by omega))
      · refine .inr (val_of_int ?_ (by omega) (by omega))
        push_cast; rw [q_zero, add_zero]; exact hr
    have hlt : (r.val : ℤ) < 8380417 := by exact_mod_cast ZMod.val_lt r
    have cast : ∀ j : ℤ, (j : ZMod 16) = w ↔ j % 16 = w.val := fun j => by
      rw [← ZMod.val_injective 16 |>.eq_iff, ← Int.natCast_inj, ZMod.val_intCast]; rfl
    have plus : ∀ j : ℤ, (j : ZMod 16) + 1 = ((j + 1 : ℤ) : ZMod 16) := by intro j; push_cast; rfl
    have minus : ∀ j : ℤ, (j : ZMod 16) - 1 = ((j - 1 : ℤ) : ZMod 16) := by intro j; push_cast; rfl
    (rewrite [useHint_fun] at ne ⊢; beta_reduce at ne ⊢; rewrite [decompose_fun] at ne ⊢; beta_reduce at ne ⊢; unfold modpm at ne ⊢)
    simp only [plus, minus, q, if_true, Bool.false_eq_true, if_false, ne_eq, cast, Nat.cast_ofNat] at ne ⊢
    split_ifs at ne ⊢ <;> rw [cast] <;> simp only at * <;> omega

/-- `t = 2^d t₁ + t₀`. -/
theorem power2Round (t : Vec 6 Fq) : scaleUp (high t) = t - modq (low t) := by
  funext i
  have hlt : (t i).val < 8380417 := ZMod.val_lt (t i)
  have e : (((high t i).val : ℤ)) * 2 ^ 13 = (t i).val - low t i := by
    simp only [high_form, low_form, modpm, Fin.val_ofNat]; split_ifs <;> omega
  have := congrArg (Int.cast : ℤ → Fq) e
  simpa only [scaleUp, modq, Pi.sub_apply, Int.cast_mul, Int.cast_sub, Int.cast_natCast, Int.cast_pow, Int.cast_ofNat,
    ZMod.natCast_zmod_val] using this

theorem hintsFor_iff (pk c z w₁ k) : hintsFor pk c z w₁ k = true ↔ useHint false (recomputed pk c z k) ≠ w₁ k := by
  rw [hintsFor, highBits_form]; exact @decide_eq_true_iff _ _

/-- The form on one coefficient. -/
theorem verifies' (H : Bytes → Out) (pk msg w₁ z) (hz : size (centred z) < 524288 - 196)
    (hw : ∀ k, ∃ e : ℤ, |e| < 523776 ∧ recomputed pk (challenge H pk msg w₁) z k = 523776 * (w₁ k).val + e)
    (hh : weight (signature H pk msg w₁ z).h ≤ 55) : Accepted H pk msg (signature H pk msg w₁ z) := by
  have back : (fun i => useHint ((signature H pk msg w₁ z).h i) (recomputed pk (challenge H pk msg w₁) z i)) = w₁ := by
    funext k
    obtain ⟨e, he, hr⟩ := hw k
    have sh : (signature H pk msg w₁ z).h = hintsFor pk (challenge H pk msg w₁) z w₁ := by simp only [signature]
    rw [sh]
    exact useHint_back hr (abs_lt.1 he).1 (abs_lt.1 he).2 (hintsFor_iff pk _ z w₁ k)
  change PMF.pure ((size (centred z) < 524288 - 196 ∧ commitHash H pk msg w₁ = take 48 (H (mu H pk msg ++ w1Encode
    fun i => useHint ((signature H pk msg w₁ z).h i) (recomputed pk (challenge H pk msg w₁) z i)))) ∧
      weight (signature H pk msg w₁ z).h ≤ 55) = _
  rw [back]
  exact congrArg PMF.pure (eq_true ⟨⟨hz, rfl⟩, hh⟩)

theorem verifies : Verifies := fun H pk msg w₁ z hz hw hh => by
  refine verifies' H pk msg w₁ z hz (fun k => ⟨centred (recomputed pk (challenge H pk msg w₁) z -
    fun k => (523776 * (w₁ k).val : Fq)) k, ?_, ?_⟩) hh
  · exact_mod_cast (abs_le_size _ k).trans_lt (Int.ofNat_lt.2 hw)
  · simp [centred]

section
variable {Rows : Type} [Fintype Rows] {κ : Rows → Type} [∀ ρ, Fintype (κ ρ)] {ι : Type} [Fintype ι] (S : ι → Shares κ)
theorem masked_sum (c : (ρ : Rows) → Claim (κ ρ)) : ∑ i, (S i).masked c = (∑ i, S i).masked c :=
  (map_sum (AddMonoidHom.mk' (fun x : Shares κ => x.masked c) (Cover.masked_add c)) S univ).symm
omit [Fintype Rows] [∀ ρ, Fintype (κ ρ)] in
theorem cover_sum (sum : F) : ∑ i, (S i).cover sum = (∑ i, S i).cover sum :=
  (map_sum (AddMonoidHom.mk' (fun x : Shares κ => x.cover sum) (Cover.shares_cover_add sum)) S univ).symm
end

theorem honest : Honest := by
  intro H a s msg ι _ y k n piece o o' Rows _ κ _ m K S claims hι hn hk hp hS hc t pk w₁ c z
  have hsum : K.2.1 + ∑ i, (S i).masked claims = 0 := by
    simp only [masked_sum, hS, Cover.masked_total, hc, mul_zero, sum_const_zero, zero_sub, add_neg_cancel]
  have hz : z = ∑ i, (y i).1 + o + scale c (modq s.1) := by
    simp only [z, response]
    rw [sum_add_distrib, cover_sum, hS, Cover.cover_total, hsum, Cover.cover_zero, add_zero,
      reduces ι _ (hι.trans (by norm_num)), sum_add_distrib, ← scale_sum, hk]
    abel
  refine ⟨hz, fun h1 h2 h3 => verifies' H pk msg w₁ z h1 (fun j => ?_) h3⟩
  let W : ι ⊕ Fin n → Vec 6 Fq := Sum.elim (fun i => a.2.app (y i).1 + (y i).2) piece
  obtain ⟨d, hd, e⟩ := buckets (ι ⊕ Fin n) W j
  have hw : bucket (∑ i, phase (W i)) = w₁ := by
    simp only [w₁, committed, W, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]; rw [unpacks ι _ hι]
  let gap := ∑ i, (y i).2 + o' + scale c (modq s.2) - scale c (modq (low t))
  have hr : recomputed pk c z = ∑ i, W i - gap := by
    have ht : scale c t = scale c (a.2.app (modq s.1)) + scale c (modq s.2) := scale_add ..
    simp only [recomputed, pk, PK.of, power2Round, W, gap, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, hp,
      scale_sub, ht, sum_add_distrib]
    rw [hz, app_add, app_add, app_sum, app_scale]
    generalize scale c (modq (low t)) = x1, scale c (a.2.app (modq s.1)) = x2, scale c (modq s.2) = x3, a.2.app o = x4,
      ∑ i, a.2.app (y i).1 = x5, ∑ i, (y i).2 = x6
    abel
  have hg : |centred gap j| ≤ 228350 := (abs_le_size _ j).trans (by exact_mod_cast h2)
  refine ⟨d - centred gap j, ?_, ?_⟩
  · have : (Fintype.card (ι ⊕ Fin n) : ℤ) ≤ 131 := by
      rw [Fintype.card_sum, Fintype.card_fin]; exact_mod_cast (by omega : Fintype.card ι + n ≤ 131)
    rw [abs_le] at hd hg; rw [abs_lt]; omega
  · rw [hw] at e
    change recomputed pk c z j = _
    rw [hr, Pi.sub_apply, e]; simp only [centred, Int.cast_sub, ZMod.coe_valMinAbs]; ring

theorem nonce : Nonce := fun g Λ hP n ι _ X X₀ e x hx => by
  choose y h1 h2 using fun j => lifts g Λ hP (Option ι) (fun i => i.elim (X₀ j) (X · j)) (fun i => i.elim 0 (e · j)) (x j)
    (by rw [Fintype.sum_option, add_comm]; exact hx j)
  refine ⟨y, funext fun j => ?_, fun j => ?_⟩
  · have := h1 j
    rw [Fintype.sum_option, add_comm] at this
    simpa only [Pi.add_apply, Finset.sum_apply, liftVec, modq, Pi.zero_apply, Option.elim] using this
  · have := h2 j
    simpa only [Fintype.sum_option, Fintype.card_option, Option.elim, Int.cast_zero, zero_add, Nat.cast_add, Nat.cast_one]
      using this
end Moulin.Correct
