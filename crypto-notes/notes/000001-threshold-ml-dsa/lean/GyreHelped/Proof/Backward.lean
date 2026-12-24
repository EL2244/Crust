import GyreHelped.Proof.Forward
/-! # From the stock side: a nonce that signs and fits comes from an accepted draw, with the same result

The proof is Gyre's. Where Gyre derives the lift of `x` from (T2), this one uses (T1) as well (`w1_back`). -/
noncomputable section
namespace GyreHelped
open Classical
open Finset hiding image
open Common hiding law
open Common.Regularity (hi lo hi_of lo_of centred_of cast16 dvd_of_cast hi_lo lo_range hi_add)
open LowerBounds.Exact (law fixedHash)
open Gyre.Online (View Shown signature kappa cOf ctOf nonceOf lowOf passOut Short Bounds bounds scale_modq_apply
  rest_eq rounded_key xi_back sixteen makeHint_eq)
open scoped BigOperators ENNReal

variable {A : Mat} {s e : Pair} {d : Vec 6 Fq} {u : Vec 6 (ZMod 16)}

/-- **Backward.** A stock pass on `y` that signs, and an outcome that Fit rebuilds from its signature, come from the draw
`ξ` with `⌊ξ/8⌋ - 523776 - m = y` and `ξ mod 8 = l`, whose attempt gives that outcome and signature. -/
theorem backward {H mu x σ} {y l : Vec 5 ℤ} (hs : Short s) (hm : InRange e)
    (hy : ∀ i, -524287 ≤ y i ∧ y i ≤ 524288) (hl : ∀ i, 0 ≤ l i ∧ l i ≤ 7)
    (hpass : passOut H A s mu (modq y) = some σ) (hfit : fitOut H A (image A s) d σ e l u = some x) :
    ∃ xi, nonceOf xi e.1 = y ∧ lowOf xi = l ∧ tryOut H A s d mu e xi u = (x, some σ) := by
  unfold passOut at hpass
  dsimp only at hpass
  split_ifs at hpass with hc
  obtain rfl := Option.some.inj hpass
  unfold fitOut at hfit
  dsimp only at hfit
  have hb : Bounds (cOf H mu (highBits (A.app (modq y)))) s (image A s) := bounds _ hs _
  have hct : ∀ w, w = highBits (A.app (modq y)) → ctOf H mu w = ctOf H mu (highBits (A.app (modq y))) ∧
    cOf H mu w = cOf H mu (highBits (A.app (modq y))) := fun w h => h ▸ ⟨rfl, rfl⟩
  rw [show sampleInBall (H (ctOf H mu (highBits (A.app (modq y))))) = cOf H mu (highBits (A.app (modq y))) from rfl,
    rest_eq] at hfit
  split_ifs at hfit with hf
  obtain rfl := Option.some.inj hfit
  clear hpass hfit
  generalize ctOf H mu (highBits (A.app (modq y))) = ct at *
  generalize cOf H mu (highBits (A.app (modq y))) = c at *
  obtain ⟨hz, hlow, -⟩ := hc
  obtain ⟨hpsi, ok⟩ := hf
  set z := modq y + scale c (modq s.1) with hzd
  set r := A.app (modq y) - scale c (modq s.2) with hr
  have hhi : highBits r = highBits (A.app (modq y)) := funext fun k => by
    have h2 := abs_le.1 (hb.two k)
    have h3 : |lo (r k)| < 261888 - 196 := by
      have := (size_lt_iff (by norm_num)).1 hlow k
      rewrite [lowBits_form] at this
      change (lo (r k)).natAbs < _ at this
      rw [abs_lt]; omega
    change hi (r k) = hi (A.app (modq y) k)
    rw [← hi_add h3 h2.1 h2.2, hr, Pi.sub_apply, scale_modq_apply, sub_add_cancel]
  have hcz (i) : centred z i = y i + scale c s.1 i := by
    have := hy i; have := abs_le.1 (hb.one i)
    refine centred_of ?_ (by omega) (by omega)
    rw [hzd, Pi.add_apply, scale_modq_apply, Int.cast_add]; rfl
  set psi : Vec 5 Fq := modq fun i => 8 * (centred z i + e.1 i + 523776) + l i with hp
  set psi' : Vec 6 Fq := fun k => 16 * (lowBits r k - e.2 k + 261888) + ((u k).val : Fq) -
    ((highBits r k).val : Fq) with hp'
  have back (i : Fin (5 * 256)) := xi_back (p := psi i) (xi := (psi - 8 • scale c (modq s.1)) i) (s := scale c s.1 i)
    (hl i).1 (hl i).2 (abs_le.1 (hb.one i)).1 (abs_le.1 (hb.one i)).2 rfl (hpsi i).1 (hpsi i).2 (ok.2.2.2 i).1
    (ok.2.2.2 i).2 (by rw [Pi.sub_apply, Pi.smul_apply, scale_modq_apply, nsmul_eq_mul]; rfl)
  have hn : nonceOf (psi - 8 • scale c (modq s.1)) e.1 = y := funext fun i => by
    have := (back i).1; have := hcz i
    unfold nonceOf; omega
  have hx : scaled A (psi - 8 • scale c (modq s.1)) (image A e) u = psi' + 16 • scale c (modq s.2) := by
    funext k
    have := sixteen (r k)
    rw [scaled_eq, hn, hp']
    simp only [hr, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, lowBits_form, highBits_form] at this ⊢
    rw [nsmul_eq_mul]
    push_cast
    linear_combination this
  have hw : rounded d (psi' + 16 • scale c (modq s.2)) u = highBits r := funext fun k =>
    w1_back (p := psi' k) (v := r k) (hm.2 k).1 (hm.2 k).2 (abs_le.1 (hb.two k)).1 (abs_le.1 (hb.two k)).2
      (by simp only [hp', lowBits_form, highBits_form])
      (by rw [Pi.add_apply, Pi.smul_apply, scale_modq_apply, nsmul_eq_mul]; rfl) (ok.2.1 k).1 (ok.2.1 k).2
      (ok.1 k).1 (ok.1 k).2
  have hz' : (fun i => (((psi i).val / 8 : ℕ) : Fq) - 523776 - e.1 i) = z := funext fun i => by
    rw [(back i).2.2, Int.cast_add, add_sub_cancel_right]; exact congrFun (modq_centred z) i
  refine ⟨psi - 8 • scale c (modq s.1), hn, funext fun i => (back i).2.1, ?_⟩
  obtain ⟨c1, c2⟩ := hct _ hhi
  simp only [tryOut, viewOf, hx, hw, c1, c2, sub_add_cancel, add_sub_cancel_right]
  rw [if_pos ok, signature]
  dsimp only
  rw [hz', rounded_key, rest_eq, makeHint_eq]
end GyreHelped
