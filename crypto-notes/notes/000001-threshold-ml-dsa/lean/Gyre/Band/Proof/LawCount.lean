import Gyre.Band.Proof.LawForward
/-! # From the stock side, the count of draws, and the validity of signatures -/
noncomputable section
namespace Gyre.Band
open Classical
open Finset hiding image
open Common hiding law
open Common.Regularity (hi lo hi_of lo_of centred_of cast16 dvd_of_cast hi_lo lo_range hi_add parts)
open Gyre.Online (offset View Short pass cOf ctOf kappa viewOf lowOf passOut Bounds bounds Facts scaled rounded offset_range lift_eq
  scale_modq_apply law_bind law_sample law_pure law_map law_draw challengeOf_fixed)
open LowerBounds.Exact (law fixedHash)
open scoped BigOperators ENNReal

variable {A : Mat} {s : Pair} {d : Vec 6 Fq} {u : Vec 6 (ZMod 16)} {m : Masks}
/-- If the rebuilt value `p` keeps its margin, the rounding reads the stock high part from the lift of `p + 16 s`. -/
theorem w1_back {d x p v : Fq} {u : ZMod 16} {s : ℤ} (s0 : -196 ≤ s) (s1 : s ≤ 196) (hv : |lo v| < 261888 - 196)
    (hp : p = 16 * ((lo v : Fq) + 261880) + (u.val : Fq) - ((hi v).val : Fq)) (hx : x = p + 16 * s)
    (l : offset d + 16 * 196 ≤ p.val) (h : (p.val : ℤ) < offset d + q - 16 * 196) :
    u - ((Online.lift d x : ℤ) : ZMod 16) = hi v := by
  obtain ⟨l0, l1⟩ := abs_lt.1 hv
  generalize hi v = w at *
  generalize lo v = L at *
  have hu : u.val < 16 := ZMod.val_lt u
  have hw : w.val < 16 := ZMod.val_lt w
  have hP : p = ((16 * (L + 261880) + u.val - w.val : ℤ) : Fq) := by rw [hp]; push_cast; rfl
  have hval : (p.val : ℤ) = 16 * (L + 261880) + u.val - w.val := val_of_int hP (by omega) (by omega)
  rw [lift_eq (m := 16 * (L + 261880 + s) + u.val - w.val) (by rw [hx, hP]; push_cast; ring) (by omega)
    (by omega), Int.cast_sub, Int.cast_add, Int.cast_mul, show ((16 : ℤ) : ZMod 16) = 0 from rfl,
    Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  ring

theorem backward {H mu x σ} {y l : Vec 5 ℤ} (hs : Short s)
    (hy : ∀ i, -524287 ≤ y i ∧ y i ≤ 524288) (hl : ∀ i, 0 ≤ l i ∧ l i ≤ 7)
    (hpass : passOut H A s mu (modq y) = some σ) (hfit : fitOut H A (image A s) d σ m l u = some x) :
    ∃ xi, Online.nonceOf xi 0 = y ∧ lowOf xi = l ∧ tryOut H A s d mu m xi u = (x, some σ) := by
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
    Online.rest_eq] at hfit
  split_ifs at hfit with hf
  obtain rfl := Option.some.inj hfit
  clear hpass hfit
  generalize ctOf H mu (highBits (A.app (modq y))) = ct at *
  generalize cOf H mu (highBits (A.app (modq y))) = c at *
  obtain ⟨hz, hlow, -⟩ := hc
  obtain ⟨hpsi, acc⟩ := hf
  set z := modq y + scale c (modq s.1) with hzd
  set r := A.app (modq y) - scale c (modq s.2) with hr
  have h3 (k) : |lo (r k)| < 261888 - 196 := by
    have := (size_lt_iff (by norm_num)).1 hlow k
    rw [lowBits_form] at this
    change (lo (r k)).natAbs < _ at this
    rw [abs_lt]; omega
  have hhi : highBits r = highBits (A.app (modq y)) := funext fun k => by
    have h2 := abs_le.1 (hb.two k)
    change hi (r k) = hi (A.app (modq y) k)
    rw [← hi_add (h3 k) h2.1 h2.2, hr, Pi.sub_apply, scale_modq_apply, sub_add_cancel]
  have hcz (i) : centred z i = y i + scale c s.1 i := by
    have := hy i; have := abs_le.1 (hb.one i)
    refine centred_of ?_ (by omega) (by omega)
    rw [hzd, Pi.add_apply, scale_modq_apply, Int.cast_add]; rfl
  set psi : Vec 5 Fq := modq fun i => 8 * (centred z i + 523776) + l i with hp
  set psi' : Vec 6 Fq := fun k => 16 * ((lowBits r k : ℤ) + 261880) + ((u k).val : Fq) -
    ((highBits r k).val : Fq) with hp'
  obtain ⟨acc', ok⟩ := (shown_cases (image A s) c d (highBits r, psi, psi') m).resolve_left acc
  have back (i : Fin (5 * 256)) := Online.xi_back (p := psi i) (xi := (psi - 8 • scale c (modq s.1)) i) (s := scale c s.1 i)
    (hl i).1 (hl i).2 (abs_le.1 (hb.one i)).1 (abs_le.1 (hb.one i)).2 rfl (hpsi i).1 (hpsi i).2
    (by have := (ok.1 i).1; dsimp only at this; omega)
    (by have := (ok.1 i).2; simp only [q, Nat.cast_ofNat] at this ⊢; omega)
    (by rw [Pi.sub_apply, Pi.smul_apply, scale_modq_apply, nsmul_eq_mul]; rfl)
  have hn : Online.nonceOf (psi - 8 • scale c (modq s.1)) 0 = y := funext fun i => by
    have := (back i).1; have := hcz i
    simp only [Online.nonceOf, Pi.zero_apply]; omega
  have hx : scaled A (psi - 8 • scale c (modq s.1)) 0 u = psi' + 16 • scale c (modq s.2) := by
    funext k
    have := Online.sixteen (r k)
    rw [scaled_zero, hn, hp']
    simp only [hr, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, lowBits_form, highBits_form] at this ⊢
    rw [nsmul_eq_mul]
    push_cast
    linear_combination this
  have hw : rounded d (psi' + 16 • scale c (modq s.2)) u = highBits r := funext fun k => by
    obtain ⟨b, hb'⟩ := Option.ne_none_iff_exists'.1 (ok.2.1 k)
    rewrite [highBits_form]
    exact w1_back (p := psi' k) (v := r k) (abs_le.1 (hb.two k)).1 (abs_le.1 (hb.two k)).2 (h3 k)
      (by simp only [hp', lowBits_form, highBits_form])
      (by rw [Pi.add_apply, Pi.smul_apply, scale_modq_apply, nsmul_eq_mul]; rfl) (verdict_some.1 hb').1.1
      (verdict_some.1 hb').1.2.1
  have hz' : (fun i => (((psi i).val / 8 : ℕ) : Fq) - 523776 - ((0 : Vec 5 ℤ) i : ℤ)) = z := funext fun i => by
    rw [(back i).2.2, Pi.zero_apply, Int.cast_zero, sub_zero]; exact congrFun (modq_centred z) i
  refine ⟨psi - 8 • scale c (modq s.1), hn, funext fun i => (back i).2.1, ?_⟩
  obtain ⟨e1, e2⟩ := hct _ hhi
  simp only [tryOut, viewOf, hx, hw, e1, e2, sub_add_cancel, add_sub_cancel_right]
  rw [signature_eq A ct acc', Online.signature]
  dsimp only
  rw [hz', Online.rounded_key, Online.rest_eq, Online.makeHint_eq]

open Gyre.Online (fromBox mean_boxInt fromBox_injective fromBox_range exists_fromBox parts_injective cards mean_unif_scale
  pass_eq pr_eq_law muOf passOut_valid)
/-- The count for fixed masks and `u`. -/
theorem count {H mu x σ} (hs : Short s) :
    mean (unif (Vec 5 Fq)) (fun xi => ind (tryOut H A s d mu m xi u = (x, some σ))) = .ofReal kappa *
      mean (boxInt 5 (-524287) 1048575) fun y => mean (boxInt 5 0 7) fun l =>
        ind (passOut H A s mu (modq y) = some σ ∧ fitOut H A (image A s) d σ m l u = some x) := by
  simp only [mean_boxInt]
  refine Eq.trans ?_ (congrArg _ (mean_unif_prod fun p : Vec 5 (Fin (1048575 + 1)) × Vec 5 (Fin (7 + 1)) =>
    ind (passOut H A s mu (modq (fromBox (-524287) p.1)) = some σ ∧
      fitOut H A (image A s) d σ m (fromBox 0 p.2) u = some x)))
  refine mean_unif_scale (g := fun p : Vec 5 (Fin (1048575 + 1)) × Vec 5 (Fin (7 + 1)) =>
      (fromBox (-524287) p.1, fromBox 0 p.2)) (j := fun xi => (Online.nonceOf xi 0, lowOf xi))
    ((fromBox_injective _ _).prodMap (fromBox_injective _ _)) (parts_injective _) ENNReal.ofReal_ne_top cards ?_ ?_
  · intro xi h
    obtain ⟨h1, h2⟩ := forward hs h
    obtain ⟨v, hv⟩ := exists_fromBox (lo' := -524287) (w := 1048575) (y := Online.nonceOf xi 0) fun i => by
      have hx : (xi i).val < 8380417 := ZMod.val_lt _
      simp only [Online.nonceOf, Pi.zero_apply]; omega
    obtain ⟨v', hv'⟩ := exists_fromBox (lo' := 0) (w := 7) (y := lowOf xi) fun i => by unfold lowOf; omega
    exact ⟨(v, v'), by rw [hv, hv'], by rw [hv, hv']; exact ⟨h1, h2⟩⟩
  · rintro ⟨v, v'⟩ ⟨h1, h2⟩
    dsimp only at h1 h2 ⊢
    obtain ⟨xi, e1, e2, e3⟩ := backward (d := d) hs (fun i => by have := fromBox_range (-524287) v i; omega)
      (fun i => by have := fromBox_range 0 v' i; omega) h1 h2
    exact ⟨xi, by rw [e1, e2], e3⟩

theorem oneMass : OneMass := by
  intro H A s d mu x σ hs
  rw [← mean_ind_eq, ← mean_ind_eq (pass ..), ← mean_ind_eq (law (fit ..)), law_attempt, pass_eq, law_fit]
  simp only [mean_bind, mean_pure]
  rw [← mean_mul, ← mean_mul]
  refine mean_congr _ fun m _ => ?_
  rw [mean_comm, mean_comm (boxInt 5 0 7), ← mean_mul, ← mean_mul]
  refine mean_congr _ fun u _ => ?_
  rw [count hs, ← mean_mul_const]
  simp only [ind_and, mean_mul]

theorem oneLaw : OneLaw := by
  intro H A s d mu x σ h1 h2
  have hk : 0 ≤ kappa := by unfold kappa; positivity
  rw [pr_eq_law, pr_eq_law, ← mean_ind_true, ← mean_ind_true, law_map, mean_map, mean_ind_eq, oneMass H A s d mu x σ ⟨h1, h2⟩,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hk]
  simp only [law_bind, law_pure, mean_bind, mean_pure, ind_and, mean_mul, mean_mul_const, mean_ind_eq]
  rfl

theorem signs : Signs := by
  intro H a s d m h1 h2
  dsimp only
  rw [pr_eq_law, ← mean_ind_true, show digest (fixedHash H) (PK.of a (image a.2 s)) m =
    pure (muOf H (.of a (image a.2 s)) m) from rfl, pure_bind, law_bind, law_attempt]
  simp only [mean_bind, mean_pure]
  rw [mean_congr _ (g' := fun _ => 1) fun mk _ => ?_, mean_const, ENNReal.toReal_one]
  rw [mean_congr _ (g' := fun _ => 1) fun xi _ => ?_, mean_const]
  rw [mean_congr _ (g' := fun _ => 1) fun u _ => ?_, mean_const]
  rcases e : tryOut H a.2 s d (muOf H (.of a (image a.2 s)) m) mk xi u with ⟨x, _ | σ⟩
  · rw [Option.elim_none, law_pure, mean_pure, ind_true]
  · rw [Option.elim_some, passOut_valid ⟨h1, h2⟩ (forward ⟨h1, h2⟩ e).1, law_pure, mean_pure, ind_true]
end Gyre.Band
