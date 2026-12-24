import DealtWrap.Witness.Cuts
/-! # Controls on the rules of the game -/
noncomputable section
namespace DealtWrap.Witness
open Classical
open Finset hiding image
open Common hiding law
open Common.Regularity (hi lo hi_of lo_of centred_of cast16 dvd_of_cast hi_lo lo_range hi_add)
open LowerBounds.Exact (law fixedHash)
open Gyre.Online (masks maskSample Short Bounds bounds scale_modq_apply InRange inRange_of_mem passOut pass cOf ctOf rest_eq
  rounded_key makeHint_eq law_bind law_sample law_pure law_map challengeOf_fixed)
open scoped BigOperators ENNReal
open Gyre.Online (flat unit abs_unit app_unit heavy mem_masks inRange_zero)

theorem min_M {n : ℤ} (h : |n| ≤ 196) : ((n : ZMod M)).valMinAbs = n := by
  have := abs_le.1 h
  rw [ZMod.valMinAbs_spec]
  refine ⟨rfl, ?_⟩
  simp only [Set.mem_Ioc, M]
  omega
theorem scale_one (v : Vec 5 ℤ) : scale one v = v := one_scale v
theorem keyFrom_eq {A : Mat} {s : Pair} (hs : Short s) {a b : Vec 5 (ZMod M)} (h : ∀ i, a i = b i + ((s.1 i : ℤ) : ZMod M)) :
    keyFrom A (image A s) a b = s := by
  have e : (fun i => (a i - b i).valMinAbs) = s.1 := funext fun i => by
    rw [h, add_sub_cancel_left]
    exact min_M ((size_le_iff_abs.1 hs.1 i).trans (by norm_num))
  unfold keyFrom
  dsimp only
  rw [e, image, add_sub_cancel_left]
  refine Prod.ext rfl (funext fun j => ?_)
  have := abs_le.1 (size_le_iff_abs.1 hs.2 j)
  exact centred_of rfl (by push_cast at this; omega) (by push_cast at this; omega)
theorem psi_apply (d : Drawn) (k s c i) : (d.view k s c).2.1 i = d.xi i + ((scale c s.1 i : ℤ) : ZMod M) := rfl

theorem dealerReads : DealerReads := by
  intro A s k d h1 h2
  refine ⟨fun o => funext fun i => ?_, keyFrom_eq ⟨h1, h2⟩ fun i => by rw [psi_apply, scale_one]⟩
  rw [psi_apply, add_sub_cancel_left]
  exact min_M ((bounds o ⟨h1, h2⟩ 0).one i)

theorem twoNames : TwoNames := by
  intro H pk A s k h1 h2
  have e : (fun r : (form.Early × Option form.Late × Option form.Late) × form.State =>
        r.1.2.1.bind fun a => r.1.2.2.map fun b => keyFrom A (image A s) a.1 b.1) <$>
      (twice k one 0).serve (keeping H pk (real (fixedHash H) A s)) ⟨[], []⟩ =
      sample masks >>= fun m => sample (draw A (maskSample A m)) >>= fun d =>
        pure (some (keyFrom A (image A s) (d.view k s one).2.1 (d.view k s 0).2.1)) := rfl
  have key (d : Drawn) : keyFrom A (image A s) (d.view k s one).2.1 (d.view k s 0).2.1 = s :=
    keyFrom_eq ⟨h1, h2⟩ fun i => by rw [psi_apply, psi_apply, scale_one, zero_scale]; simp
  rw [e]
  simp only [key, law_bind, law_sample, law_pure, PMF.bind_const]

theorem spoiledMaskForges : SpoiledMaskForges := by
  intro H a s k msg m xi u h1 h2 hm pk d e ct c v ok
  have hv : v = d.view k s c := by cases k <;> rfl
  rw [hv] at ok ⊢
  exact Gyre.Online.passOut_valid (a := a) ⟨h1, h2⟩
    (forward (k := k) (xi := xi) (u := u) ⟨h1, h2⟩ (inRange_of_mem hm) (if_pos ok)).1

theorem maskShowsDigit : MaskShowsDigit := by
  intro A s c m hm xi u j d v digit
  have hr := (inRange_of_mem hm).2 j
  have hu : (u j).val < 16 := ZMod.val_lt _
  have e : v.2.2 j + 16 * A.app (modq m.1) j = (((u j).val + 16 * m.2 j : ℤ) : Fq) := by
    change ((u j).val : Fq) - 16 * (A.app (modq m.1) j + ((-m.2 j : ℤ) : Fq)) + _ = _
    push_cast; ring
  have e' : (v.2.2 j + 16 * A.app (modq m.1) j).valMinAbs = (u j).val + 16 * m.2 j := centred_of e (by omega) (by omega)
  have e'' : digit = u j := by
    unfold digit
    rw [e']; push_cast
    rw [show (16 : ZMod 16) = 0 from rfl]; simp
  refine ⟨e'', ?_⟩
  rw [e'']
  change u j - (u j - ((d.x j).val : ZMod 16)) = _
  ring
end DealtWrap.Witness
