import Flurry.Witness.Join
import Flurry.Proof.StrongRead
import Common.Tools.Verify
/-! # An honest session with a small gap gives a signature that verifies -/
noncomputable section
open Common
namespace Flurry.Wit
open Classical Finset Function Strong

theorem signs : Signs := by
  intro G H rho A ρ D s y u M r g pad msg ct hq h0 hT hS hb t pk hmu hsum c' c F v W z gap hz hg
  have hY : Yields fun α (p : P α) a => Common.fixed (V := fun _ => Out) H p = .pure a :=
    ⟨fun _ _ => rfl, fun _ _ p f a b hp hf => by rw [fx_bind, hp, PMF.pure_bind]; exact hf⟩
  rw [hY.verify (hash := call) (F := H) (fun _ => rfl)]
  set V := W + rot (ShortLived.pick ρ.R A W).val (ShortLived.column A) with hV
  have ez : z = ∑ i ∈ ct.S, rot (g i) (modq (y i).1) + scale c (∑ j ∈ D, rot (r j) (modq (s j).1)) +
      rot (ShortLived.pick ρ.R A W).val (Pi.single 0 1) :=
    congrArg (· + _) (joins G D ct.S (fun j => modq (s j).1) u r g (fun i => modq (y i).1) c M hq h0 hT hS)
  have eg : V - (A.app z - scale c (scaleUp (high t))) = gap := by
    have e1 : A.app (∑ i ∈ ct.S, rot (g i) (modq (y i).1)) =
        ∑ j ∈ ct.S, rot (g j) (image A (y j)) - ∑ j ∈ ct.S, rot (g j) (modq (y j).2) := by
      simp only [app_sum, app_rot, Common.image, Common.rot_add, sum_add_distrib, add_sub_cancel_right]
    have e2 : A.app (∑ j ∈ D, rot (r j) (modq (s j).1)) = t - ∑ j ∈ D, rot (r j) (modq (s j).2) := by
      simp only [t, app_sum, app_rot, Common.image, Common.rot_add, sum_add_distrib, add_sub_cancel_right]
    have e3 : A.app (Pi.single 0 1) = ShortLived.column A := app_one A
    rw [ez, app_add, app_add, app_scale, e1, e2, app_rot, e3, hV]
    simp only [gap, Common.scale_sub]
    abel
  have ew : w1At pk ⟨c', z, makeHint gap (A.app z - scale c (scaleUp (high t)))⟩ (H c') = highBits V := by
    rw [← eg]; exact w1At_of_close (k := pk) (o := H c') (w := V) (by rw [← eg] at hg; exact hg)
  have ep : point A ρ ct g pad = ct.mu ++ w1Encode (highBits V) := by
    rw [point, hsum, (sums G ct.S g pad).2 ρ.b hb]; rfl
  have ok : okBy H pk msg ⟨c', z, makeHint gap (A.app z - scale c (scaleUp (high t)))⟩ :=
    ⟨hz, by rw [show muBy H pk msg = ct.mu from hmu.symm]; dsimp only; rw [ew, ← ep]⟩
  rw [eq_true ok, PMF.pure_apply_self]
end Flurry.Wit
