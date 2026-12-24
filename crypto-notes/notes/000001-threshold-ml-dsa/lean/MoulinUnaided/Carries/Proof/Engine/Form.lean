import Moulin.Proof.Engine.Form
import MoulinUnaided.Carries.Proof.Engine.FormAsk
import MoulinUnaided.Carries.Proof.Engine.FormCover
import MoulinUnaided.Carries.Proof.Engine.FormHop
import MoulinUnaided.Carries.Proof.Engine.FormMid
import MoulinUnaided.Carries.Proof.Engine.FormStage
noncomputable section
namespace Moulin.Engine.Hiding
open Classical Finset
open scoped ENNReal
variable {G : Setup} (D : Scene G) (j : Party G)
attribute [local irreducible] midBC midCC lastB lastC draws Scene.exchange toss ifGood formAC whole gameC coverGameC wrap
  Scene.run Common.Coin.unif

theorem tail_belowC (ht : D.t.Ok) {pad : O} {a : Draws G} {m : Field G → O} {R : Slot G → O} (h : Read D j a m R) :
    Below (tailBC D j pad a m) (tailCC D j pad a m R) := by
  unfold tailBC tailCC
  refine Below.trans (p' := (·.hinted j a R) <$> midBC D j pad (a.sec j) (.lift drawYm) >>= fun t => toss >>= lastC j a m R t) ?_
    ((mid_alikeC D j h).bind fun _ => .refl _).below
  rw [bind_map_left]
  exact Below.bind_of (ends_midBC D j h.fits _ _) fun t ht =>
    (Below.refl _).bind fun c => last_below j (h.later ht.1) ht.2 c
theorem tail_aboveC (ht : D.t.Ok) {pad : O} {a : Draws G} {m : Field G → O} {R : Slot G → O} (h : Read D j a m R) :
    Under 1 (unrest D (a.sec j)) (tailCC D j pad a m R) (tailBC D j pad a m) := by
  unfold tailBC tailCC
  refine Under.left (p' := (·.hinted j a R) <$> midBC D j pad (a.sec j) (.lift drawYm) >>= fun t => toss >>= lastC j a m R t)
    ((mid_alikeC D j h).bind fun _ => .refl _).symm.below ?_
  rw [bind_map_left]
  refine Under.bind_of (ends_midBC D j h.fits _ _) fun t ht => ?_
  refine Under.bind_mean (fun c => if Calm D (a.sec j) c then 0 else 1) (fun c => ?_) fun σ k s => ?_
  · split_ifs with hc
    · refine (last_above j (h.later ht.1) ht.2 c ?_).under
      have : t.D.phase (a.sec j) = D.phase (a.sec j) := by funext k; simp only [Scene.phase, ht.1.1]
      unfold Calm at hc ⊢
      rwa [this]
    · exact Under.one _ _
  · unfold toss unrest; rw [worth_lift (Quiet.unif _)]
theorem good_belowC (ht : D.t.Ok) (hL : D.L.Fits D.t) : Under 1 0 (formGC D j) (formCC D j) :=
  Under.bind_of (ends_true _) fun a _ => Under.bind_of (ends_fly D j 1 _) fun ⟨r, D'⟩ hr => by
    obtain rfl : D' = after D 1 r := hr
    exact under_ifGood _ _ fun keys _ => (tail_belowC (after D 1 r) j ht (read_first D j hL a r keys)).under
theorem good_aboveC (hT : Tails) (ht : D.t.Ok) (hL : D.L.Fits D.t) :
    Under 1 (long true D.s + pow2 (-139)) (formCC D j) (formGC D j) :=
  Under.bind_mean (fun a => unrest D (a.sec j)) (fun a => Under.bind_of (ends_fly D j 1 _) fun ⟨r, D'⟩ hr => by
    obtain rfl : D' = after D 1 r := hr
    exact under_ifGood _ _ fun keys _ => tail_aboveC (after D 1 r) j ht (read_first D j hL a r keys))
    (unrest_le D j hT)

theorem covers_ofC (hH : Hints) : CoversC := fun _ D j _ => by
  simp only [run_eq]
  exact ⟨(((cover_hopC D j hH).1.left (cover_oneC D j).below).right (cover_twoC D j).symm.below).wrap D,
    (((cover_hopC D j hH).2.left (cover_twoC D j).below).right (cover_oneC D j).symm.below).wrap D⟩
theorem forms_ofC (hH : Hints) (hT : Tails) : FormsC := by
  intro G D j ⟨_, ht, hL, _⟩
  simp only [run_eq]
  have ab := (form_aC D j).trans (form_bC D j)
  have hops := game_hopsC D j hH hL
  refine ⟨?_, ?_⟩
  · have h0 : Dom 1 0 (wrap D (formBC D j)) (wrap D (formGC D j)) :=
      wrap_good D j quiet_draws (·.msg D j) fun a r => tailBC r.2 j (padOf r.1.held) a (a.msg D j)
    have h1 := (ab.below.under.wrap D).trans h0
    have h2 := ((good_belowC D j ht hL).right (form_cC D j).symm.below).trans (hops.1.right (staged_zeroC D j).symm.below)
    exact (h1.trans (h2.wrap D)).mono (by simp) (by simp)
  · have h1 := (hops.2.left (staged_zeroC D j).below).right (form_cC D j).below
    have h2 : Below (formGC D j) (formBC D j) :=
      (Below.refl _).bind fun a => (Below.refl _).bind fun r => below_ifGood _ r _
    have h3 := (good_aboveC D j hT ht hL).right (h2.trans ab.symm.below)
    exact ((h1.trans h3).wrap D).mono (by simp) (by simp)
end Moulin.Engine.Hiding
