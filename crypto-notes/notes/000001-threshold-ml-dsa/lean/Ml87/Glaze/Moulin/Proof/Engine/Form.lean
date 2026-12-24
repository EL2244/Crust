import Ml87.Glaze.Moulin.Proof.Engine.BaseDom
import Ml87.Glaze.Moulin.Proof.Engine.FormAsk
import Ml87.Glaze.Moulin.Proof.Engine.FormCover
import Ml87.Glaze.Moulin.Proof.Engine.FormHop
import Ml87.Glaze.Moulin.Proof.Engine.FormLast
import Ml87.Glaze.Moulin.Proof.Engine.FormMid
import Ml87.Glaze.Moulin.Proof.Engine.FormStage
-- A copy of `Moulin.Proof.Engine.Form`, cut to what is used here, with no constant changed.
noncomputable section
namespace Moulin.Engine.Hiding
open Classical Finset
open scoped ENNReal
variable {G : Setup} (D : Scene G) (j : Party G)
attribute [local irreducible] midB midC lastB lastC draws Scene.exchange toss ifGood formA whole game coverGame wrap
  Scene.run Common.Coin.unif

theorem tail_below (ht : D.t.Ok) {pad : O} {a : Draws G} {m : Field G → O} {R : Slot G → O} (h : Read D j a m R) :
    Below (tailB D j pad a m) (tailC D j pad a m R) := by
  unfold tailB tailC
  refine Below.trans (p' := (·.hinted j a R) <$> midB D j pad (a.sec j) (.lift drawYm) >>= fun t => toss >>= lastC j a m R t) ?_
    ((mid_alike D j h).bind fun _ => .refl _).below
  rw [bind_map_left]
  exact Below.bind_of (ends_midB D j h.fits _ _) fun t ht =>
    (Below.refl _).bind fun c => last_below j (h.later ht.1) ht.2 c
theorem tail_above (ht : D.t.Ok) {pad : O} {a : Draws G} {m : Field G → O} {R : Slot G → O} (h : Read D j a m R) :
    Under 1 (unrest D (a.sec j)) (tailC D j pad a m R) (tailB D j pad a m) := by
  unfold tailB tailC
  refine Under.left (p' := (·.hinted j a R) <$> midB D j pad (a.sec j) (.lift drawYm) >>= fun t => toss >>= lastC j a m R t)
    ((mid_alike D j h).bind fun _ => .refl _).symm.below ?_
  rw [bind_map_left]
  refine Under.bind_of (ends_midB D j h.fits _ _) fun t ht => ?_
  refine Under.bind_mean (fun c => if Calm D (a.sec j) c then 0 else 1) (fun c => ?_) fun σ k s => ?_
  · split_ifs with hc
    · refine (last_above j (h.later ht.1) ht.2 c ?_).under
      have : t.D.phase (a.sec j) = D.phase (a.sec j) := by funext k; simp only [Scene.phase, ht.1.1]
      unfold Calm at hc ⊢
      rwa [this]
    · exact Under.one _ _
  · unfold toss unrest; rw [worth_lift (Quiet.unif _)]
theorem read_first (hL : D.L.Fits D.t) (a : Draws G) (r : Got G) (keys : O × O) :
    Read (after D 1 r) j a (a.msg D j) ((after D 1 r).rest (after D 1 r).V (a.msg D j) keys) :=
  ⟨hL, by funext f; rcases f with (_ | _ | _ | _ | _ | _) | _ | _ | _ | _ | _ | _ | _ <;> rfl, keys, rfl⟩
theorem good_below (ht : D.t.Ok) (hL : D.L.Fits D.t) : Under 1 0 (formG D j) (formC D j) :=
  Under.bind_of (ends_true _) fun a _ => Under.bind_of (ends_fly D j 1 _) fun ⟨r, D'⟩ hr => by
    obtain rfl : D' = after D 1 r := hr
    exact under_ifGood _ _ fun keys _ => (tail_below (after D 1 r) j ht (read_first D j hL a r keys)).under
theorem good_above (hT : Tails) (ht : D.t.Ok) (hL : D.L.Fits D.t) :
    Under 1 (long true D.s + pow2 (-139)) (formC D j) (formG D j) :=
  Under.bind_mean (fun a => unrest D (a.sec j)) (fun a => Under.bind_of (ends_fly D j 1 _) fun ⟨r, D'⟩ hr => by
    obtain rfl : D' = after D 1 r := hr
    exact under_ifGood _ _ fun keys _ => tail_above (after D 1 r) j ht (read_first D j hL a r keys))
    (unrest_le D j hT)

theorem covers_of (hH : Hints) : Covers := fun _ D j _ => by
  simp only [run_eq]
  exact ⟨(((cover_hop D j hH).1.left (cover_one D j).below).right (cover_two D j).symm.below).wrap D,
    (((cover_hop D j hH).2.left (cover_two D j).below).right (cover_one D j).symm.below).wrap D⟩
theorem forms_of (hH : Hints) (hT : Tails) : Forms := by
  intro G D j ⟨_, ht, hL, _⟩
  simp only [run_eq]
  have ab := (form_a D j).trans (form_b D j)
  have hops := game_hops D j hH hL
  refine ⟨?_, ?_⟩
  · have h0 : Dom 1 0 (wrap D (formB D j)) (wrap D (formG D j)) :=
      wrap_good D j quiet_draws (·.msg D j) fun a r => tailB r.2 j (padOf r.1.held) a (a.msg D j)
    have h1 := (ab.below.under.wrap D).trans h0
    have h2 := ((good_below D j ht hL).right (form_c D j).symm.below).trans (hops.1.right (staged_zero D j).symm.below)
    exact (h1.trans (h2.wrap D)).mono (by simp) (by simp)
  · have h1 := (hops.2.left (staged_zero D j).below).right (form_c D j).below
    have h2 : Below (formG D j) (formB D j) :=
      (Below.refl _).bind fun a => (Below.refl _).bind fun r => below_ifGood _ r _
    have h3 := (good_above D j hT ht hL).right (h2.trans ab.symm.below)
    exact ((h1.trans h3).wrap D).mono (by simp) (by simp)
end Moulin.Engine.Hiding
