import MoulinUnaided.Carries.Proof.Engine.RedrawVeil
import MoulinUnaided.Carries.Proof.Shared.RedrawKeep
import MoulinUnaided.Carries.Proof.Shared.RedrawKeepCore
import MoulinUnaided.Carries.Proof.Shared.RedrawPair
import MoulinUnaided.Proof.Shared.RedrawTop
open _root_.Common Moulin.Base Moulin.Engine
noncomputable section
namespace MoulinUnaided.Engine.Shared.Redraw
open Classical Finset Moulin.Engine.Redraw
open scoped ENNReal
variable {G : Setup} {F : Face G} {α : Type} {ρ : Rules G} {S : Moulin.Engine.Task G → Crs G} {π : Moulin.Engine.Task G → Trapdoor G} {i : ℕ} {u u' : Secrets}
  {H : Bytes → Out} {U : Upper F} {base : U.σ → Tossed G} {coins : U.σ → Tossed G → U.σ}
  {takes : Moulin.Engine.Task G → U.σ → Prop}
theorem hidesC (C : Ctx ρ H U base coins takes) {event : α → U.σ → Prop} (he : ∀ f w c, event f (coins w c) ↔ event f w) :
    Hides prior (stepC ρ S π i · H U) (fun f y => if event f y.2 ∧ i ∈ y.1.passed then 1 else 0) (InvC ρ S π i · U base)
      (Stop i U takes) (i ∈ ·.1.passed) (anew ρ S i U) (landC ρ S π i H U) (Redraw.Sim ρ i · · U base coins)
      (fun u u' y => Lost ρ i u u' y.1) (Won ρ i · · U) where
  keep _ _ _ _ h := inv_stepC C h
  zero _ _ h := if_neg fun k => h k.2
  stay _ _ _ _ h := stay_stepC C h
  real _ _ _ h := real_stepC C h
  box _ _ _ h := box_stepC C h
  stops _ _ _ _ _ _ _ hs := stop_iff C hs
  pair _ _ _ _ _ _ _ h h' hs := pair_stepC C h h' hs
  lost _ _ _ _ _ _ := lost_stepC
  none _ _ _ _ h hl hs := by_contra fun hn => not_lostC h.1 (agreed_of_anewC h.1 C.ok hs hn) hl
  gate _ _ _ _ _ h h' hs := gate_stepC C h h' hs
  won _ _ _ h hw := ⟨not_lostC h.1 hw.2, fun _ => ⟨fun ⟨_, _, _, _, hn, _⟩ => hn hw.1, fun _ => won_stepC h.1 hw⟩⟩
  pay _ _ f y y' hs := by obtain ⟨c, e, -⟩ := hs.2; simp only [e, he, hs.1.passed]
theorem earns_eq_valC (φ : Payoff U α) (b : Bool) (A : Att F α) : ∀ w y, earnsC H U ρ S (modeC ρ S π i u b) φ A w y =
    Redraw.val (stepC ρ S π i u H U b) (fun f y => φ f y.1 y.2) A (w, y) := by
  induction A with
  | ret f => intro w y; exact earns_retC ..
  | coin n k ih => intro w y; rw [earns_coinC]; exact Moulin.Base.mean_congr _ fun j _ => ih j w y
  | ask x k ih => intro w y; rw [earns_askC, Redraw.val, stepC, Moulin.Base.mean_map]; exact Moulin.Base.mean_congr _ fun r _ => ih _ _ _
theorem redrawsC (hI : IsolatesC) : RedrawsC := by
  intro G F α ν H ρ 𝒜 U event hS i
  have veiled (b : Bool) (s : Crs ν.N) (hs : s.Rings) : distM H (solveC ν ρ 𝒜 U event i b s (stagedC 3)) true =
      mean prior fun u => distM H (solveC ν ρ 𝒜 U event i b s (veilC u)) true := by
    obtain ⟨σ, pre, h, g, -, -, e⟩ := hI G F α ν H ρ 𝒜 U event hS i b s hs
    simp only [e]
    rw [Moulin.Base.mean_comm]
    refine Moulin.Base.mean_congr _ fun y _ => ?_
    cases y with
    | none => simp only [Option.elim_none, Moulin.Base.mean_const]
    | some y => simp only [Option.elim_some]; exact worth_veilC y.1 y.2.1 h y.2.2 g
  obtain ⟨-, hG, hρ, base, coins, takes, hU, he⟩ := hS
  unfold wonC
  rw [PrM_bind, PrM_bind, lawM_string]
  refine congrArg _ (Moulin.Base.mean_congr _ fun s hs => ?_)
  rw [veiled _ s (rings_string hs), veiled _ s (rings_string hs)]
  simp only [solve_eqC, onPlantC]
  rw [Moulin.Base.mean_comm, Moulin.Base.mean_comm prior]
  refine Moulin.Base.mean_congr _ fun r hr => ?_
  rw [Moulin.Base.mean_comm, Moulin.Base.mean_comm prior]
  refine Moulin.Base.mean_congr _ fun π _ => ?_
  simp only [earns_eq_valC]
  refine Redraw.swap (hidesC ⟨hG, hρ, hU⟩ he) _ (fun u => ⟨.empty hρ, ?_, fun d g h => nomatch h⟩) (fun h => nomatch h)
    fun u u' => ⟨⟨rfl, rfl, rfl, rfl, fun c a h => nomatch h⟩, _, (hU.set _ []).2.2.1.symm, rfl⟩
  exact congrArg _ (hU.init r hr)
end MoulinUnaided.Engine.Shared.Redraw
