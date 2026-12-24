import Block.Engine.Proof.RedrawPair
import Block.Engine.Proof.RedrawVeil
open Common Moulin.Base
noncomputable section
namespace MoulinBlock.Engine
export Moulin (Base.mean_congr)
export Moulin.Engine (PrM_bind Redraw.Hides)
end MoulinBlock.Engine
namespace MoulinBlock.Engine.Redraw
open Classical Finset
open scoped ENNReal
variable {G : Setup} {F : Face G} {α : Type} {ρ : Rules G} {s : Crs G} {π : Trapdoor G} {i : ℕ} {u u' : Secrets}
  {H : Bytes → Out} {U : Upper F} {base : U.σ → Tossed G} {coins : U.σ → Tossed G → U.σ}
  {takes : Task G → U.σ → Prop}
theorem hides (C : Ctx ρ H U base coins takes) {event : α → U.σ → Prop} (he : ∀ f w c, event f (coins w c) ↔ event f w) :
    Hides prior (step ρ s π i · H U) (fun f y => if event f y.2 ∧ i ∈ y.1.passed then 1 else 0) (Inv ρ s π i · U base)
      (Stop i U takes) (i ∈ ·.1.passed) (anew ρ s i U) (land ρ s π i H U) (Sim ρ i · · U base coins)
      (fun u u' y => Lost ρ i u u' y.1) (Won ρ i · · U) where
  keep _ _ _ _ h := inv_step C h
  zero _ _ h := if_neg fun k => h k.2
  stay _ _ _ _ h := stay_step C h
  real _ _ _ h := real_step C h
  box _ _ _ h := box_step C h
  stops _ _ _ _ _ _ _ hs := stop_iff C hs
  pair _ _ _ _ _ _ _ h h' hs := pair_step C h h' hs
  lost _ _ _ _ _ _ := lost_step
  none _ _ _ _ h hl hs := by_contra fun hn => not_lost h (agreed_of_anew C h hs hn) hl
  gate _ _ _ _ _ h h' hs := gate_step C h h' hs
  won _ _ _ h hw := ⟨not_lost h hw.2, fun _ => ⟨fun ⟨_, _, _, _, hn, _⟩ => hn hw.1, fun _ => won_step h hw⟩⟩
  pay _ _ f y y' hs := by obtain ⟨c, e, -⟩ := hs.2; simp only [e, he, hs.1.passed]
theorem earns_eq_val (φ : Payoff U α) (b : Bool) (A : Att F α) : ∀ w y, earns H U ρ s (mode ρ s π i u b) φ A w y =
    val (step ρ s π i u H U b) (fun f y => φ f y.1 y.2) A (w, y) := by
  induction A with
  | ret f => intro w y; exact earns_ret ..
  | coin n k ih => intro w y; rw [earns_coin]; exact Base.mean_congr _ fun j _ => ih j w y
  | ask x k ih => intro w y; rw [earns_ask, val, step, Base.mean_map]; exact Base.mean_congr _ fun r _ => ih _ _ _
theorem redraws (hI : Isolates) : Redraws := by
  intro G F α H ρ 𝒜 U event hS i
  have veiled (b : Bool) (s : Crs G) (hs : s.Rings) : distM H (solve ρ 𝒜 U event i b s (staged 3)) true =
      mean prior fun u => distM H (solve ρ 𝒜 U event i b s (veil u)) true := by
    obtain ⟨σ, pre, h, g, -, -, e⟩ := hI G F α H ρ 𝒜 U event hS i b s hs
    simp only [e]
    rw [Base.mean_comm]
    refine Base.mean_congr _ fun y _ => ?_
    cases y with
    | none => simp only [Option.elim_none, Base.mean_const]
    | some y => simp only [Option.elim_some]; exact worth_veil y.1 y.2.1 h y.2.2 g
  obtain ⟨hG, hρ, base, coins, takes, hU, he⟩ := hS
  unfold won
  rw [PrM_bind, PrM_bind, lawM_string]
  refine congrArg _ (Base.mean_congr _ fun s hs => ?_)
  rw [veiled _ s (rings_string hs), veiled _ s (rings_string hs)]
  simp only [solve_eq, onPlant]
  rw [Base.mean_comm, Base.mean_comm prior]
  refine Base.mean_congr _ fun r hr => ?_
  rw [Base.mean_comm, Base.mean_comm prior]
  refine Base.mean_congr _ fun π _ => ?_
  simp only [earns_eq_val]
  refine swap (hides ⟨hG, hρ, hU⟩ he) _ (fun u => ⟨.empty hρ, ?_, fun d g h => nomatch h⟩) (fun h => nomatch h)
    fun u u' => ⟨⟨rfl, rfl, rfl, rfl, fun c a h => nomatch h⟩, _, (hU.set _ []).2.2.1.symm, rfl⟩
  exact congrArg _ (hU.init r hr)
end MoulinBlock.Engine.Redraw
