import MoulinUnaided.Proof.Shared.LaxPlan
import MoulinUnaided.Proof.Shared.LaxRedrawKeep
import MoulinUnaided.Proof.Shared.LaxRedrawPair
import MoulinUnaided.Proof.Shared.RedrawTop
open _root_.Common Moulin.Base Moulin.Engine
noncomputable section
namespace MoulinUnaided.Engine.Shared.Redraw.Lax
open Classical Finset Moulin.Engine.Redraw
open scoped ENNReal
variable {G : Setup} {F : Face G} {α β : Type} {ρ : Rules G} {S : Moulin.Engine.Task G → Crs G} {π : Moulin.Engine.Task G → Trapdoor G} {i : ℕ}
  {u u' : Secrets} {H : Bytes → Out} {U : Upper F} {clean : U.σ → U.σ} {takes : Moulin.Engine.Task G → U.σ → Prop}
theorem Sim.rinse {r r' : β × World G × U.σ} (h : Sim ρ i u u' U clean r.2 r'.2) :
    Sim ρ i u u' U clean (Lax.rinse clean r).2 (Lax.rinse clean r').2 := ⟨h.1, congrArg clean h.2⟩
theorem of_washed {b : Bool} {x : Move F} {y : World G × U.σ} {P : World G → Prop}
    (h : ∀ r ∈ (step ρ S π i u H U b x y).support, P r.2.1) : ∀ r ∈ (washed ρ S π i u H U clean b x y).support, P r.2.1 := by
  intro r hr
  obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  exact h z hz
theorem hides (C : Ctx ρ H U clean takes) {event : α → U.σ → Prop} (he : ∀ f w, event f (clean w) ↔ event f w) :
    Hides prior (washed ρ S π i · H U clean) (fun f y => if event f y.2 ∧ i ∈ y.1.passed then 1 else 0)
      (fun u y => Reach ρ S (mode (F := F) ρ S π i u false) y.1) (Stop i U takes) (i ∈ ·.1.passed) (anew ρ S i U)
      (landed ρ S π i H U clean) (Sim ρ i · · U clean) (fun u u' y => Lost ρ i u u' y.1) (Won ρ i · · U) where
  keep _ _ _ _ h := of_washed (reach_step h)
  zero _ _ h := if_neg fun k => h k.2
  stay _ _ _ _ h hd hs := of_washed (P := (i ∉ ·.passed)) (stay_step C h hd hs)
  real _ _ _ h hs := congrArg (PMF.map _) (real_step C h hs)
  box _ _ _ h := box_step C h
  stops _ _ _ _ _ _ _ hs := stop_iff C hs
  pair _ _ _ _ _ _ _ h h' hs hx := .map ((pair_step C h h' hs hx).mono fun _ _ _ _ t => t.imp (fun t => ⟨t.1, t.2.rinse⟩) id)
  lost _ _ _ _ _ _ hl := of_washed (lost_step hl)
  none _ _ _ _ h hl hs := by_contra fun hn => not_lost h (agreed_of_anew h C.ok hs hn) hl
  gate _ _ _ _ _ h h' hs hx := (gate_step C h h' hs hx).imp id fun k hn =>
    .map ((k hn).mono fun _ _ _ _ t => ⟨t.1, t.2.1.rinse, t.2.2⟩)
  won u u' _ h hw := ⟨not_lost h hw.2, fun _ => ⟨fun ⟨_, _, _, _, hn, _⟩ => hn hw.1, fun _ =>
    of_washed (P := fun w => i ∈ w.passed ∧ Agreed ρ i u u' w) (won_step h hw)⟩⟩
  pay _ _ f y y' hs := by simp only [← he f y.2, ← he f y'.2, show clean y'.2 = clean y.2 from hs.2, hs.1.passed]
theorem redraws (hI : Lax.Isolates) : Lax.Redraws := by
  intro G F α ν H ρ 𝒜 U event hS i
  have veiled (b : Bool) (s : Crs ν.N) (hs : s.Rings) : distM H (solve ν ρ 𝒜 U event i b s (staged 3)) true =
      mean prior fun u => distM H (solve ν ρ 𝒜 U event i b s (veil u)) true := by
    obtain ⟨σ, pre, h, g, -, -, e⟩ := hI G F α ν H ρ 𝒜 U event hS i b s hs
    simp only [e]
    rw [Moulin.Base.mean_comm]
    refine Moulin.Base.mean_congr _ fun y _ => ?_
    cases y with
    | none => simp only [Option.elim_none, Moulin.Base.mean_const]
    | some y => simp only [Option.elim_some]; exact worth_veil y.1 y.2.1 h y.2.2 g
  obtain ⟨-, hG, hρ, clean, takes, hU, he, hc⟩ := hS
  have C : Ctx ρ H U clean takes := ⟨hG, hρ, hU, hc⟩
  unfold won
  rw [PrM_bind, PrM_bind, lawM_string]
  refine congrArg _ (Moulin.Base.mean_congr _ fun s hs => ?_)
  rw [veiled _ s (rings_string hs), veiled _ s (rings_string hs)]
  simp only [solve_eq, onPlant]
  rw [Moulin.Base.mean_comm, Moulin.Base.mean_comm prior]
  refine Moulin.Base.mean_congr _ fun r hr => ?_
  rw [Moulin.Base.mean_comm, Moulin.Base.mean_comm prior]
  refine Moulin.Base.mean_congr _ fun π _ => ?_
  simp only [earns_eq_val]
  have one (b : Bool) (u : Secrets) := val_washed (S := ν.str (s.withTrapdoor π)) (π := ν.keys π) (i := i) (u := u) C b
    (g := fun f y => if event f y.2 ∧ i ∈ y.1.passed then 1 else 0) (fun f w z => by simp only [he])
    (𝒜 r.1 (s.withTrapdoor π)) .empty r.2 (.empty hρ)
  simp only [one]
  exact Redraw.swap (hides C he) _ (fun u => .empty hρ) (fun h => nomatch h)
    fun u u' => ⟨⟨rfl, rfl, rfl, rfl, fun c a h => nomatch h⟩, rfl⟩
end MoulinUnaided.Engine.Shared.Redraw.Lax
