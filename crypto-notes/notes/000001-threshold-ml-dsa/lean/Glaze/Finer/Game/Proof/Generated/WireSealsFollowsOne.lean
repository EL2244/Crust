import Glaze.Finer.Game.Proof.Generated.WireSealsFollowsDefs
import Glaze.Finer.Game.Proof.Generated.WireSealsSane
import Glaze.Finer.Game.Proof.Generated.WireServiceKem
-- A copy of `Glaze.Game.Proof.Generated.WireSealsFollowsOne` for cells of 11 bits and more signers.
/-! # The desk follows step 1 -/
noncomputable section
namespace Glaze.Game.Generated.Seal.Follow
open Common hiding Vec
open Common.KeyOnly hiding Only
open Common.Threshold Function Classical JointTest
open Finset hiding image
open Gyre.Links (Primitives closed Nil)
open Plant.Order WireService
open scoped ENNReal
variable {Γ : Setting} {π : Suite Γ.ρ} {R₀ : ℕ} (C : Finset (Party Γ.ρ)) {test : Pair → Prop} (n : Numbers) (Qr : ℕ) (z : Stock π R₀)
  (i : Party Γ.ρ) (run : ℕ) {α : Type}
namespace One
theorem sent_eq (y : Link Γ R₀) (h : y.2.1 ∉ C) : (z.listed C True y.2.2 (z.link y).1).getD (z.link y).2 = got C z y.2.2 (π.toBytes (z.link y).1) := by
  rw [got, π.back]
  rcases e : z.listed C True y.2.2 (z.link y).1 with _ | K
  · exact absurd rfl (of_unlisted C e y h rfl)
  · rfl
/-- The keys that went to honest parties. -/
def fill (l : Party Γ.ρ) (e : Bytes × Shared32) : Bytes × Shared32 := (e.1, if l ∉ C ∧ l ≠ i then got C z l e.1 else e.2)
theorem links (hi : i ∉ C) {k : ℕ} (hk : k < R₀) (keys : Party Γ.ρ → π.sig.PK × π.kem.EK) :
    (each _ fun l => if l = i then pure ([], 0) else if h : l ∉ C ∧ k < R₀ then
      let y := z.link (⟨_, h.2⟩, i, l); pure (π.toBytes y.1, (z.listed C True l y.1).getD y.2) else
        Prod.map π.toBytes id <$> closed (π.kem.encaps (keys l).2) : On₆ Γ _) =
    (fun v l => fill C z i l (v l)) <$> (each _ fun l => if l = i then pure ([], 0) else if h : l ∉ C ∧ k < R₀ then
      pure (π.toBytes (z.link (⟨_, h.2⟩, i, l)).1, 0) else Prod.map π.toBytes id <$> closed (π.kem.encaps (keys l).2) : OnChan Γ _).via (tr C z) := by
  rw [via_each, ← each_map]
  refine congrArg _ (funext fun l => ?_)
  by_cases e : l = i
  · simp [e, fill]
  · by_cases c : l ∈ C
    · simp only [e, c, if_false, not_true, false_and, dite_false, via_map, via_closed, Functor.map_map, fill]
    · simp only [e, c, hk, if_false, not_false_eq_true, and_self, dite_true, via_pure, map_pure, fill, ne_eq, if_true]
      exact congrArg (fun x => pure (_, x)) (sent_eq C z (⟨k, hk⟩, i, l) hi)
end One
open One
theorem stepOne : StepOne := fun Γ π R₀ C test n Qr z st g b d i run x T ⟨c, a, e⟩ s _ adm h => by
  subst e
  have hi := adm.1
  have hk : d.count i < R₀ := (s.count i).trans_lt (by exact Keeping.admits_starts (h := adm) ..)
  simp only [wiredOn, working, h.keys, h.count i hi]
  split_ifs
  · rw [links C z i hi hk, via_bind, bind_map_left]
    refine Sim.both _ fun e T _ => ?_
    rw [via_bind, acting_via, inner, step_keygen, step_keygen]
    simp only [serve_seq, serve_sample, bind_map_left, map_bind, bind_assoc, ora₅, serve_call, below, hosted_hash, below_closing, hosted_closing, pure_bind,
      finishing, ended, Functor.map_map, via_pure]
    refine Sim.both _ fun x T _ => Sim.both _ fun dg T _ => ?_
    rw [map_eq_pure_bind]
    refine Sim.both _ fun σ T _ => Sim.pure ⟨rfl, .inr ?_⟩
    refine h.step (run := run) ?_ (fun run' ne => ?_) hi rfl rfl rfl h.live h.coins (signed_cons h.signed _) (fun p ne => update_of_ne ne ..)
      (fun _ _ _ _ _ _ _ _ _ => rfl) fun r hr y hy => ?_
    · show update d.game.state i _ = update d.game.state i _
      rw [h.state i hi]; rfl
    · exact ⟨congrArg Prod.fst (update_of_ne ne ..), update_of_ne ne ..⟩
    · have hr' : some r = some ({ trail := [], own := { digest := dg, tag := ((e · |>.1), 0) } } : Run Γ.ρ) :=
        hr.symm.trans (by simp only [out, update_self]; rfl)
      have hy' : some y = some ({ digest := dg, tag := ((e · |>.1), 0) }, (e · |>.2)) := hy.symm.trans (update_self ..)
      cases hr'; cases hy'
      simp only [out, update_self]
      exact ⟨fun l hl => by simp [One.fill, hl], fun l hl ne => by simp [One.fill, hl, ne], fun _ => rfl, fun x => absurd rfl x, fun x => by cases x⟩
  · refine Sim.pure ⟨rfl, .inr ?_⟩
    rw [update_eq_self]
    exact ⟨h.state, h.count, rfl, rfl, h.live, h.coins, h.signed, fun j hj r x hx y hy =>
      let w := h.wires j hj r x hx y hy; ⟨w.mixed, w.sent, w.sealed, w.got, w.kept⟩⟩

end Glaze.Game.Generated.Seal.Follow
