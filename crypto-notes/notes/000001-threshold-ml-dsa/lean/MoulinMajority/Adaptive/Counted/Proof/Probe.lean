import MoulinMajority.Adaptive.Counted.Proof.PlanTop
import MoulinMajority.Adaptive.Counted.Proof.ProbeCore
/-! # The certificate of the layer that removes the low part of the key -/
noncomputable section
namespace MoulinMajority.Adaptive.Code
open Common Cost MoulinMajority.Counted.Probe
variable {G : Setup} (k : Kit G)

theorem probes : Probes k := fun pre S hp => by
  have M := first_made pre hp _ rfl
  refine ⟨⟨M.code, .comp .ask (.pair (.num 0) .fst), .id, .fst⟩, ?_, fun E β π L δ f ζ κ u _ hS => ⟨fun _ _ _ => True, ?_⟩⟩
  · exact (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add Sized.out Sized.out) Sized.out) Sized.out).trans (by decide +kernel)
  have := L.large
  have H : Serves (lowPart (ontoPort (V := Nothing) E (signedAt β f ζ) 64 Empty.elim (·.elim))) (big β + 3) (f + 70) (ζ + 70) :=
    ⟨fun _ h => ⟨rfl, h⟩, fun _ => ⟨le_rfl, fun _ _ => id⟩, fun _ => ⟨le_rfl, fun _ _ => id⟩⟩
  refine ⟨fun i w e => ?_, fun y v s t _ _ ⟨e, h⟩ _ => ?_, fun _ _ _ _ _ h => (h rfl).elim, fun a w s t _ h _ => .ret ⟨h, by dsimp only; omega⟩⟩
  · exact e ▸ (sim_down (M.spec E δ _ _ _ _ S κ H (by unfold big; omega) hS i).out).mono fun _ _ _ g => ⟨g.1, 0, trivial, by have := g.2; dsimp only; omega⟩
  · cases e
    exact (sim_down (H.hashes (ev_fst' ⟨rfl, h⟩) le_rfl).out).left _ fun _ _ _ g =>
      ⟨g.1, rfl, g.2.trans (by change _ ≤ f + 2 ^ 30 + 16 * π; unfold big; omega)⟩
end MoulinMajority.Adaptive.Code
