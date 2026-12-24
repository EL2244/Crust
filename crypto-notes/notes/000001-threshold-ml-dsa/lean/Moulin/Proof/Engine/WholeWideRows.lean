import Moulin.Engine.Ring
import Moulin.Proof.Chain.PlantAll
import MoulinUnaided.Proof.Box.AlgRingRoot
import MoulinUnaided.Proof.Box.BasePlus
noncomputable section
namespace MoulinUnaided.Whole.Parts.Layouts.Wide
open Classical Shared.Games Common MoulinUnaided.Box
open Shared.Gauss (Key)
open Common (Layer Gains Nothing Sends onBelow)
open Common.Hop (Weigh tools lasts)
open Moulin.Proof.Chain (toOne toCore toKey toSis)
open Moulin.Proof.Chain.Wide (planted streamed Forwards)
open Quantum (Yields yields_bind)
open Moulin.Proof.Box (Ora X)
section
variable {I Q α I' Q' α' I'' Q'' α'' D : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type}
  {L : Layer I R α I' R' α'} {L' : Layer I' R' α' I'' R'' α''} {o : Q → Bool} {o' : Q' → Bool} {o'' : Q'' → Bool}
structure Flat (L : Layer I R α I' R' α') (o : Q → Bool) (o' : Q' → Bool) (c : ℕ → ℕ) (w m : ℕ) : Prop where
  profile : L.Profile o o' c
  calls : L.Steps o (Sum.elim o' fun _ => true) (fun _ => True) w
  sends : L.Steps o (onBelow (!o' ·)) (fun _ => True) m
theorem Flat.comp {c c' w m w' m'} (h : Flat L o o' c w m) (h' : Flat L' o' o'' c' w' m') :
    Flat (L.comp L') o o'' (fun k => c (c' k)) (w * max 1 (c' 1) + (m + 1) * w') (m' * (m + 1)) := by
  have := tools.steps _ _ _ _ _ _ _ _ _ _ _ _ L L' _ _ _ _ _ _ _ _ _ h'.profile h.calls h.sends h'.calls
  simp only [and_self] at this
  refine ⟨(tools.passes _ _ _ _ _ _ _ _ L _ _ _ h.profile).2.2 _ _ _ _ L' _ _ h'.profile, this,
    Moulin.Proof.Chain.Wide.sends_comp h.sends h'.sends fun x s hx => ?_⟩
  obtain ⟨f, e, wf⟩ := h'.profile x s hx
  exact e ▸ Law.calls_map.2 (Hop.Pass.weigh_silent (wf 1))
theorem Flat.of {data : L.σ → D} {c w m} (r : ∃ ans, L.Reads o o' data ans c)
    (a : L.Steps o (Sum.elim o' fun _ => true) (fun _ => True) w) (b : L.Steps o (onBelow (!o' ·)) (fun _ => True) m) :
    Flat L o o' c w m := let ⟨_, r⟩ := r; ⟨(tools.solves _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ r).1, a, b⟩
end
end MoulinUnaided.Whole.Parts.Layouts.Wide
