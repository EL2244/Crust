import MoulinMajority.Model.Bytes.UniformLight
import MoulinMajority.Proof.LightSimulator.Top
import MoulinMajority.Proof.UniformRelay.Shape
import MoulinMajority.Proof.UniformRelay.Twin
open MoulinMajority.LightSimulator
noncomputable section
namespace MoulinMajority.UniformRelay
open Shared.Games Moulin.Proof Common
open Common (Layer)
theorem served {G : Setup} {k : Kit G} (hk : k.Ok) {I' Q' β T : Type} {R' : Q' → Type} {L : Layer Unit (Move.Reply (G := G)) Win I' R' β}
    {o' F} {data : L.σ → T} {fits} (h : Serves L o' F data fits) :
    Shape ((reducer k Win).comp L) o' (fun A => F (reduced (k := k) A))
      (fun s => ((ByteMove.storeData s.1.2.2.1, s.1.2.2.2), data s.2)) (fits ·.2) (2 ^ 40 + (2 ^ 30 + 1) * 4522) :=
  let ⟨e, r⟩ := behind twin hk h.2
  ⟨fun A i σ g s => (h.1 _ i σ g s).symm.trans (e A i σ g s), r⟩
theorem overLightSimulator : OverLightSimulator := fun G k κ hk => by
  intro C w
  obtain ⟨a, b, c⟩ := (claims G hk.1).2.2 κ
  refine ⟨fun all => ⟨?_, ?_⟩, ?_, ?_⟩
  · have := served hk (a all).1; exact this
  · have := served hk (a all).2; exact this
  · have := served hk b; exact this
  · have := served hk c; exact this
end MoulinMajority.UniformRelay
