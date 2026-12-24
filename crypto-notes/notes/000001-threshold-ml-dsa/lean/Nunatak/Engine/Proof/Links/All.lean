import Nunatak.Engine.Proof.Links.Replay
import Nunatak.Engine.Proof.Links.Pads
/-! # The steps on links, joined -/
noncomputable section
namespace Nunatak.Engine.Links
open Common

theorem linksAgree : LinksAgree := by
  intro _ H E F M Fpr c a s named keys κ hκ pc α p f hf
  refine Eq.trans (congrArg _ (funext fun Θ => ?_)) (padHop H E F M Fpr c a s named keys κ hκ pc α p f hf)
  exact (replayHop H E F M Fpr c a s named keys κ hκ pc Θ α p f hf).trans
    (digestHop H E F M Fpr c a s named keys κ pc Θ α p f hf)
end Nunatak.Engine.Links
