import Refine.GlazeLevers.Proof.Early.Steps
/-! # The steps up to Score compute their texts -/
namespace Refine.GlazeLevers.Sign
open GlazeLasting.Sign (env response_spec)

theorem Early.claim : Early.Claim := fun w =>
  { block := fun msg G => block_spec G msg
    toss := toss_spec
    wipe := fun b G t h => wipe_spec w G b t h
    hedged := fun step b c msg u h G hc lc hm hu => hedged_spec w h G step b c msg u hc hm hu lc
    response := fun label c y h s hc ly hy => response_eq ▸ response_spec (env w h s) label c hc y ⟨ly, hy⟩
    steps := fun msg u h G hm hu => ⟨commit_runs w h G msg u hm hu, reveal_runs w h G msg u hm hu, score_runs w h G msg u hm hu⟩ }

end Refine.GlazeLevers.Sign
