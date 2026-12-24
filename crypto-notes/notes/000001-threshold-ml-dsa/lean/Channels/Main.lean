import Channels.Proof.Joins
/-! The top theorems on the handshake of peer links. -/
namespace Channels

theorem authenticates : Authentication := authentication
theorem fewQueries : FewQueries := few_queries
theorem agrees : Agreement := agreement
theorem keepsSecret : Secrecy := secrecy
theorem oneCall : OneCall := one_call
theorem idealDraws : Draws := draws
theorem oneDraw : OneDraw := one_draw
theorem drawnAuthentication : DrawnAuthentication := drawn_authentication
theorem drawnAgreement : DrawnAgreement := drawn_agreement
theorem drawnSecrecy : DrawnSecrecy := drawn_secrecy
theorem twoPartsSuffice : TwoParts := two_parts
theorem compositeSecret : CompositeSecret := composite_secret
theorem compositeSpread : CompositeSpread := composite_spread
theorem compositeFailure : CompositeFailure := composite_failure
theorem compositePasses : CompositePasses := composite_passes
theorem overComposite : OverComposite := over_composite
theorem gameRunsSteps : GameRunsSteps := game_runs_steps
theorem honestRun : Completes := completes
theorem onStandards : OnStandards := on_standards
theorem honestRunOnStandards : CompletesOnStandards := completes_on_standards

end Channels
