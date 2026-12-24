import NistP.Small.Aeneas.Params.Hex
/-! # The parameters, as curve.rs has them -/
namespace NistP.Small.Aeneas
open _root_.Aeneas _root_.Aeneas.Std WP fastp Result

theorem PARAMETERS_spec : curve.PARAMETERS ⦃ a => a.val.map (fun r => r.val.map (num ·.val)) = [params384, params521].map fun q => [q.p, q.n, q.b, q.gx, q.gy] ⦄ :=
  Param.parameters_spec

end NistP.Small.Aeneas
