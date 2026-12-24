import Glaze.Centred.Streams.Statement
/-! # The centred row on streams: that the streams do work -/
noncomputable section
namespace Glaze.Game.Streams
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical
variable {Γ : Setting} {P : Routine Γ.Δ Γ.R}

/-- **Both ways.** The output of each adversary has nearly the same distribution on streams and with direct draws. -/
def Alike : Prop := ∀ (Γ : Setting) (P : Routine Γ.Δ Γ.R) (N : Tapes P.draws) C (n : Numbers) Qr (α : Type) (A : Adversary (scheme N) α),
  N.Fair → (∀ x, Law.Calls Move.isOracle (A x) n.q ∧ Law.Calls (!·.isOracle) (A x) n.qM) →
  statDist ((Env.random (oracles N)).law (Prod.fst <$> (model N n Qr).play C A))
    ((world₃ Γ).env.law (Prod.fst <$> (P.draws.model n.Qa n.Qs Qr).play C (unstreamed A))) ≤ (n.q + n.qM) / 2 ^ 256
/-- **No draw is left** in a step other than Commit. -/
def Fed : Prop := ∀ (Γ : Setting) (P : Routine Γ.Δ Γ.R) (N : Tapes P.draws) i run x seed s,
  ¬ (x matches .inr (.commit .., _)) → NoDraw ((scheme N).step i run x seed s)
/-- The same steps at the seed zero. -/
abbrev known (N : Tapes P.draws) := { scheme N with coins := pure 0 }
/-- **Control.** The seed must be secret. For some setting, routine and tape, an adversary with three moves and one call of a stream tells steps at the
seed zero from direct draws. -/
def KnownSeeds : Prop := ∀ ρ ∈ rows, ∃ (Γ : Setting) (P : Routine Γ.Δ Γ.R) (N : Tapes P.draws) (A : Adversary (scheme N) Prop),
  Γ.ρ = ρ ∧ N.Fair ∧ (∀ x, Law.Calls Move.isOracle (A x) 1 ∧ Law.Calls (!·.isOracle) (A x) 3) ∧
  let move (y : Move (known N)) : Prog (Move (known N)) Move.Reply y.Reply := call y
  (Env.random (oracles N)).Pr (Prod.fst <$> (Model.static fun c => c.T - 1 : Model (known N)).play ∅ fun x => (A x).via fun
    | .oracle y => move (.oracle y) | .step i run y => move (.step i run y) | .ideal c y => move (.ideal c y) | .corrupt _ => pure none) = 1 ∧
  (world₃ Γ).env.Pr (Prod.fst <$> (Model.static fun c => c.T - 1 : Model P.draws.scheme).play ∅ (unstreamed A)) ≤ 2⁻¹ ^ 256

end Glaze.Game.Streams
