import Sylvanite.Spec.WireGames
import Sylvanite.Proof.Math.Oracle.Split
import Sylvanite.Proof.Math.Sampler.Uniform
import Sylvanite.Proof.Math.Ring.Params
/-!
Games for liveness and correctness on byte strings, and their failure probability with a random oracle: the adversary
only chooses what the honest parties run on, and wins if some call returns an error or the outputs are wrong. The
secret key is passed as it is; its encoding is covered by the games on the Rust code.
-/
open ENNReal
namespace Sylvanite.Seeding
open Suite Bridge
variable {S : Suite} (Z : Seeding S) (W : S.Codec)

/-- The tag and the inputs are encodings. For `Consts.codec`: they have the lengths and the number
that SPEC 9.3 and 9.4 allow. -/
def Admissible (info : Bytes) (inputs : List Bytes) : Prop :=
  info ∈ Set.range W.tag ∧ inputs ∈ Set.range W.inputs

/-- ValidateKey, Blind, BlindEvaluate, Finalize, then Evaluate at each input. `true` means that
every call returned and that Finalize's outputs are those of Evaluate. -/
noncomputable def wRun (sk : S.ServerKey) (info : Bytes) (inputs : List Bytes) : Z.M Bool := do
  let some ck ← Z.wValidate W (W.pk (sk.pk, sk.π)) | pure false
  let rnd ← Comp.coin (PMF.uniformOfFintype Z.Sd)
  let (_, some (req, st)) ← Z.wBlind W ck info inputs rnd | pure false
  let some resp ← Z.wEvaluate W sk info req | pure false
  let some out ← Z.wFinalize W st resp | pure false
  let y ← forFin fun i : Fin S.P.nMain => Z.wPrf W sk.kid sk.coins.k info (inputs.getD i [])
  pure (decide (∀ i, y i = some (out i)))

variable {Z} {Bq A : Type} [Fintype A] [Nonempty A] [DecidableEq Bq] (β : Bridge Bq A Z.Q Z.R)

open Classical in
/-- KeyGen on a uniform seed, then one session on a tag and inputs chosen by `Adv`, which knows
the seed and the key and so can run other sessions itself. `true` means that nothing failed
or that the choice was not admissible. -/
noncomputable def wireHonestGame
    (Adv : Z.Sd → S.ServerKey → Comp Bq (RB Bq A) (Bytes × List Bytes)) :
    Comp Bq (RB Bq A) Bool := do
  let seed ← Comp.coin (PMF.uniformOfFintype Z.Sd)
  let some (_, sk) ← (Z.keyGen seed).subst β.read | pure false
  let (info, inputs) ← Adv seed sk
  if Admissible W info inputs then (Z.wRun W sk info inputs).subst β.read else pure true

open Classical in
/-- Blind under a key, a tag and inputs chosen by `Adv`. The key is any id and any matrices,
validated or not. `false` means that the choice was admissible and Blind returned an error. -/
noncomputable def wireBlindGame (Adv : Comp Bq (RB Bq A) (S.ClientKey × Bytes × List Bytes)) :
    Comp Bq (RB Bq A) Bool := do
  let (ck, info, inputs) ← Adv
  if Admissible W info inputs then
    let rnd ← Comp.coin (PMF.uniformOfFintype Z.Sd)
    ((·.2.isSome) <$> Z.wBlind W ck info inputs rnd).subst β.read
  else pure true

/-- The probability that a game ends in failure, with a random oracle. -/
noncomputable def failProb (G : Comp Bq (RB Bq A) Bool) : ℝ≥0∞ :=
  Pr (G.run (ro (unif (RB Bq A))) []) fun o => o.1 = false

end Sylvanite.Seeding
