import Refine.RimeOpen.Statement
import Refine.RimeOpen.Proof.KeysTop
import Refine.RimeOpen.Proof.Joins
import Refine.RimeOpen.Proof.Fair
import Refine.RimeOpen.Proof.GameBound
import Refine.RimeOpen.Proof.GameJudged
import Rime.OpenForm.Proof.Solvers
import Refine.RimeOpen.Proof.GameNumbers
import Rime.OpenForm.Proof.Numbers
/-! # All calls of a party of the open form, and key generation -/
noncomputable section
namespace Rime.Tie.OpenTie
attribute [local instance] plainForm
theorem refines_calls : Refines := by
  intro X φ ℓ hℓ κ O hX
  exact ⟨refused hX, fun p d hp hd => ⟨description_id_spec hX hℓ hp d hd,
    fun t label keys a b c => ⟨describe_open hℓ hp d hd t label keys a b c, describe_open hℓ hp d hd t label keys a b c⟩, joins O p, links O p,
    linksOf O, (keys_relays hX hℓ hp d hd).1, (keys_relays hX hℓ hp d hd).2,
    fun _ _ _ h => signs hX (IsSigner.ready h) _ rfl rfl rfl rfl,
    fun _ _ h => ⟨_, judges hX ⟨IsGroup.keyed h, h.pk, h.set, h.expanded⟩⟩⟩⟩
theorem identifies : Code.Identifies := fun _ _ _ _ hX => ⟨fun s gid fresh c hl hc => by
  have := sign_as hX "ack" s c gid fresh hc (by decide)
  rwa [← bytes_fixed gid.val hl] at this, identity_key_spec hX⟩
theorem claim : Claim := have c := Code.carries_of refines_calls identifies
  ⟨refines_calls, fairness, identifies, c, Code.unique, Code.points_of, Code.lifts, Outer.claims.2.2.2, Code.bounded_of c Outer.claims,
    Code.numbers_of c Outer.numbers, Outer.figures, Code.judged refines_calls, Outer.solvers⟩
end Rime.Tie.OpenTie
