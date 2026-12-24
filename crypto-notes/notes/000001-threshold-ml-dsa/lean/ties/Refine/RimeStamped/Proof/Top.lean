import Refine.RimeStamped.Proof.KeysTop
import Refine.RimeStamped.Proof.Session
import Refine.RimeStamped.Proof.Batch
/-! # All calls -/
noncomputable section
namespace Rime.Mldsa87.StampedTie
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime Rime.Mldsa87.Encoding
open Common hiding fixed
variable {φ : Fns} {ρ : Row} {κ : Caps ρ.n}

/-- The relations of the proofs. -/
def links (O : Oracles φ κ) (p : Description (G φ κ)) : Links φ κ where
  run := Keygen.IsRun O p
  group := IsGroup O p
  signer := IsSigner O p
  seeded x s := key x.seed = s
  relay x t := Keygen.IsBoard O p x.run t
  offer := IsOffer
  drawn := IsDrawn
  bound := IsBound
  asked := IsAsked O
  begun := IsBegun
  listed := IsListed
  ready := IsReady O
  signing := IsSigning O
theorem refines_calls : Refines := fun φ ρ hρ κ O hX =>
  ⟨identity_key_spec hX, acknowledges hX, refused hX, verifies hX, fun p d hp hd => ⟨description_id_spec hX hρ hp d hd,
    fun t label keys a b c => ⟨describe_spec hρ hp d hd t label keys a b c, describe_spec hρ hp d hd t label keys a b c⟩,
    links O p, keys_of hX hρ hp d hd _ rfl rfl rfl rfl, Keygen.relays hX hρ hp d hd _ rfl,
    fun _ _ _ h => signs hX _ rfl rfl rfl rfl (IsSigner.ready h),
    fun _ _ h => coordinates hX _ rfl rfl rfl rfl ⟨IsGroup.keyed h, h.pk, h.set, h.expanded⟩⟩⟩
end Rime.Mldsa87.StampedTie
