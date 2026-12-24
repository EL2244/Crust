import Refine.Rime.Proof.Top
import Refine.Rime.Proof.Gated.Signs
import Refine.Rime.Proof.Gated.Desk
import Refine.Rime.Proof.Gated.Keys
import Refine.Rime.Proof.Gated.GameBound
import Refine.Rime.Proof.Gated.Fits
/-! # Bound sessions: all calls, and the claim -/
noncomputable section
namespace Rime.Tie.Gated
variable [Form]
open Aeneas Aeneas.Std Aeneas.Std.WP Common Rust rime
variable {φ : Fns} {ρ : Row} {κ : Caps ρ.n}
def links (O : Oracles φ κ) (p : Description (G φ κ)) : Links φ κ :=
  { Tie.links O p with locked := IsLocked O p, stamped := IsStamped, asked := IsAsked, opened := IsOpened }
theorem refines_calls [Gates] : Refines := by
  intro X φ ρ hρ κ O hX
  refine ⟨identity_key_spec hX, acknowledges hX, refused hX, fun p d hp hd => ⟨description_id_spec hX hρ hp d hd,
    fun t k label keys a e b c => ⟨?_, fun nf => ?_⟩, links O p,
    ⟨records hX hρ hp d hd, keys_start hX hρ hp d hd _ rfl, keys_reply hX _ rfl⟩, relays hX hρ hp d hd _ rfl,
    fun x g a st h => signs hX _ rfl rfl rfl rfl rfl (IsSigner.ready h) st, fun y g h => coordinates hX _ rfl (IsGroup.serves h)⟩⟩
  · have := describe_spec hρ hp t k label keys a e b c
    rwa [decide_eq_false Gates.mode, Gates.on] at this
  · have := describe_spec hρ hp t 0#u16 label keys a (by simp [nf]) b c
    rw [decide_eq_false Gates.mode, Gates.on] at this
    exact spec_mono this fun x hx => Rust.bytes_injective (by rw [hx, hd]; simp only [wire, attempts, if_neg nf])
theorem claim [Gates] : Claim :=
  have c := Play.carries_of refines_calls same
  ⟨refines_calls, same, c, Play.unique, Play.bounded_of c, Play.lifts, Play.exact_of c,
    Play.boundedNamedRnd_of c, Play.exactNamedRnd_of c, follows, clears, hashes⟩
end Rime.Tie.Gated
