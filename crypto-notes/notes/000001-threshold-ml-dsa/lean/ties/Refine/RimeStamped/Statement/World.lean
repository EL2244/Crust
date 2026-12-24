import Refine.RimeStamped.Statement.Outer
import Refine.Rime87.Statement.Calls
/-! # The stamped form's steps at fixed functions

The stamped form (suite 10) signs in one round after the message. Its model is Rime/Mldsa87/Model/StampedSigning.lean, with
the bytes of Rime/Mldsa87/Proof/HashBytes/Spec.lean. As in Refine/Rime87/Statement/World, this file evaluates the model's
programs at fixed functions and streams. The functions, the streams, the laws on outside calls, the reasons of refusals and
the encodings that do not read the form are those of Refine/Rime87. -/
noncomputable section
namespace Rime.Mldsa87.StampedTie
open Classical Common Rime.Mldsa87.Encoding
export Rime.Tie (Fns Caps value key seed dig Room)
export MaskedForm.Tie (spotBytes xof first Why why Res Refuses Gives Matches After Each entry Stops Stuck certBytes confirmedBytes listOf
  flagBytes responseBytes answerBytes polys sigBytes tests)

/-- The nine rows. The model caps a message at most bytes. The code has no cap, so it is 2^64 here, which no slice reaches. -/
def served : List Row := Num.table.map fun e => { e.row with most := 2 ^ 64 }
/-- A row of the masked form with the same sizes, by which the streams and the laws are named. -/
abbrev rowOf (ρ : Row) : MaskedForm.Row := ⟨ρ.t, ρ.n, ρ.dist, ρ.K, ρ.V, ρ.hidden, ρ.lnMZ, ρ.nom, ρ.lam, ρ.off, ρ.nb⟩
def pre : String := "rime/stamped-87/"
variable (φ : Fns) {ρ : Row} (κ : Caps ρ.n) {α δ : Type}
abbrev G := Model.setting ρ (φ.world87 κ)
abbrev T := Model.signer ρ (φ.world87 κ)
abbrev wire : Wire (G φ κ) := ⟨10, pre, B.bytes, B.bytes, B.bytes, none⟩
abbrev coding : Whole.Coding (T φ κ) := Joined.code (wire φ κ)
abbrev Oracles := MaskedForm.Tie.Oracles φ (ρ := rowOf ρ) κ
variable {κ} in
abbrev Computes [X : rime.Ext] (O : Oracles φ κ) := MaskedForm.Tie.Computes (X := X) φ (ρ := rowOf ρ) O
variable {φ κ} (O : Oracles φ κ)
/-- What the model's code reads at a point of its oracles. -/
def oracle : (z : Ora (T φ κ)) → z.Ans
  | .a rho => O.matrix rho
  | z => (coding φ κ).reading (O.shake256 ((coding φ κ).code z)) z
/-- The hash at a point of key generation, and at a point of a session. -/
abbrev hk (x : Point (G φ κ)) : x.Ans := oracle O (.h x)
abbrev hs (x : Stamped.Point ρ (φ.world87 κ)) : Streamed.Ans x := oracle O (.s x)
/-- A step of key generation or recovery on the fresh bytes v. -/
def run (v : δ) (y : Y (T φ κ) α) : Option α := value (oracle O) v y.run
/-- A step of a signer that holds a, on the link s and the fresh bytes v, where the caps of the world allow every step. -/
def step (g : Group (G φ κ)) (a : Held (G φ κ)) (v : δ) (x : Stamped.Req ρ (φ.world87 κ)) (s : Stamped.Link ρ (φ.world87 κ)) :=
  value (oracle O) v (((T φ κ).step g a.toShare ⟨true, true, fun _ => true⟩ x s).via (a.answer (T := T φ κ)))
def Names (p : Description (G φ κ)) : Prop := p.name.length < 256 ∧ Function.Injective p.keys
def Lists (p : Description (G φ κ)) (i : Party (G φ κ)) (seed : Key) : Prop :=
  φ.made (hk O (.identity seed)) ∧ p.keys i = φ.pub (hk O (.identity seed))
end Rime.Mldsa87.StampedTie
