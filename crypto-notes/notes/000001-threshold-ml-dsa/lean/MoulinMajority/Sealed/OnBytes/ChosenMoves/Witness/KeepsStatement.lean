import MoulinMajority.Sealed.OnBytes.ChosenMoves.Witness.StoresStatement
import MoulinMajority.Sealed.OnBytes.ChosenMoves.Statement
import MoulinMajority.Sealed.OnBytes.ChosenMoves.Gate.Statement
/-! # A run on bytes that moves a key other than 0

The network of `Witness/StoresStatement` runs at a table at which the secret and the public vector t are not 0. The stored shares of both committees lie on polynomials whose value at 0 is this secret
with its Gram values, and naming the secret wins the goal on keys. The run holds whatever tag the spare table gives. The witness is one path of the game. `Handover` asks for the first five steps of the members of both committees, and a step that drops would count among them. In the proof no machine is corrupt, the KEM hides nothing, the tags and most
hashes are 0, and the streams of the resharing draw 0, so the new members all store the value at 0 itself. -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.ChosenMoves.Making
open Classical Finset Common Common.Threshold Shared.Games Moulin.Proof
open Moulin.Proof.Box (Ora)

/-- A key with the secret s is stored at one committee and handed to another, and both hold shares of s. -/
def Keeps : Prop := ∃ (G : Setup) (T : Site) (K : MoulinMajority.Kem) (g : _) (f : _) (l : List (Party G × Bid)) (key : KeyInfo) (ρ : ℕ) (rid : Dig) (s : Pair) (a a' : ℕ → Vals),
  G.Ok ∧ RealKem.Sized K ∧ Even K ∧ T.Codes G ∧ K.fail = 0 ∧ ρ ≠ key.committee ∧ (G.members key.committee).Nonempty ∧ (G.members ρ).Nonempty ∧
  s.1 ≠ 0 ∧ s.2 ≠ 0 ∧ key.t ≠ 0 ∧ InRange s ∧ Passes (G.params key.committee).row s ∧ Common.image (g (Ora.a key.rho)) s = key.t ∧
  a 0 = keyAndGram (G.params key.committee).row s ∧ a' 0 = a 0 ∧
  ∀ m, ∃ y ∈ (fixed (tableAt g f m) ((Model.static fun c => c.T - 1 : Model (onBytes K G)).play G.corrupt fun _ => sending K l)).support,
    let c := RealKem.plain (asRead y.2); let key' : KeyInfo := { key with runNo := code rid, committee := ρ }
    Budget c.log ∧ Capped c.log ∧ Stored c.log key ∧ Stored c.log key' ∧ Handover c.log key ρ rid ∧ ¬ RealKem.Twice K (wire K G) (asRead y.2) ∧ ¬ Split y.2 ∧
    (∀ i ∈ G.members key.committee, ∃ r ∈ (c.state i).2.records, r.1 = key ∧ r.2.1 = curve (G.f key.committee) a (G.point i)) ∧
    (∀ i ∈ G.members ρ, ∃ r ∈ (c.state i).2.records, r.1 = key' ∧ r.2.1 = curve (G.f ρ) a' (G.point i)) ∧
    fixed (tableAt g f m) ((RealKem.exposed (wire K G) (.key key' s) c).via (oracle (fun _ => []) fun _ => [])) = .pure True
end MoulinMajority.Sealed.OnBytes.ChosenMoves.Making
