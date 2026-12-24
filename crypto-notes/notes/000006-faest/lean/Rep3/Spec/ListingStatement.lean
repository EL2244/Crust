import Rep3.Spec.PresignListing
/-!
# The listings for presigning are valid

This is the claim of `app:mpc-listing` for presigning with three parties and threshold 2. The listing is in `PresignListing.lean`, and the
three gadgets with masks are in `Sboxes.lean`, `KeccakCircuit.lean` and `TwoLayers.lean`. A gadget is chosen freely for each layer of
S-boxes, and once for all of `H₅`. The products may be cut into layers in any way that keeps the masked ones in order, with checks anywhere.
`KeyGenListing.lean` treats key generation. The propositions here are proved in `Rep3/Circuit/Presign.lean`.

**Differences from the paper.**
* The paper describes its listings and does not print them. These follow the description and, where it is silent, mostly the
  implementation. Their agreement with it rests only on reading and on counting products.
* The constraints take about 6 400 products in `K` (6 600 without Even-Mansour). The circuit that `tab:circuit` counts packs them into
  about 5 200 (5 300); it has no masks, and is not proved correct here.
* `Listing.Valid` takes an operand as one linear instruction, allows private openings anywhere and compares concatenated outputs.
* `Shamir/Spec` has the listings for larger committees. There are none for import, resharing or direct signing. `Schedules.lean` counts
  the traffic of the products; that of a whole run is not proved.

**Nothing is proved about the Rust code.** It uses other bases, inputs weighted key shares, and shares an S-box between two blocks only if
it can under every key of the level. It also sends the masked products of two paired layers with `f₀` before `f₆`. Listed in that order they
would fail (L1). They share one round, so this only permutes the bits of its messages and pads, but that argument is informal.
Three steps of the code have no counterpart: the rounds in which the parties compare hashes of the challenges before an opening, the
session identifier made from exchanged nonces, and one empty message. Weighted key shares are a layout in `Layouts.lean`, with no listing.
-/
namespace Faest.Rep3

/-- Quantify over the four sets with `λ = 128`, all tables, all hashes whose `H₅` is SHAKE128, all public keys (valid or not), batches and
options, and all plans with the right number of layers. -/
def ForAllPresigners (Q : ∀ {set : ParamSet} {T : Tables set.params} {sk : Bool}, Presigner (faest set T sk) → Prop) : Prop :=
  ∀ (set : ParamSet) (T : Tables set.params) (sk : Bool), set.params.lam = 128 → ∀ P : Presigner (faest set T sk),
    IsShake P.H → (∀ ivpre, ((P.plan ivpre).map Stretch.depth).sum = forestDepth set) → Q P

def PresignListingValid : Prop := ForAllPresigners fun P => P.sched.Sound → P.listing.Valid (presignProgram _ P.H P.pk P.batch)

/-- The products before the key check is opened, which with O2 are all of them, can be done in the rounds that the circuit gives them, and
these are at most `P.rounds`. -/
def PresignRounds : Prop := ForAllPresigners fun P => ∀ ivpre,
  let N := ((P.circuit ivpre).run 0 0).2
  N.rounds ≤ P.rounds ivpre ∧ Arranges N (byRound N)

/-- For EM-128f that bound is 550 without masks, and 121 with 31 pairs of layers and all else masked. -/
def PrintedRounds : Prop := ∀ T sk H pk b sched ivpre,
  let P plan masked : Presigner (faest .em128f T sk) := ⟨H, pk, b, fun _ => plan, masked, sched⟩
  let slow : List Stretch := .replicate 130 .direct
  let fast : List Stretch := [.masked (.replicate 31 true ++ .replicate 68 false)]
  (∀ plan ∈ [slow, fast], (plan.map Stretch.depth).sum = forestDepth .em128f) ∧
    (P slow false).rounds ivpre = 550 ∧ (P fast true).rounds ivpre = 121

end Faest.Rep3
