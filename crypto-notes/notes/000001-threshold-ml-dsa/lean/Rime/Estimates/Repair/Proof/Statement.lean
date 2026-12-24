import Rime.Estimates.Proof.Statement
import Rime.Estimates.Repair.Proof.Recorded.Spec
import Rime.Estimates.Repair.Proof.Statement.Rows
/-! # Suites 7 and 11: the bounds in the inner game, on typed oracles

Bound holds for each program with gains v that makes at most N moves (calls that are no oracle calls). Counted puts in
the gains of a program with q oracle calls. Quantum puts in those of an adversary with q quantum calls in d layers and
h classical calls. The only chances of programs on the right sides are advantages in the named problems and the term
slip, and no claim here bounds them. Each run of key generation by the party h adds one term to a sum. The claims hold
at all caps on repairs, and records count for a party, whichever of its devices made them. That the rows cover every
term is read, and not proved. -/
open Rime.Estimates.Repair.Recorded
noncomputable section
namespace Rime.Estimates.Repair.Bound
open Rime.Estimates.Bound
variable [Caps]
open Classical Finset Shared.Games Common Rime.Estimates.Repair.Keygen
export Rime.Estimates.Bound (EachFlags)
variable (p : Route)
/-- The three wins, and the win on the challenge hash, are at most the terms at the gains v. The last term pays for a
released input whose challenge hash is 48 zero bytes. -/
def UnderFlags {ρ : Row} {W : World ρ.n} (C' : PieceSet (Masked.setting ρ W)) (ld : Fin ρ.n) (x : Choice)
    (A : Attacker (Masked.signer ρ W)) (v : Gains) (N : ℕ) : Prop :=
  (∀ c, (game _ c).chance A ≤ termsFlags p C' x c ld A v N) ∧ (Recorded.game _ Released).chance A ≤
    termsFlags p C' x .released ld A v N + max 0 (v.search 1 ((16 * ρ.K + 12) * (N + 2)) (1 / 2 ^ 384))
/-- The bound for any gains that the program meets. -/
def Bound : Prop :=
  EachFlags fun _ _ C' ld x => ∀ A v N, Pos v → v.Bounds Call.isOra A → Sends Call.isOra A N → UnderFlags p C' ld x A v N
/-- The bound for a classical program with at most q oracle calls. -/
def Counted : Prop := EachFlags fun _ _ C' ld x => ∀ A q N, (∀ i, Law.Calls Call.isOra (A i) q) → Sends Call.isOra A N →
  UnderFlags p C' ld x A (Gains.counted q) N
/-- A quantum adversary of the game. -/
abbrev Foe {G : Setting} (T : Signer G) := Quantum.Attacker (Party G → Option G.W.identity.VK) (Call T) Call.Reply (Forgery G)
/-- The bound for a quantum adversary, on the chance of its shadow. -/
def Quantum : Prop := EachFlags fun _ _ C' ld x => ∀ (A : Foe _) q d h N, A.Caps Call.isOra 1 q d h →
  Sends Call.isOra A.shadow N → UnderFlags p C' ld x A.shadow (Gains.quantum q d h) N
/-- The game answers an oracle call by one call of a random oracle at the same input, with no draw and no change of state. -/
def Host : Prop := ∀ (G : Setting) (T : Signer G) c E z s,
  (game T c).host (.ora z) s = .ask (.inr z) (fun r => .ret (r, s)) ∧ (Recorded.game T E).host = (game T c).host
/-- Each solver in each run, but the key-only forger and the program of slip, is a quantum program around the adversary, with counted calls. -/
def Rows : Prop :=
  EachFlags fun ρ W C' ld x => ∀ r, RowsKey (Masked.signer ρ W) (Rest.Share.work ρ) C' ld r ∧ RowsFlags p C' ld x r
export Rime.Estimates.Bound (Odd Names)
/-- The calls of each problem's own oracle are counted, and the private oracles of the layers are uniform. -/
def Sides : Prop := EachFlags fun ρ W C' ld _ => ∀ r, AsksKey (Masked.signer ρ W) (Rest.Share.work ρ) C' ld r ∧
  FlatKey p (Masked.signer ρ W) C' ld r ∧ Flat (Shown.toShown C').ν ∧ Flat (Rest.Share.toSums C').ν ∧
  Flat (Rest.Core.Many.toIdeal C').ν
/-- The claims on a route through key generation. -/
def Through : Prop := Bound p ∧ Counted p ∧ Quantum p ∧ Host ∧ Rows p ∧ Names ∧ Sides p
/-- The claims on the route tested. -/
def Claims : Prop := Through tested
end Rime.Estimates.Repair.Bound
