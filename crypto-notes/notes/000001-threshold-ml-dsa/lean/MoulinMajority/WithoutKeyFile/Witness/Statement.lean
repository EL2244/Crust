import MoulinMajority.WithoutKeyFile.Model.Bytes.Approvals
import MoulinMajority.Witness.Spec.SigningOnBytes
/-! # Witnesses: a stored share signs and deals with no key file

The paths run the layer of `WithoutKeyFile/Model/Bytes/Approvals` in front of the game on bytes, at a table of that game's oracles.
On these paths no party vouches for a report, and each holder of a share approves with the blank signature in the place of a key
file. Each witness chooses the setup, the kit, the table and the draws. It bounds no chance from below.

A new party still needs a valid key file, so each path of `Reshares` holds a forgery: it is a win against `Certified`, and it shows only
that holders deal with no file. No witness plays a resharing on a file that the old committee signed, or a share whose last echo failed.
The runs in the proofs are degenerate. All parties are honest, each committee has T = N = 3, and the matrix, the key and the nonce are 0. H
is constant, the message is empty, and one attempt of one batch opens. A stand-in for ML-KEM sends its key in the clear, tags are 0, the
PRF ignores its key, and Hash collides on inputs outside the layer's list. So the paths lie in events that the bounds pay for. -/
noncomputable section
namespace MoulinMajority.WithoutKeyFile.Approvals.Witness
open Classical Finset Shared.Games Moulin.Proof Common MoulinMajority.ByteMove.Wit
open MoulinMajority.Approvals (Path Clash)
variable {G : Setup} (k : Kit G) (g : Tab k)

/-- A signature with an empty commitment hash. -/
def blank : Sig := ⟨[], 0, fun _ => false⟩
/-- Verify refuses the blank signature at each table of the oracles, under each key and on each message. -/
def Refused : Prop := ∀ (o : Correct.Tables) pk m, fixed o (verify hash pk m blank) = .pure False
/-- The control: the layer that asks holders for a key file refuses both approvals on the blank signature, at all tables. It is stated over the
relation `Takes` of Proof/Approvals/Plan, which allows each answer that the wire's code and the game's steps can give at these tables.
No claim ties this relation to that of `Gated`. -/
def GatedRefuses : Prop := ∀ (G : Setup) (k : Kit G) o h z z' j r,
  (∀ m y, MoulinMajority.Approvals.Takes k o h (.inl (.approve j (r, blank) m)) z y z' → y = none) ∧
  ∀ joins old new runs y, MoulinMajority.Approvals.Takes k o h (.inl (.reshare j joins (r, blank) old new runs)) z y z' → y = none
/-- The call vouches for nothing, and a holder of a share shows the blank signature. -/
def Bare : Call G → Prop
  | .inl (.vouch ..) => False
  | .inl (.approve _ f _) | .inl (.reshare _ false f ..) => f.2 = blank
  | _ => True
/-- Such calls to the layer lead to the state z. The game on bytes answers each call that the layer makes. -/
inductive Gated : Hosts G × St k → Prop
  | first {pk s} : (pk, s) ∈ (fixed g (Hop.raise ((Γ k).first ()))).support → Gated ({ pk := pk }, s)
  | step {z z' : Hosts G × St k} (x : Call G) {y} : Bare x → Gated z →
      Path (Answers' k g) (answer k x z.1) z.2 (y, z'.1) z'.2 → Gated z'
/-- A key generation, a batch and an online phase run on bytes to their ends, with no collision of Hash among the layer's inputs. Each
signer holds the report r of a key generation on its disk. Its opening of the phase found the approval, and its session sent the sixth
message and closed. The last clause reads `fails` at the negated property: the phase is complete, and the property holds. The signature is
valid on the true public part, its challenge has 49 coefficients other than 0, and its response is that of the stored key. -/
def Signs : Prop := ∃ (G : Setup) (k : Kit G) (g : Tab k) (d : Hosts G) (s : St k) (v : Correct.Phase G) (r : Report),
  k.Ok ∧ Fair k g ∧ Gated k g (d, s) ∧ ¬ Clash (hashAt k g) d.seen ∧ r.origin = [] ∧
  (∀ j ∈ v.d.task.parties, OnDisk d s.1.2.2.2 j v.key.keyNo r ∧ (j, v.msg) ∈ d.opened ∧
    ∃ l ∈ s.1.1.links, l.party = j ∧ l.attempts ≠ 0 ∧ l.n = l.start + 5 ∧ ¬ l.isOpen ∧ l.last.toCoordinator = v.lz j) ∧
  fixed (signAt k g) (Correct.fails v v.Completed (fun z A a o p σ ok =>
    ¬ (ok ∧ #{c | p.c c ≠ 0} = 49 ∧ v.TruePublic z a o ∧ v.Signs z A a o p σ ok)) s.1.2.2) = .pure true
/-- A key generation on one committee and a resharing toward another run on bytes until each new party stores, with no collision
of Hash among the layer's inputs and with each party on a host of its own. Each old party holds the report r on its disk and has taken
the five replies of its run. Each party of the resharing spent an approval that names r and the new committee. Each new party holds a
report of the same key whose origin is the name in r. The key file that the new parties show is forged: it is valid since H is constant. -/
def Reshares : Prop := ∃ (G : Setup) (k : Kit G) (g : Tab k) (d : Hosts G) (s : St k) (old ρ of : ℕ) (r r' : Report),
  k.Ok ∧ Fair k g ∧ Gated k g (d, s) ∧ ¬ Clash (hashAt k g) d.seen ∧ ρ ≠ old ∧ (G.members old \ G.corrupt).Nonempty ∧ (G.members ρ \ G.corrupt).Nonempty ∧
  k.host.Injective ∧ r.origin = [] ∧ r'.rho = r.rho ∧ r'.t = r.t ∧ r'.origin = r.name ∧
  (∀ j ∈ G.members old \ G.corrupt, OnDisk d s.1.2.2.2 j of r ∧
    ∃ l ∈ s.1.1.links, ∃ key, l.party = j ∧ l.task = .reshare (G.members old) key ρ ∧ l.n = 5) ∧
  (∀ j ∈ G.members ρ \ G.corrupt, OnDisk d s.1.2.2.2 j of r') ∧
  ∀ j ∈ (G.members old ∪ G.members ρ) \ G.corrupt, ∃ a ∈ d.spent, a.1 = j ∧ a.2.r = r ∧ a.2.new = r'.committee ∧ (a.2.joins ↔ j ∈ G.members ρ)
end MoulinMajority.WithoutKeyFile.Approvals.Witness
