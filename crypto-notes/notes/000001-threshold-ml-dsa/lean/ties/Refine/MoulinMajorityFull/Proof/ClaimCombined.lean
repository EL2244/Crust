import Refine.MoulinMajorityFull.Proof.ClaimCarried
import Refine.MoulinMajorityFull.Proof.ClaimSpec
import Refine.MoulinMajorityFull.Proof.RelayFins
import Refine.MoulinMajorityFull.Proof.RelayLayer
import MoulinMajority.Model.Bytes.Combined
import MoulinMajority.Model.Bytes.MixedQueries
/-! # The combined bound at level 0, stated on code

The claim has the form of the combined bound on bytes (MoulinMajority.Model.Bytes.Combined). The chance that a call does not
return, or that a verdict holds at the end, is at most the game's bound plus the stops. The relay of Proof.RelayLayer
turns the attacker on code into an adversary of the combined game. It never answers for the cheaters, so the honest
coordinator never starts and the claim reaches level 0 alone. It forwards each oracle call as one call, so the
attacker's gains pass through it, and the bound is taken at q, d and h + own M.

A quantum attacker enters as its shadow (Quantum.Statement.Model), the classical program with its distribution of
messages and outputs, which reads an oracle at all inputs for each layer of calls in superposition. Y and Z bound the
advantages of the game's solvers, run over the relay on the attacker or on its shadow. No theorem bounds them.
Solvers.Main names the circuits of these solvers behind the relay, and reads this clause at them.

All that Proof.ClaimGame, ClaimEvents and ClaimSpec and the combined game list as ideal, restricted, added or left out
holds here.

*Premises.* The kit is well formed (Kit.Ok): committees are fixed before the game, each with 3 ≤ t ≤ n ≤ 128, the one
parameter set and at most f corrupt parties. Ciphertexts and host keys have 1,568 bytes (Kit.Takes). The game's caps
hold at sent M messages (MoulinMajority.OnBytes.Caps), among them two chances of the KEM: a failure of at most 2^-174 and
equal ciphertexts at most 2^-255. Reach holds. The cap N on the calls of a process and the program are free, and
Main.Signer takes the translated Signer as the program.

*Stops.* The term stops v M + clashes k pays for 64 fresh zero bytes, a blank key of draws, two hosts with one public
key, a collision of the hash among the points read, a spent stream, a spent draw of the audit and a short answer of H.
The game's event already holds where an honest call meets one of the last three, so these are paid twice.
Proof.ClaimStopValues gives values of the sum, under a premise on keyClash.

*Narrower than the game's event.* Unwritten reads only that a step of a run wrote each file. The game also asks that
no party stored two shares, that the disks match the stored shares, and that each file is a true share of its key.
Granted and Broken are narrower too, as Proof.ClaimEvents says.

*Not carried here.* Levels 1 and 2, on blame. Of level 0: a forgery on a message that no session signed, unequal pair
keys, the match of names and numbers of stored shares, and the rest of the event on disks. Proof.ClaimUnsigned,
ClaimKeys and ClaimDisks add parts of these, each in a claim of its own. -/
open MoulinMajority MoulinMajority.OnBytes MoulinMajority.Reduction
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Moulin.Proof Common
open Common (Gains Sends)
open Shared.Gauss (selfTarget)
open Moulin.Proof.Box (X)
variable {G : Setup} {P : Program G} {g : Tables}

/-- What the attacker names at the end: an output for Won, a report with a certificate, or an old report with a new
certified one. -/
abbrev Named (G : Setup) := Out G ⊕ (Bytes × Sig) ⊕ (Bytes × Bytes × Sig)
/-- The disk of a host, which holds no marks in the model, holds a file that no step of a run wrote. -/
def Unwritten (k : Kit G) (w : World P g) : Prop :=
  ∃ h a b, k.host h = h ∧ w.disk h a = some b ∧ ∀ p y, w.ledger.wrote h a ≠ some (p, some y)
/-- Some verdict holds: Won, Certified or Trusted at the named output, or Broken, Granted or Unwritten. -/
def Lost (k : Kit G) (g : Tables) (o : Named G) (w : World P g) : Prop :=
  (match o with | .inl o => Won k g o w | .inr (.inl c) => Certified k g c w | .inr (.inr t) => Trusted k g t w) ∨
  Broken k g () w ∨ Granted k g () w ∨ Unwritten k w
/-- The relay's last step, which makes no call. It turns the named output into the aim of the combined game, where a
stored share is named by its place in the relay's list, or by the place 0 if none fits. -/
def finCombined (o : Named G) (s : St G) : Dn G Aim := match o with
  | .inl o@(.forged ..) => (fun x => .inl (.forged x.1 x.2.1 x.2.2)) <$> finForged o s
  | .inl o => .inl <$> finSecret o s
  | .inr (.inl c) => (fun x => .inr (.inl x)) <$> finCertified c s
  | .inr (.inr t) => (fun x => .inr (.inr x)) <$> finTrusted t s
/-- The layer that passes each call to the layer of approvals on as the same move of the combined game. It never answers
for the cheaters. -/
def noAct (α : Type) : Layer (Party G → Bytes) (Approvals.Reply (G := G)) α (Party G → Bytes) (Play.Reply (G := G)) α where
  σ := Unit
  Z := Empty
  V := Nothing
  ν e := e.elim
  first pk := pure (pk, ())
  host x s := .ask (.inl (.inl x)) fun r => .ret (r, s)
  last a _ := pure a
/-- The attacker behind the relay, as an adversary of the combined game. -/
def adversary (k : Kit G) (N : ℕ) (A : Attacker G (Named G)) : CombinedAdversary G := (noAct Aim).run ((relay k N finCombined).run A)
/-- Let Z bound the advantage in the multi-user game of ML-KEM, and Y the sum of the advantages in MLWE and SelfTargetMSIS
for each key, of the game's solvers over the relay's adversary on the classical program A. Then the chance of Lost, or
of a broken world, is at most the game's bound at q, d, h, Y and Z, plus stop. -/
def BoundOnCode (k : Kit G) (N : ℕ) (P : Program G) (r : Rest) (A : Attacker G (Named G)) (q d h : ℕ) (stop : ℝ) : Prop :=
  ∀ Y Z : ℝ, let B := front k 0 (adversary k N A)
  ManyKeys.advantage k ((safe k false).run ((probed k 0).run B)) ≤ Z →
  (∀ κ < G.maxKeys, let D := (keyFree G.caps).run ((oneKey G.caps κ).run
      ((simulator G).run (MoulinMajority.reduced (k := k) fun i => (·.2.1.2) <$> B i)))
    Chain.mlwe ((toMLWE G.caps).run D) + selfTarget ((toSelfTarget G.caps).run D) ≤ Y) →
  chance k N P r (fun g o w => Lost k g o w) A ≤ OnBytes.bound q d h G.maxKeys 0 Y Z + stop
/-- The claim at level 0, under the premises of the header, for at most M messages and each rest of the tables. It holds
for the shadows of quantum attackers with q ≤ 2^180 calls in depth d ≤ 2^32 beside h classical calls, and for
classical attackers with h calls, where h + own M ≤ 2^180. -/
def CombinedOnCode (N : ℕ) (P : (G : Setup) → Program G) : Prop := ∀ (G : Setup) (k : Kit G) (M : ℕ), k.Ok → k.Takes →
    Caps k (sent M) → Reach k M → ∀ r,
  (∀ (A : Quantum.Attacker (Party G → Bytes) (Move G) Move.Reply (Named G)) (q d h : ℕ), A.Caps Move.isOra 1 q d h →
    q ≤ 2 ^ 180 → d ≤ 2 ^ 32 → h + own M ≤ 2 ^ 180 → Sends Move.isOra A.shadow M →
    BoundOnCode k N (P G) r A.shadow q d (h + own M) (stops (Mix.mixed q d h) M + clashes k)) ∧
  ∀ (A : Attacker G (Named G)) h, (∀ i, Law.Calls Move.isOra (A i) h) → h + own M ≤ 2 ^ 180 → Sends Move.isOra A M →
    BoundOnCode k N (P G) r A 0 0 (h + own M) (stops (Gains.counted h) M + clashes k)
end Refine.MoulinMajorityFull
