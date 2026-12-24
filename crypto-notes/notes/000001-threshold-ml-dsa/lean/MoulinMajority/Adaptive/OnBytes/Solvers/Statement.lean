import MoulinMajority.Adaptive.OnBytes.Statement
import MoulinMajority.Model.Bytes.UniformRelay
/-! # The solver against ML-KEM under falls, as a program with counted calls

The term for ML-KEM in `OnBytes/Statement` names, for each ordered pair of hosts, the advantage of one solver. That solver runs the adversary once, under
the wire, the vault, the parties' steps and the safe. It does not read the verdict of the game, so one solver serves all claims. Around a classical
adversary its calls are counted here, and its private oracles are uniform.

Calls are counted here, and work is not. `Adaptive/OnBytes/Counted/Kem` counts the work of a program with the distribution of this solver, for moves
of at most B bits and calls that read streams by chunks. The solver runs the parties' code for all hosts, keeps a log of all points of the PRF under secrets of ML-KEM, and
compares it at the end with the secrets of the pair. One answer of a private oracle may be a stream of 2^25 bytes, and the oracles are random functions
that the solver draws as it goes. Each call of the PRF scans the shown
encapsulations, up to 2^38 entries at 2^39 places, so sizes that price the advantage at the adversary's calls stand only for indexed tables and lazily
drawn streams. The counts are loose caps. The log changes at each call, so this solver is no routine for calls in superposition. The
forger and the finder of keys are treated in `Quantum/Circuits`. -/
noncomputable section
namespace MoulinMajority.Adaptive.OnBytes.Solvers
open Classical Common Shared.Games Moulin.Proof
open Common (Layer)
open Moulin.Proof.Box (X)
open MoulinMajority.UniformRelay (kinds)
variable {G : Setup} {α : Type}

/-- The verdict that reads nothing. -/
def mute : α → Stand G → X Bool := fun _ _ => pure false
/-- The advantage of the solver is the same for all verdicts. -/
def VerdictUnread : Prop := ∀ (G : Setup) (k : Kit G) (α : Type) (last : α → Stand G → X Bool) A p, advantageAt k last A p = advantageAt k mute A p
/-- The solver for the pair p as one layer. -/
abbrev kemSolver (k : Kit G) (α : Type) (p : Party G × Party G) := (wire k α).comp ((vault false (Party G → Bytes) α).comp
  ((core (mute (α := α))).comp ((safe k false).comp (toKem k p))))
/-- The run of a layer around A, before its private oracles are drawn. -/
def opened {I Q I' Q' β : Type} {R : Q → Type} {R' : Q' → Type} (L : Layer I R α I' R' β) (A : I → Prog Q R α) (i : I') :=
  L.first i >>= fun y => (A y.1).serve L.host y.2 >>= fun r => L.last r.1 r.2
/-- Around a classical adversary with n calls of the oracles and M other moves, the solver asks for at most r challenges, makes at most 2^30 (M + 2)
calls in its game, and at most 2 n + 2^24 (M + 2) calls of its private oracles, which are uniform on the listed types. -/
def KemCalls : Prop := ∀ (G : Setup) (k : Kit G) (α : Type) (A : ByteAdversary G α) n M p y, k.Ok → Counted A n M → let L := kemSolver k α p
  L.run A y = (toKem k p).run ((safe k false).run ((above k mute).run A)) y ∧ L.run A y = aside L.ν (opened L A y) ∧
  Law.Calls (· matches .enc _) (L.run A y) k.r ∧ Law.Calls (fun _ => true) (L.run A y) (2 ^ 30 * (M + 2)) ∧
  Law.Calls (onSide fun _ => true) (opened L A y) (2 * n + 2 ^ 24 * (M + 2)) ∧ Hop.Uniform L.ν kinds
end MoulinMajority.Adaptive.OnBytes.Solvers
