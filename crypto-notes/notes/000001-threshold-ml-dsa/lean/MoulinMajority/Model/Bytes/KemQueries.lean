import MoulinMajority.Model.Bytes.UniformApprovals
/-! # The calls that the solvers against ML-KEM make in their games

The shapes of the solvers count calls of oracles. The forger, the finder of keys and the solvers of MLWE and
SelfTargetMSIS make no other call below. The solvers against ML-KEM also call encapsulation and decapsulation in their
games, and these calls are counted here.

One sum covers encapsulations, decapsulations and all keys. It is a product of loose caps: 2^111 at 2^80 messages on
bytes, 2^122 at 2^90 behind approvals and 2^111 at 2^73 in the combined claim. It passes 2^64 from 2^33, 2^32 and 2^26
messages on. The games cap encapsulations alone, and N moves toward committees outside the game force N decapsulations
under one key. Counted/Sizes has smaller counts for its programs. -/
open MoulinMajority.Approvals MoulinMajority.ManyKeys
noncomputable section
namespace MoulinMajority.UniformRelay.Approved
open Shared.Games Moulin.Proof Common
open MoulinMajority.OnBytes (Play front probed)
open Common (Sends)
variable {G : Setup} {α β Q I' Q' : Type} {R : Q → Type} {R' : Q' → Type}

/-- Around an adversary with at most N messages, the solver F makes at most w (N + 2) calls in its game. No call is marked
as a call of an oracle, so Sends counts them all. -/
def Asks (o : Q → Bool) (F : ((Party G → Bytes) → Prog Q R α) → I' → Prog Q' R' β) (w : ℕ) : Prop :=
  ∀ A N, Sends o A N → Sends (fun _ => false) (F A) (w * (N + 2))
/-- The counts on bytes, behind the layer of approvals and behind the coordinator. -/
def KemQueries : Prop := ∀ (G : Setup) (k : Kit G), k.Ok →
  (∀ (α : Type) last, Asks (α := α) ByteMove.isOra (fun A => (toMany k).run ((safe k false).run ((above k last).run A))) (2 ^ 31)) ∧
  (∀ (α : Type) (aim : α → OnBytes.Aim) last, let up (A) := (safe k false).run ((above k last).run ((layer k aim).run A))
    (∀ n h, Asks isOra (fun A => (toKem k n h).run (up A)) (2 ^ 32)) ∧ Asks isOra (fun A => (toMany k).run (up A)) (2 ^ 32)) ∧
  ∀ level n, Asks Play.isOra (fun A => (toMany k).run ((safe k false).run ((probed k level).run (front k n A)))) (2 ^ 38)
end MoulinMajority.UniformRelay.Approved
