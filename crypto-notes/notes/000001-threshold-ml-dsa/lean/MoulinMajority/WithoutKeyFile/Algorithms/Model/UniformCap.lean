import MoulinMajority.WithoutKeyFile.Algorithms.Model.UniformApprovals
/-! # A cap on the data of the relay with uniform private oracles

A call of an oracle reads three lists of the relay: the disclosed secrets, the points with stated values, and the
drawn streams. They grow with the adversary's messages. The cap counts entries and not bytes. Beside its address, an
entry holds a secret, a dither, 2^21 drawn values or eight streams. An entry holds up to 2^28 bytes, so these loose
caps allow 2^137 bytes at 2^90 messages on the wire and 2^127 bytes at 2^73 behind the coordinator. -/
open MoulinMajority.UniformRelay
noncomputable section
namespace MoulinMajority.WithoutKeyFile.UniformRelay.Approved
open Shared.Games Moulin.Proof Common
open MoulinMajority.WithoutKeyFile.OnBytes (Play)
open Common (Layer)

/-- The number of entries in the three lists. -/
def entries (d : (List (ℕ × Bytes) × List (Place × Stated × ℕ)) × DrawnStreams) : ℕ := d.1.1.length + d.1.2.length + d.2.length
/-- Take a solver over ideal channels with the shape of Model/Solvers. On bytes, behind the layer of approvals and behind
the coordinator, its routine reads at most 2^19 N, 2^19 (N + 2) and 2^26 (N + 2) entries of the relay after N
messages, beside its own data. -/
def Capped : Prop := ∀ (G : Setup) (k : Kit G) (I' Q' β T : Type) (R' : Q' → Type) (L : Layer Unit (Move.Reply (G := G)) Win I' R' β)
  o' F (data : L.σ → T) fits, k.Ok → KeyOnly.Shape L o' F data fits →
  Counted ((reducer k Win).comp L) ByteMove.isOra o' (fun s => ((ByteMove.storeData s.1.2.2.1, s.1.2.2.2), data s.2))
    (fun N d => entries d.1 ≤ 2 ^ 19 * N ∧ fits d.2) (fun N => (2 ^ 40 + (2 ^ 30 + 1) * 4522) * (N + 2)) ∧
  (∀ (α : Type) (aim : α → OnBytes.Aim), Counted (gated k aim L) Approvals.isOra o'
    (fun s => ((), (), (ByteMove.storeData s.2.2.1.2.2.1, s.2.2.1.2.2.2), data s.2.2.2))
    (fun N d => entries d.2.2.1 ≤ 2 ^ 19 * (N + 2) ∧ fits d.2.2.2) fun N => 2 ^ 45 * (N + 2)) ∧
  ∀ n, Counted (coordinated k n L) Play.isOra o'
    (fun s => ((), (), (), (ByteMove.storeData s.2.2.2.1.2.2.1, s.2.2.2.1.2.2.2), data s.2.2.2.2))
    (fun N d => entries d.2.2.2.1 ≤ 2 ^ 26 * (N + 2) ∧ fits d.2.2.2.2) fun N => 2 ^ 52 * (N + 2)
end MoulinMajority.WithoutKeyFile.UniformRelay.Approved
