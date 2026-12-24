import MoulinUnaided.Proof.Whole.Committees.KitSpec
import MoulinUnaided.Whole.Parts.Family
open MoulinUnaided.Whole.PadLayer
noncomputable section
namespace MoulinUnaided.Whole.Committees.Wit
open Classical Finset Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join
open Moulin.Engine (Task Piece)
open MoulinUnaided.Whole.Pairwise (Kem Label Given Shown Wide)
open MoulinUnaided.Whole.Pairwise.OnHosts (Public Host Up)
open MoulinUnaided.Whole.DigestLayer (Read Turn Naming Book)
open MoulinUnaided.Whole.Parts.Shapes (Shape Shaped Caps)
open Moulin.Proof.Box (X)
variable {G : Setup} {α σ₀ Q : Type}

def Fits : Prop := ∀ (c : Caps) (nb count cap width : ℕ) (K : Kem)
  (f : Pairwise.Block → (y : Label × Bytes) →
    Read (Pad := PadLayer.Long) (Share := Vec 5 Fq) (Long := PadLayer.Long) y)
  (pk : Shared.Gauss.Key → Vec 6 Fq → Bytes) (hash : Bytes → Piece),
  ∃ (G : Setup) (k : Kit G), G.Ok ∧ c.Of G ∧ k.Ok ∧ Reaches k ∧ k.nb = nb ∧ k.N.count = count ∧
    k.N.cap = cap ∧ k.width = width ∧ k.K = K ∧ k.f = f ∧ k.pk = pk ∧ ∀ p, (k.A p).hash = hash

def make (ρ : ℕ) : Moulin.Engine.Task (eng G) := ⟨.make ρ⟩
def trio (x a y : Bytes) : Bytes := bytesOf 3 3 32 [x, a, y]
def middle : Shape := ⟨3, 3, .c32, {0, 2}⟩

section
variable (k : Kit G) (last : α → Box.State G → X Bool)
abbrev Answer := Option ((Option (ProtocolLayer.stack ∅ last k.pk).Out × Book (eng G) (Item G)) × Shown (eng G))
end
def Room (k : Kit G) : Prop := G.Ok ∧ k.Ok ∧ 1 ≤ k.nb ∧ 1 ≤ G.coins ∧ 1 ≤ k.N.cap
def Passes (k : Kit G) (p : Public k.N) (b : Bytes) (r : Committee) : Prop :=
  readCommittee k.width b = some r ∧ Fit (r.shape p) ∧ ∀ y ∈ r.keys, k.K.key y
end MoulinUnaided.Whole.Committees.Wit
