import MoulinUnaided.Whole.Committee
import MoulinUnaided.Whole.Digest.Layer
open MoulinUnaided.Whole.PadLayer
noncomputable section
namespace MoulinUnaided.Whole.Committees.Wit
open Classical Finset Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join
open Moulin.Engine (Piece)
open MoulinUnaided.Whole.Pairwise (Kem Label)
open MoulinUnaided.Whole.Pairwise.OnHosts (Public)
open MoulinUnaided.Whole.DigestLayer (Read Context Stack Splits)
open MoulinUnaided.Whole.Parts.Shapes (Caps)
variable {G : Setup}

def Reaches (k : Kit G) : Prop := ∀ (p : Public k.N) (i j : Party G) (c : Context Bytes) (ct ct' : Bytes),
  (∃ b ∈ Context.rosters c, ∃ r ∈ readCommittee k.width b, ¬ Fit (r.shape p)) →
  ∃ y, (k.A p).out y = (i, j, c, ct, ct')
def Rests (k : Kit G) : Prop := ∀ p s n, ((k.A p).rest s n).Injective
def Met : Prop := ∀ (c : Caps) (nb count cap width : ℕ) (K : Kem)
  (f : Pairwise.Block → (y : Label × Bytes) →
    Read (Pad := PadLayer.Long) (Share := Vec 5 Fq) (Long := PadLayer.Long) y)
  (pk : Shared.Gauss.Key → Vec 6 Fq → Bytes) (hash : Bytes → Piece),
  ∃ (G : Setup) (k : Kit G), G.Ok ∧ c.Of G ∧ k.Fine ∧ Reaches k ∧ Rests k ∧ k.nb = nb ∧ k.N.count = count ∧
    k.N.cap = cap ∧ k.width = width ∧ k.K = K ∧ k.f = f ∧ k.pk = pk ∧ ∀ p, (k.A p).hash = hash
def Parts : Prop := ∀ (G : Setup) (k : Kit G) (σ Q : Type) (R : Q → Type)
  (B : Stack (eng G) (Item G) PadLayer.Long (Vec 5 Fq) PadLayer.Long σ R), Rests k →
  (∀ x y, (B.wave x).isSome → B.wave x = B.wave y → x = y) → ∀ p, Splits (k.A p) B

def bytesOf (t n tc : Fin 256) (keys : List Bytes) : Bytes :=
  t :: n :: tc :: (keys.flatten ++ List.replicate 96 0)
end MoulinUnaided.Whole.Committees.Wit
