import MoulinMajority.Adaptive.Further
import Common.Hops.Statement.Growing
/-! # Corruption during the game: the second reduction as an algorithm

The second reduction of `Adaptive/Statement` finds a key among the adversary's outputs and then signs a random message with it, in at most
2^17 passes of the stock signer. Here it is written as one layer: the finder of `Adaptive/Further`, with a last step that signs. This step
makes classical calls alone, two for the digest of the message and two in each pass. Calls are counted here, and `Adaptive/Counted` counts work. Around a
quantum adversary the reduction needs quantum-accessible memory, as the finder does. -/
noncomputable section
namespace MoulinMajority.Adaptive
open Classical Common Finset Shared.Games Moulin.Proof MoulinMajority.Reduction
variable {I Q α T : Type} {R : Q → Type} {G : Setup}

/-- The layer L, which finds a key from A and t, followed by the stock signer on a random message that begins with pre. -/
def thenSigning (L : Layer I R α (Mat × Vec 6 Fq) (fun _ : Bytes => Out) Pair) (pre : Bytes) :
    Layer I R α ((Common.Rho × Mat) × Vec 6 Fq) (fun _ : Bytes => Out) (Bytes × Sig) where
  σ := L.σ × (Common.Rho × Mat) × Vec 6 Fq
  Z := L.Z
  V := L.V
  ν := L.ν
  first k := (fun y => (y.1, y.2, k)) <$> L.first (k.1.2, k.2)
  host x s := (fun r => (r.1, r.2, s.2)) <$> L.host x s.1
  last o s := do
    let key ← L.last o s.1
    (Common.KeyOnly.signWith .rom pre (2 ^ 17) (fun _ => pure key) s.2).via fun y => call (Sum.inl y)
/-- F is the run of the layer L, which answers an oracle call by a value or by one call. Around an adversary with N moves and falls it
makes at most 4,522 (N + 2) + 2^18 + 2 calls of its own, and so at most 4,522 + 2^17 + 1 on average over N + 2 steps. -/
def SignsCounted (L : Layer Unit (Act.Reply (G := G)) Win ((Common.Rho × Mat) × Vec 6 Fq) (fun _ : Bytes => Out) (Bytes × Sig))
    (F : Attacker G Win → Ladder.KeyOnly .rom) (data : L.σ → T) (fits : T → Prop) : Prop := ∃ ans,
  Hop.Growing L Act.isOra (fun _ => true) F data (fun _ => fits) ans KeyOnly.kinds 1 (fun N => 4522 * (N + 2) + (2 ^ 18 + 2)) 1 ∧
  Hop.Reduction L Act.isOra (fun _ => true) F data fits ans KeyOnly.kinds 1 (4522 + 2 ^ 17 + 1) 1
/-- The second reduction is the run of one layer with these counts. So around a quantum adversary it is a quantum algorithm with two calls
in two layers for each of the adversary's, and with one where the adversary's register codes the answers of all oracles. -/
def SignerIsAlgorithm : Prop := ∀ (G : Setup) κ pre, SignsCounted (thenSigning (findingFalls G κ) pre) (signerFalls G κ · pre)
  (fun s => ((), (), (s.1.2.2.1.1, s.1.2.2.1.2.1), s.1.2.2.2.set)) (Chain.Written G.caps ·.2.2.2)
end MoulinMajority.Adaptive
