import MoulinHelped.Witness.OnBytes.Spec
noncomputable section
namespace MoulinHelped.ByteMove.Wit
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped
variable {G : Setup}

def words (k : Kit G) (g : Tab k) (s : Safe G) : ℕ × (StreamId ⊕ List Bytes × Bool) → Bytes
  | (n, .inl x) => x.input.elim [] fun y =>
      Stream.refused (g (funAt k (.g (label y.1) (encode (s.names.getD n [] :: y.2))))) (modulus x.2.1)
  | (n, .inr (y, h)) => Stream.refused (g (funAt k (.prf (s.pairs.getD n []) (label "pad") (encode (y ++ [le 8 (modulus h)]))))) (modulus h)
end MoulinHelped.ByteMove.Wit
