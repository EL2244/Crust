import Sylvanite.Proof.Math.Nizk.RomZkDefs
/-! The tags of the prover's oracle calls, without the hashed data. -/
namespace Sylvanite.Nizk
variable {St Wit Coins Msg Part Leaf X D : Type}

inductive Slot
  | init
  | tree (i : ℕ)
  | chain (i : ℕ)
  | chal (i : ℕ)
  | nonce (s : ℕ)
  deriving DecidableEq

def slotOf : Q St Msg Leaf D → Slot
  | .inl (.init _) => .init
  | .inl (.leaf i _) => .tree i
  | .inl (.node i _ _) => .tree i
  | .inl (.root _ _) => .chain 0
  | .inl (.absorb i _ _) => .chain (i + 1)
  | .inr (.chal i _) => .chal i
  | .inr (.query _ s) => .nonce s

/-- The slots that a tape covers. -/
def Iop.slots (P : Iop St Wit Coins Msg Part Leaf X) : Set Slot :=
  {s | match s with
    | .init => False
    | .tree i => i < 2 * 2 ^ P.logN
    | .chain i => i < P.n + 1
    | .chal i => i < P.n
    | .nonce s => s < P.maxNonce}

end Sylvanite.Nizk
