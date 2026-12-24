import MoulinMajority.Sealed.OnBytes.Chosen.Statement
/-! # The premises at full size, and pair keys that agree -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.Chosen.Making
open Classical Finset Function Common Common.Threshold Shared.Games Moulin.Proof
open MoulinMajority.Sessions (types)
variable {G : Setup}

/-- Among 128 members with threshold 86 and 42 corrupt, the premises hold for 2^23 keys, 2^54 steps and 2^128 calls of each kind. With a start at each step, a failure rate of 2^-174 and a
spread of 2^-255, the classical terms beside `loss`, the two advantages and the terms of the goal under the key's own approvals are at most 2^-103. -/
def AtFullSize : Prop := ∃ G : Setup, G.n = 128 ∧ #(G.members 0) = 128 ∧ G.threshold 0 = 86 ∧ #G.corrupt = 42 ∧ G.maxKeys = 2 ^ 23 ∧
  Fits G (2 * (2 ^ 128 + 2 ^ 32 + 2 ^ 128) + 4 * 2 ^ 54) (2 ^ 54 + G.n) ∧ ∀ fail spread : ℝ, fail ≤ 1 / 2 ^ 174 → spread ≤ 1 / 2 ^ 255 →
    let n := 2 ^ 128; let M := 2 ^ 54; let m := M + G.n; let c := n + 4 * M + own G m
    collision c (moves m) + RealKem.addedTerm' (.counted (n + 4 * M)) G (own G m) m + ((2 ^ 8 * M : ℕ) * G.n * (2 * fail + 3 * secrets G m * spread) : ℝ) + 1 / 2 ^ 1900 ≤ 1 / 2 ^ 103
/-- Two honest machines form one pair key under one name, at each table of the process, if each decapsulates what the other made. -/
def PairsAgree : Prop := ∀ (G : Setup) (K : MoulinMajority.Kem) (i j : Party G), i ≠ j → i ∉ G.corrupt → j ∉ G.corrupt → ∀ s s' (h : Handle G) (b b' : RealKem.Purse G) (o : (z : Oracle G) → Oracle.Ans G z),
  b.made.lookup (j, h.from i j) = some (RealKem.decaps K b'.seed (h.from i j)) → b'.made.lookup (i, h.from j i) = some (RealKem.decaps K b.seed (h.from j i)) →
  Prod.fst <$> fixed o ((keyOf i s j (some h)).serve (RealKem.Purse.use K i) b) = Prod.fst <$> fixed o ((keyOf j s' i (some h)).serve (RealKem.Purse.use K j) b')
end MoulinMajority.Sealed.OnBytes.Chosen.Making
