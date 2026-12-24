import MoulinHelped.Sealed.OnBytes.Keys.Statement
/-! # Helped Moulin: the premises at full size, and pair keys that agree -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.Keys.Making
open Classical Finset Function Common Common.Threshold Shared.Games Moulin.Proof
open MoulinHelped.Sessions (types)
variable {G : Setup}

/-- Among 128 members with threshold 64 and f = 63, of whom 63 are corrupt, the premises hold for 2^23 keys, 2^54 steps and 2^128 calls of each kind. With a start at each step, a failure rate of 2^-174 and a
spread of 2^-255, the classical terms beside `loss` and the two advantages are at most 2^-103. The terms for runs inside `loss` are at most 2^-107 at this cap on runs. -/
def AtFullSize : Prop := ∃ G : Setup, G.n = 128 ∧ #(G.members 0) = 128 ∧ G.threshold 0 = 64 ∧ G.f 0 = 63 ∧ #G.corrupt = 63 ∧ G.maxKeys = 2 ^ 23 ∧
  Fits G (2 * (2 ^ 128 + 2 ^ 32 + 2 ^ 128) + 4 * 2 ^ 54) (2 ^ 54 + G.n) ∧ checkError G ≤ 1 / 2 ^ 107 ∧ ∀ fail spread : ℝ, fail ≤ 1 / 2 ^ 174 → spread ≤ 1 / 2 ^ 255 →
    let n := 2 ^ 128; let M := 2 ^ 54; let m := M + G.n; let c := n + 4 * M + own G m
    m / 2 ^ 183 + collision c (moves m) + RealKem.addedTerm' (.counted (n + 4 * M)) G (own G m) m + ((2 ^ 8 * M : ℕ) * G.n * (2 * fail + 3 * secrets G m * spread) : ℝ) + 1 / 2 ^ 1900 ≤ 1 / 2 ^ 103
/-- Two machines form one pair key under one name, at each table of the process, if each decapsulates what the other made. -/
def PairsAgree : Prop := ∀ (G : Setup) (K : MoulinHelped.Kem) (i j : Party G), i ≠ j → ∀ s s' (h : Handle G) (b b' : RealKem.Purse G) (o : (z : Oracle G) → Oracle.Ans G z),
  b.made.lookup (j, h.from i j) = some (RealKem.decaps K b'.seed (h.from i j)) → b'.made.lookup (i, h.from j i) = some (RealKem.decaps K b.seed (h.from j i)) →
  Prod.fst <$> fixed o ((keyOf i s j (some h)).serve (RealKem.Purse.use K i) b) = Prod.fst <$> fixed o ((keyOf j s' i (some h)).serve (RealKem.Purse.use K j) b')
end MoulinHelped.Sealed.OnBytes.Keys.Making
