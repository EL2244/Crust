import MoulinMajority.Model.Bytes.Game
/-! # Caps that leave room for new ML-KEM keys in each committee -/
noncomputable section
namespace MoulinMajority.AnyDepth
open Classical Finset
variable {G : Setup}

/-- The caps of the first combined claim, with 2^32 hosts in place of 2^20 and 2^64 attempts in place of 2^60. -/
def WideCaps (k : Kit G) (M : ℕ) : Prop := G.maxRuns ≤ 2 ^ 64 ∧ G.maxBatches ≤ 2 ^ 64 ∧ G.maxAttempts ≤ 2 ^ 64 ∧ G.maxKeys ≤ 2 ^ 23 ∧ M ≤ 2 ^ 73 ∧
  k.m ≤ 2 ^ 39 ∧ #{h | k.host h = h} ≤ 2 ^ 32 ∧ k.K.fail ≤ 1 / 2 ^ 174 ∧ k.K.clash ≤ 1 / 2 ^ 255
/-- At each size these caps hold for 2^23 committees in which each party is its own host, with f corrupt members in each and with
a ciphertext for each ordered pair of members. -/
def OwnHostsMet : Prop := ∀ T N : ℕ, 3 ≤ T → T ≤ N → N ≤ 128 → ∃ (G : Setup) (k : Kit G), k.Ok ∧ WideCaps k (2 ^ 73) ∧
  G.maxKeys = 2 ^ 23 ∧ 2 ^ 23 * N ^ 2 ≤ k.m ∧ (∀ j, k.host j = j) ∧
  ∀ ρ < 2 ^ 23, G.threshold ρ = T ∧ #(G.members ρ) = N ∧ #(G.members ρ ∩ G.corrupt) = G.f ρ
end MoulinMajority.AnyDepth
