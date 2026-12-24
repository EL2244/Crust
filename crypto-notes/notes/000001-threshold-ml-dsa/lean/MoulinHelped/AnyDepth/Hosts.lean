import MoulinHelped.AnyDepth.Statement
/-! # Helped Moulin: the figures of the combined claim with new ML-KEM keys for each committee

The specification draws new ML-KEM keys for each committee, so each honest party of each committee is a host of its own. The first
combined claim caps hosts at 2^20, which then caps the honest parties of all committees. The claim at each depth has no such cap and
gives the same two figures for 2^32 hosts. The step from the multi-user game of ML-KEM to one key then loses up to 2^71. -/
noncomputable section
namespace MoulinHelped.AnyDepth
open Classical Finset Shared.Games Moulin.Proof Common MoulinHelped.OnBytes
variable {G : Setup}

/-- The caps of the first combined claim, with 2^32 hosts in place of 2^20 and 2^64 attempts in place of 2^60. -/
def WideCaps (k : Kit G) (M : ℕ) : Prop := G.maxRuns ≤ 2 ^ 64 ∧ G.maxBatches ≤ 2 ^ 64 ∧ G.maxAttempts ≤ 2 ^ 64 ∧ G.maxKeys ≤ 2 ^ 23 ∧ M ≤ 2 ^ 73 ∧
  k.m ≤ 2 ^ 39 ∧ #{h | k.host h = h} ≤ 2 ^ 32 ∧ k.K.fail ≤ 1 / 2 ^ 174 ∧ k.K.clash ≤ 1 / 2 ^ 255
/-- At each size these caps hold for 2^23 committees in which each party is its own host, with f corrupt members in each and with
a ciphertext for each ordered pair of members. -/
def OwnHostsMet : Prop := ∀ f T N : ℕ, 1 ≤ f → f < T → T ≤ N → 2 * f < N → N ≤ 128 → ∃ (G : Setup) (k : Kit G), k.Ok ∧ WideCaps k (2 ^ 73) ∧
  G.maxKeys = 2 ^ 23 ∧ 2 ^ 23 * N ^ 2 ≤ k.m ∧ (∀ j, k.host j = j) ∧
  ∀ ρ < 2 ^ 23, G.threshold ρ = T ∧ G.f ρ = f ∧ #(G.members ρ) = N ∧ #(G.members ρ ∩ G.corrupt) = G.f ρ
/-- Under the caps of the first combined claim, at most 2^20 honest parties of all committees have hosts of their own. -/
def FewHosts : Prop := ∀ (G : Setup) (k : Kit G) M, k.Ok → Caps k M → Set.InjOn k.host (G.corruptᶜ : Finset (Party G)) → #G.corruptᶜ ≤ 2 ^ 20
/-- Under the wide caps and in depth 2^32, the terms beside x are at most 2^-81 at 2^128 calls of each kind and 2^-39 at 2^180,
where x holds the terms that name a problem and the honest failures of n batches. -/
def ManyHosts (level : ℕ) : Prop := ∀ (G : Setup) (k : Kit G) (n M : ℕ), k.Ok → WideCaps k M →
  let x (A : CombinedAdversary G) := hard k level n A + if level < 2 then 0 else (n : ℝ) / 2 ^ (22.88 : ℝ)
  (∀ (A : Quantum.Attacker (Party G → Bytes) (Play G) Play.Reply Aim) (q d h : ℕ), A.Caps Play.isOra 1 q d h → d ≤ 2 ^ 32 →
    Sends Play.isOra A.shadow M →
    (q ≤ 2 ^ 128 → h ≤ 2 ^ 128 → (whole k level).chance (met k n A.shadow) ≤ (√(x A.shadow) + √(1 / 2 ^ 81)) ^ 2) ∧
    (q ≤ 2 ^ 180 → h ≤ 2 ^ 180 → (whole k level).chance (met k n A.shadow) ≤ (√(x A.shadow) + √(1 / 2 ^ 39)) ^ 2)) ∧
  ∀ (A : CombinedAdversary G) (h : ℕ), (∀ i, Law.Calls Play.isOra (A i) h) → h ≤ 2 ^ 128 → Sends Play.isOra A M →
    (whole k level).chance (met k n A) ≤ x A + 1 / 2 ^ 81
end MoulinHelped.AnyDepth
