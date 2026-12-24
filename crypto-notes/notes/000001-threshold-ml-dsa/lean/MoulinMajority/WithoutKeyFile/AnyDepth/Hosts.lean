import MoulinMajority.AnyDepth.WideCaps
import MoulinMajority.WithoutKeyFile.AnyDepth.Statement
/-! # Without a key file: the figures of the combined claim with new ML-KEM keys for each committee

The specification draws new ML-KEM keys for each committee, so each honest party of each committee is a host of its own. The first
combined claim caps hosts at 2^20, which then caps the honest parties of all committees. The claim at each depth has no such cap and
gives the same two figures for 2^32 hosts. The step from the multi-user game of ML-KEM to one key then loses up to 2^71. -/
noncomputable section
namespace MoulinMajority.WithoutKeyFile.AnyDepth
open MoulinMajority.AnyDepth
open Classical Finset Shared.Games Moulin.Proof Common MoulinMajority.WithoutKeyFile.OnBytes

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
end MoulinMajority.WithoutKeyFile.AnyDepth
