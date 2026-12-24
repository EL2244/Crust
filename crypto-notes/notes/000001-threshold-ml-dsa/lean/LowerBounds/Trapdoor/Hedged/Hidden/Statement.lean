import LowerBounds.Trapdoor.Hedged.Statement
/-! # The trapdoor, for extractors that are owed beside the hedged signer

Part (iii) of `LowerBounds.Trapdoor.Statement` under the premises of `Hedged.Mldsa65Claim`: extraction and strong
unforgeability are read for the hedged signer, and completeness for uniform nonces. The conclusion is for the extractors
`plain (E j)` and for trials on signatures with uniform nonces, which a scheme that takes all valid signatures takes too.
The model of the hedged signer is that of `Hedged/Statement.lean`, and the set-up may ask the signer. No witness with a
short proof is written for this form. -/
noncomputable section
namespace LowerBounds.Trapdoor.Hedged
open Classical Function Common

/-- **Part (iii) at ML-DSA-65, from premises read for the hedged signer.** Let the signer give up after at most 1,024
attempts, let `a` bound the advantages of the written distinguishers, let all errors, with `2 (a + q² / 2^256)` for `q`
requests, sum to at most `2^-20`, and let the inner proof have at most the share `ρ ≤ 0.966` of its signatures' bits. Then for some private signer
every efficient decoder misses a signature on uniform nonces with chance over `0.9999 - 1.0345 ρ`, and the extractor's state decodes but for `2^-20`. -/
def Mldsa65TrapdoorClaim : Prop :=
  ∀ {u : ℕ} {K : Type} [Fintype K] [Nonempty K] (H : Bytes → Out) (expandA : Rho → Mat) (full : Bool) (L : ℕ)
    (F : K → (Fin 32 → Fin 256) × Bytes → Fin L → Retrieval.Block) (S : Merge (mldsa H expandA full L) u) [Fintype S.Y]
    [Nonempty S.Y] (C : Efficient S) (E : (j : Fin u) → Extractor (lift S (stock H expandA full L) F) j) (q : ℕ)
    (δ δ' φ a ρ : ℝ), L ≤ 1024 → C.Closed → (∀ j, C.extractor (plain (E j))) → 1 - δ ≤ S.accept S.honest →
    (∀ j B, C.attacker B → (lift S (stock H expandA full L) F).accept (blind (ν := stock H expandA full L) (F := F) B) - δ' ≤
      (E j).extract (blind (ν := stock H expandA full L) (F := F) B)) →
    (∀ B, C.forger B → (hedged (stock H expandA full L) F).suf Env.closed B ≤ φ) →
    (∀ j B, C.attacker B → (∀ z, ((extraction (E j) B).play z).Calls Sum.isRight q) ∧
      |(extraction (E j) B).advantage (stock H expandA full L) F| ≤ a) →
    (∀ B, C.forger B → (∀ pk, (B pk).Calls Sum.isRight q) ∧ |(forgery B).advantage (stock H expandA full L) F| ≤ a) →
    δ + δ' + φ + 2 * (a + q ^ 2 / 2 ^ 256) ≤ 1 / 2 ^ 20 → 0 < u → ρ ≤ 0.966 →
    Real.logb 2 (Fintype.card S.Y) ≤ ρ * 26472 * u →
    (∃ j, ∀ d, C.decoder j d → 0.9999 - 1.0345 * ρ < S.miss (plain (E j)).view j d) ∧
      ∀ j, (plain (E j)).missWithState ≤ 1 / 2 ^ 20

end LowerBounds.Trapdoor.Hedged
