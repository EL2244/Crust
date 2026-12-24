import LowerBounds.Aggregate.History.Statement
import LowerBounds.Aggregate.Seeded.Statement
/-! # The size bound for a deterministic key that has signed before

Votes on a chain are often signed by the deterministic signer, under keys that sign at each height, on messages that depend on
the keys and on earlier signatures. Here keys come from private seeds `ξ`, as in `Seeded/Statement.lean`, and set-up picks the
list of messages, as in `History/Statement.lean`. Set-up knows all secret vectors, but neither `ξ` nor the stored seed `K`. To play
the history it has one more call: for a signer `j` and a digest `μ` it gets the answer of the seed hash at `(K, rnd, μ)`, whose third
part is the nonce seed `ρ''` of `j` on `μ`. With it set-up can form the signature of `j` on `μ`, so the call gives at least what a
signing request gives. Aggregator and verifier have no such call.

The premise is that a listed digest is new: except with chance `κ`, no two listed digests agree and set-up has not asked signer
`j` for the digest listed for `j`. A vote that was sent before set-up ended is outside, and the bound fails for it
(`Control.lean`). The value `rnd` of a signer is the same at each message, 0 for the deterministic signer. Each signer has a cap and a
matrix of its own, and all calls are classical. The limit `R` counts the calls to signers too. The message of the framing party may share a part with the
listed one, such as the domain, view and parent of a vote, so it can be a message that the key would sign. What `History/Statement.lean` says
of framing and of the verifier's state holds here as well. -/
noncomputable section
namespace LowerBounds.Aggregate
open Classical Function Finset LowerBounds.Oracle

/-- The tables that set-up calls besides the challenge hash. The first answers the two seed hashes on the left, and the calls
`(j, μ)` to signers on the right. The second is the expansion of nonces. -/
abbrev Served (Y D Kp Z Rn B : Type) (N L : ℕ) :=
  ((Z ⊕ Z × Rn × D) ⊕ Fin N × D → (Kp × Z) × B) × (B × Fin L → Y)
/-- The part of the tables that aggregator and verifier call. -/
abbrev Served.hashes {Y D Kp Z Rn B : Type} {N L : ℕ} (tb : Served Y D Kp Z Rn B N L) :
    (Z ⊕ Z × Rn × D → (Kp × Z) × B) × (B × Fin L → Y) := (fun u => tb.1 (.inl u), tb.2)

/-- An aggregation scheme for signers with lasting keys from seeds. The fields are those of `Seeded`, but set-up may call the
signers, and its state gives the list of messages. -/
structure Lasting (K Y W C S M D Kp Z Rn B : Type) (N L : ℕ) where
  (Ω St Pub R : Type)
  [finΩ : Fintype Ω] [neΩ : Nonempty Ω] [finR : Fintype R] [neR : Nonempty R]
  key : (Fin N → Kp) × Ω → Fin N → K
  rnd : (Fin N → Kp) × Ω → Fin N → Rn
  digest : (Fin N → Kp) × Ω → Fin N → M → D
  setup : (Fin N → Kp) × Ω → Alg3 (D × W) C ((Z ⊕ Z × Rn × D) ⊕ Fin N × D) ((Kp × Z) × B) (B × Fin L) Y St
  list : St → Fin N → M
  shown : St → Pub
  agg : Pub → R → (Fin N → Option S) → Alg3 (D × W) C (Z ⊕ Z × Rn × D) ((Kp × Z) × B) (B × Fin L) Y (List Bool)
  ver : St → List Bool → Alg3 (D × W) C (Z ⊕ Z × Rn × D) ((Kp × Z) × B) (B × Fin L) Y Bool
  named : St → List Bool → Finset (Fin N)

attribute [instance] Lasting.finΩ Lasting.neΩ Lasting.finR Lasting.neR

namespace Lasting
variable {K P Y W C S M D F Kp Z Rn B : Type} {N L : ℕ} [Fintype Y] [Fintype D] [Fintype Kp] [Fintype Z] [Fintype Rn]
  [Fintype B] [Nonempty Y] [Nonempty Kp] [Nonempty Z] [Nonempty B] [Nonempty M]
  (G : Signer K P Y W C S) (A : Lasting K Y W C S M D Kp Z Rn B N L) (pick : A.St → Fin N → F → M)

/-- The same scheme with the tables among its coins. Each game puts the list of its run in place of `msg`. -/
def scheme : Scheme K W C S M D N where
  Ω := ((Fin N → Kp) × A.Ω) × Served Y D Kp Z Rn B N L
  St := A.St × Served Y D Kp Z Rn B N L
  Pub := A.Pub × Served Y D Kp Z Rn B N L
  R := A.R
  key ω := A.key ω.1
  digest ω := A.digest ω.1
  msg _ _ := Classical.arbitrary M
  setup ω := (A.setup ω.1).fix ω.2 (·, ω.2)
  shown st := (A.shown st.1, st.2)
  agg p r σ := (A.agg p.1 r σ).fix p.2.hashes id
  ver st a := (A.ver st.1 a).fix st.2.hashes id
  named st a := A.named st.1 a

/-- The coins of `scheme`. -/
abbrev Game (F : Type) := Coins A.scheme.Ω (D × W) C A.scheme.R Y F N L

/-- **Key generation.** The coins in which signer `j` has the key part that its seed `ξ j` gives, and answers a call `(j, μ)` by the
seed hash at its stored seed, its value `rnd` and `μ`. Of an answer, `.1.1` is the key part, `.1.2` the stored seed and `.2` the nonce seed. -/
def keyed (z : A.Game F) (ξ : Fin N → Z) : A.Game F :=
  let t := z.ω.2.hashes.1
  let ω : (Fin N → Kp) × A.Ω := (fun j => (t (.inl (ξ j))).1.1, z.ω.1.2)
  { z with ω := (ω, Sum.elim t fun x => t (.inr ((t (.inl (ξ x.1))).1.2, A.rnd ω x.1, x.2)), z.ω.2.2) }
/-- **Nonces.** The coins in which signer `j` expands its nonces from its nonce seed on the digest `d j` that it signs. -/
def derive (z : A.Game F) (d : Fin N → D) : A.Game F :=
  { z with ys := fun j i => z.ω.2.2 ((z.ω.2.1 (.inr (j, d j))).2, i) }
/-- The list of a run. -/
def after (z : A.Game F) : Fin N → M := A.list (A.scheme.st z).1
/-- The messages among which the framing party picks for signer `j`. They may read the state after set-up. -/
def aim (z : A.Game F) (j : Fin N) : F → M := pick (A.scheme.st z).1 j
/-- The listed digests. -/
def mu (z : A.Game F) (j : Fin N) : D := A.digest z.ω.1 j (A.after z j)
/-- Two listed digests agree, or set-up has asked a signer for its listed digest. -/
def Old (z : A.Game F) : Prop :=
  ¬ Injective (A.mu z) ∨ ∃ j, .inl (.inr (j, A.mu z j)) ∈ (A.setup z.ω.1).reads z.H z.ω.2

/-- All calls to the seed hashes, the signers and the expansion when the aggregator gets `σ` and sees the challenge oracle `H'`. -/
def allReads (ω : (Fin N → Kp) × A.Ω) (tb : Served Y D Kp Z Rn B N L) (H H' : D × W → C) (r : A.R)
    (σ : Fin N → Option S) : List (((Z ⊕ Z × Rn × D) ⊕ Fin N × D) ⊕ B × Fin L) :=
  let st := (A.setup ω).eval H tb
  (A.setup ω).reads H tb ++ ((A.agg (A.shown st) r σ).reads H' tb.hashes ++
    (A.ver st ((A.agg (A.shown st) r σ).eval H' tb.hashes)).reads H tb.hashes).map (Sum.map .inl id)
/-- Set-up, aggregator and verifier make at most `R` such calls. -/
def Reads (R : ℕ) : Prop := ∀ ω tb H H' r σ, (A.allReads ω tb H H' r σ).length ≤ R

variable [Fintype W] [Fintype C] [Fintype F]
/-- The two games of `Scheme.Sound` on the list and the framing messages that the state gives, with keys and nonces from fresh uniform seeds `ξ`, and the chance
that a listed digest is not new. -/
structure Sound (T Q QV len : ℕ) (δ ε κ : ℝ) : Prop where
  complete : 1 - δ ≤ Pr fun p : A.Game F × (Fin N → Z) =>
    let z := A.keyed p.1 p.2
    (A.scheme.listed (A.after z)).Succeeds G T Q QV len (A.derive z (A.mu z))
  unframed : ∀ j, (Pr fun p : A.Game F × (Fin N → Z) =>
    let z := A.keyed p.1 p.2
    (A.scheme.listed (A.after z)).Framed G (A.aim pick z j) j
      (A.derive z (update (A.mu z) j (A.digest z.ω.1 j (A.aim pick z j z.f))))) ≤ ε
  new : (Pr fun p : A.Game F × (Fin N → Z) => A.Old (A.keyed p.1 p.2)) ≤ κ
end Lasting

namespace MLDSA
open Common

/-- An aggregation scheme for ML-DSA-65 with lasting keys from seeds. The values `ξ`, `K` and `rnd` have 32 bytes, and `ρ''` has 64. -/
abbrev LastingDesign (M : Type) (N L : ℕ) := Lasting Key Nonce W1 Seed Signature M Dig KeyPart Rho Rho Dig N L

/-- The further coins are uniform tables and any others. -/
structure StockLasting {M Ω₀ : Type} {N L : ℕ} (A : LastingDesign M N L) (e : A.Ω ≃ Tables M × Ω₀) : Prop where
  key : ∀ ω, A.key ω = (World.of ω.1 (e ω.2).1).key
  digest : ∀ ω, A.digest ω = (World.of ω.1 (e ω.2).1).digest

/-- **Size of an aggregate of deterministic ML-DSA-65 signatures after a history.** The framing party picks among `2^256` messages
`pick x f`, in a family `x` out of at most `2^1024` that the state names for each signer. Let
`p = 1 - δ - (N + 2) κ - N(ε + 2^-54) - N(4N + 8)(N + Q + R) 2^-253` be positive. Then the conclusion of `Size65` holds: 767 bytes
a named signer at one call each and `p ≥ 1/8`. -/
def Size65Lasting : Prop :=
  ∀ {M Ω₀ X : Type} [Fintype M] [Nonempty M] [Fintype X] {N L : ℕ} (A : LastingDesign M N L) (e : A.Ω ≃ Tables M × Ω₀)
    (pick : X → Rho → M) (family : A.St → Fin N → X) (T Q QV R len : ℕ) (δ ε κ : ℝ), 0 < T → L ≤ 13107 →
    Fintype.card X ≤ 2 ^ 1024 → (∀ x, Injective (pick x)) → StockLasting A e →
    A.Reads R → A.Sound signer (fun st j => pick (family st j)) T Q QV len δ ε κ →
    let p := 1 - δ - (N + 2) * κ - N * (ε + 1 / 2 ^ 54) - N * (4 * N + 8) * (N + Q + R) / 2 ^ 253
    0 < p → Long T QV len 6140 p ∧
      (1 / 8 ≤ p → (QV = T → 8 * 767 * T ≤ len) ∧ (QV ≤ 2 ^ 64 * T → 8 * 759 * T ≤ len))
end MLDSA
end LowerBounds.Aggregate
