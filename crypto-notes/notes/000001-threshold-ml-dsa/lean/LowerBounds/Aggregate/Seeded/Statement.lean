import LowerBounds.Aggregate.Uncapped.Statement
/-! # Keys from seeds, and the deterministic signer

FIPS 204 hashes a 32-byte seed `ξ` to the public seed `ρ`, the seed of the secret vectors and a stored seed `K`. To sign, it
hashes `K`, 32 bytes `rnd` and the digest `μ` to the nonce seed `ρ''`. `Size65` takes `rnd` fresh and private, and `K` may be
known to all. This file takes the other case: `rnd` may be known to all, as for the deterministic signer, where it is 0,
and `ξ` reaches its signer alone. Then `K` is private only while nobody finds `ξ` from `ρ`. So the hash of key generation is
a random oracle with counted calls, like the seed hash and the expansion of nonces.

In the standard both seed hashes are SHAKE256. Here one table answers both on tagged inputs, so they are independent
oracles. ExpandS and ExpandMask both hash 66 bytes, and part only while their seeds differ and nobody calls the seed of
ExpandS. No term counts this chance of about `N (N + R) 2^-512`. An answer has three parts. At a key seed
`ξ` the first part is the *key part* (for ML-DSA, `ρ` and the secret vectors) and the second is `K`. At `(K, rnd, μ)` the third
part is `ρ''`. The parts that the signer does not use are further random values, which a scheme may read or ignore.

Set-up reads all key parts, so it knows all secret vectors, but neither `ξ` nor `K`. Each key signs once in its life, as far as
set-up and verifier see, so a long-lived deterministic key is not covered. The value `rnd` is fixed before the message. A
signer that tries several values and keeps one lies outside, and gains about the logarithm of its tries. The claims say
that this signer has private nonces up to the same error as the hedged one, and that the bound of `Size65` holds for
it, with a cap on attempts or past one. All calls are classical. -/
noncomputable section
namespace LowerBounds.Aggregate
open Classical Function Finset LowerBounds.Oracle

/-- An aggregation scheme for signers whose keys come from seeds. The type `K` holds keys. Key seeds `ξ` and stored seeds lie in `Z`, key parts in
`Kp`, the values `rnd` in `Rn` and nonce seeds in `B`. The *world* is a key part for each signer and the further coins `Ω`.
The other fields are those of `Scheme`. -/
structure Seeded (K Y W C S M D Kp Z Rn B : Type) (N L : ℕ) where
  (Ω St Pub R : Type)
  [finΩ : Fintype Ω] [neΩ : Nonempty Ω] [finR : Fintype R] [neR : Nonempty R]
  key : (Fin N → Kp) × Ω → Fin N → K
  /-- The value `rnd` of each signer. It may be any function of the world: 0 for the deterministic signer, or fresh bytes among
  the further coins, which a scheme may leave unread, for the hedged one. -/
  rnd : (Fin N → Kp) × Ω → Fin N → Rn
  digest : (Fin N → Kp) × Ω → Fin N → M → D
  msg : (Fin N → Kp) × Ω → Fin N → M
  setup : (Fin N → Kp) × Ω → Alg3 (D × W) C (Z ⊕ Z × Rn × D) ((Kp × Z) × B) (B × Fin L) Y St
  shown : St → Pub
  agg : Pub → R → (Fin N → Option S) → Alg3 (D × W) C (Z ⊕ Z × Rn × D) ((Kp × Z) × B) (B × Fin L) Y (List Bool)
  ver : St → List Bool → Alg3 (D × W) C (Z ⊕ Z × Rn × D) ((Kp × Z) × B) (B × Fin L) Y Bool
  named : St → List Bool → Finset (Fin N)

attribute [instance] Seeded.finΩ Seeded.neΩ Seeded.finR Seeded.neR

namespace Seeded
variable {K P Y W C S M D F Kp Z Rn B : Type} {N L : ℕ} [Fintype Y] [Fintype D] [Fintype Kp] [Fintype Z] [Fintype Rn]
  [Fintype B] [Nonempty Y] [Nonempty Kp] [Nonempty Z] [Nonempty B]
  (G : Signer K P Y W C S) (A : Seeded K Y W C S M D Kp Z Rn B N L) (pick : F → M)

/-- The same scheme with the tables of the seed hashes and of the expansion among its coins. In its games key parts are
uniform and nonces are private. -/
def scheme : Scheme K W C S M D N where
  Ω := ((Fin N → Kp) × A.Ω) × (Z ⊕ Z × Rn × D → (Kp × Z) × B) × (B × Fin L → Y)
  St := A.St × (Z ⊕ Z × Rn × D → (Kp × Z) × B) × (B × Fin L → Y)
  Pub := A.Pub × (Z ⊕ Z × Rn × D → (Kp × Z) × B) × (B × Fin L → Y)
  R := A.R
  key ω := A.key ω.1
  digest ω := A.digest ω.1
  msg ω := A.msg ω.1
  setup ω := (A.setup ω.1).fix ω.2 (·, ω.2)
  shown st := (A.shown st.1, st.2)
  agg p r σ := (A.agg p.1 r σ).fix p.2 id
  ver st a := (A.ver st.1 a).fix st.2 id
  named st a := A.named st.1 a

/-- The coins of `scheme`. -/
abbrev Game (F : Type) := Coins A.scheme.Ω (D × W) C A.scheme.R Y F N L

/-- **Key generation.** The coins in which signer `j` has the key part that its seed `ξ j` gives. Of an answer, `.1.1` is the key
part, `.1.2` the stored seed and `.2` the nonce seed. -/
def keyed (z : A.Game F) (ξ : Fin N → Z) : A.Game F :=
  { z with ω := ((fun j => (z.ω.2.1 (.inl (ξ j))).1.1, z.ω.1.2), z.ω.2) }
/-- **Nonces.** The coins in which signer `j` derives its nonces from its stored seed `K`, its value `rnd` and the digest
`d j` that it signs. -/
def derive (z : A.Game F) (ξ : Fin N → Z) (d : Fin N → D) : A.Game F :=
  { z with ys := fun j i => z.ω.2.2 ((z.ω.2.1 (.inr ((z.ω.2.1 (.inl (ξ j))).1.2, A.rnd z.ω.1 j, d j))).2, i) }
/-- The coins of the honest run: all sign their listed digests. -/
def honest (p : A.Game F × (Fin N → Z)) : A.Game F :=
  A.derive (A.keyed p.1 p.2) p.2 (A.scheme.mu (A.keyed p.1 p.2).ω)
/-- The coins of the framing game: signer `j` signs the digest of the party's message in place of its listed one. -/
def framing (j : Fin N) (p : A.Game F × (Fin N → Z)) : A.Game F :=
  A.derive (A.keyed p.1 p.2) p.2
    (update (A.scheme.mu (A.keyed p.1 p.2).ω) j (A.scheme.digest (A.keyed p.1 p.2).ω j (pick p.1.f)))

/-- All calls to the seed hashes and the expansion when the aggregator gets `σ` and sees the challenge oracle `H'`. -/
def allReads (ω : (Fin N → Kp) × A.Ω) (tb : (Z ⊕ Z × Rn × D → (Kp × Z) × B) × (B × Fin L → Y)) (H H' : D × W → C)
    (r : A.R) (σ : Fin N → Option S) : List ((Z ⊕ Z × Rn × D) ⊕ B × Fin L) :=
  let st := (A.setup ω).eval H tb
  (A.setup ω).reads H tb ++ (A.agg (A.shown st) r σ).reads H' tb ++ (A.ver st ((A.agg (A.shown st) r σ).eval H' tb)).reads H tb
/-- After a true set-up, and for any signatures and answers that the aggregator gets, set-up, aggregator and verifier
make at most `R` such calls, those to the hash of key generation among them. -/
def Reads (R : ℕ) : Prop := ∀ ω tb H H' r σ, (A.allReads ω tb H H' r σ).length ≤ R

variable [Fintype W] [Fintype C] [Fintype F]
/-- The two games of `Scheme.Sound`, played with keys and nonces that come from fresh uniform seeds `ξ`. -/
structure Sound (T Q QV len : ℕ) (δ ε : ℝ) : Prop where
  complete : 1 - δ ≤ Pr fun p : A.Game F × (Fin N → Z) => A.scheme.Succeeds G T Q QV len (A.honest p)
  unframed : ∀ j, (Pr fun p : A.Game F × (Fin N → Z) => A.scheme.Framed G pick j (A.framing pick j p)) ≤ ε

/-- The same games past a cap. A signer whose `L` attempts on a digest all fail returns what the rule `more` gives, which may
read all coins and all seeds. -/
structure SoundUncapped (more : A.Game F × (Fin N → Z) → Fin N → D → Option S) (T Q QV len : ℕ) (δ ε : ℝ) : Prop where
  complete : 1 - δ ≤ Pr fun p : A.Game F × (Fin N → Z) =>
    let z := A.honest p
    A.scheme.SucceedsOn T Q QV len (fun j => (A.scheme.sigs G z j).or (more p j (A.scheme.mu z.ω j))) z
  unframed : ∀ j, (Pr fun p : A.Game F × (Fin N → Z) =>
    let z := A.framing pick j p
    let d := A.scheme.digest z.ω j (pick z.f)
    A.scheme.FramedOn G pick j ((A.scheme.sigOn G z j d).or (more p j d))
      (fun i => (A.scheme.sigs G z i).or (more p i (A.scheme.mu z.ω i))) z) ≤ ε
end Seeded

/-- **Nonces from a private key seed are private.** With `R` calls to the seed hashes and the expansion in all, both errors
grow by at most `ζ = N (N + R) (1/|Z| + 1/|B|)` when keys and nonces from seeds are replaced by uniform key parts and private
nonces. This is the error of `Hedging`. -/
def Seeding : Prop :=
  ∀ {K P Y W C S M D F Kp Z Rn B : Type} [Fintype Y] [Fintype D] [Fintype Kp] [Fintype Z] [Fintype Rn] [Fintype B]
    [Fintype W] [Fintype C] [Fintype F] [Nonempty Y] [Nonempty Kp] [Nonempty Z] [Nonempty B] [Nonempty C] [Nonempty F]
    {N L : ℕ} (G : Signer K P Y W C S) (A : Seeded K Y W C S M D Kp Z Rn B N L) (pick : F → M) (R T Q QV len : ℕ)
    (δ ε : ℝ), A.Reads R → A.Sound G pick T Q QV len δ ε →
    let ζ : ℝ := N * (N + R) * (1 / Fintype.card Z + 1 / Fintype.card B)
    A.scheme.Sound G pick L T Q QV len (δ + ζ) (ε + ζ)

namespace MLDSA
open Common

/-- The key part of ML-DSA-65: the seed `ρ` and the two secret vectors. The hash of key generation and ExpandS count as one
oracle, so the seed between them is left out. -/
abbrev KeyPart := Rho × Vec 5 (Fin 9) × Vec 6 (Fin 9)
/-- The tables of the uncounted hashes: ExpandA, the stream of SampleInBall and the two digests. -/
abbrev Tables (M : Type) := (Rho → Mat) × (Seed → Out) × (Rho × Vec 6 (Fin 1024) → Dig) × (Dig × M → Dig)
/-- The world of `Size65` that key parts and tables make. -/
def World.of {N : ℕ} {M : Type} (k : Fin N → KeyPart) (t : Tables M) : World N M :=
  ⟨fun j => (k j).1, fun j => (k j).2.1, fun j => (k j).2.2, t.1, t.2.1, t.2.2.1, t.2.2.2⟩

/-- An aggregation scheme for ML-DSA-65 with keys from seeds. The values `ξ`, `K` and `rnd` have 32 bytes, and `ρ''` has 64. -/
abbrev SeededDesign (M : Type) (N L : ℕ) := Seeded Key Nonce W1 Seed Signature M Dig KeyPart Rho Rho Dig N L

/-- The further coins are uniform tables and any others, and the list of messages is fixed ahead. -/
structure StockSeeded {M Ω₀ : Type} {N L : ℕ} (A : SeededDesign M N L) (e : A.Ω ≃ Tables M × Ω₀) : Prop where
  key : ∀ ω, A.key ω = (World.of ω.1 (e ω.2).1).key
  digest : ∀ ω, A.digest ω = (World.of ω.1 (e ω.2).1).digest
  msg : ∀ ω ω', A.msg ω = A.msg ω'

/-- **The bound of `Size65` for keys from seeds and any `rnd` that the world fixes,** with the same `p`. Here `R` also counts the calls to the hash of
key generation. -/
def Size65Seeded : Prop :=
  ∀ {M Ω₀ : Type} [Fintype M] {N L : ℕ} (A : SeededDesign M N L) (e : A.Ω ≃ Tables M × Ω₀) (pick : Rho → M)
    (T Q QV R len : ℕ) (δ ε : ℝ), 0 < T → L ≤ 13107 → Injective pick → StockSeeded A e →
    A.Reads R → A.Sound signer pick T Q QV len δ ε →
    let p := 1 - δ - N * (ε + 1 / 2 ^ 54) - N * (N + 3) * (N + Q + R) / 2 ^ 255
    0 < p → Long T QV len 6140 p ∧
      (1 / 8 ≤ p → (QV = T → 8 * 767 * T ≤ len) ∧ (QV ≤ 2 ^ 64 * T → 8 * 759 * T ≤ len))

/-- **The same past a cap,** for signers that make `L ≤ 13107` attempts and then go on by any rule, with `p` lowered by
`N (81/82)^L` as in `Size65Uncapped`. At `L = 814` this is void from `N = 21,761` on, and `Sharp/Statement.lean` has the term
`N (14/15)^L`. -/
def Size65SeededUncapped : Prop :=
  ∀ {M Ω₀ : Type} [Fintype M] {N L : ℕ} (A : SeededDesign M N L) (e : A.Ω ≃ Tables M × Ω₀) (pick : Rho → M)
    (more : A.Game Rho × (Fin N → Rho) → Fin N → Dig → Option Signature)
    (T Q QV R len : ℕ) (δ ε : ℝ), 0 < T → L ≤ 13107 → Injective pick → StockSeeded A e →
    A.Reads R → A.SoundUncapped signer pick more T Q QV len δ ε →
    let p := 1 - δ - N * (81 / 82) ^ L - N * (ε + 1 / 2 ^ 54) - N * (N + 3) * (N + Q + R) / 2 ^ 255
    0 < p → Long T QV len 6140 p ∧
      (1 / 8 ≤ p → (QV = T → 8 * 767 * T ≤ len) ∧ (QV ≤ 2 ^ 64 * T → 8 * 759 * T ≤ len))
end MLDSA
end LowerBounds.Aggregate
