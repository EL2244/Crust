import LowerBounds.Generic.Statement
/-! # The dispersed signer: keyed functions, and what is asked of the signature scheme -/
noncomputable section
namespace LowerBounds.Generic.Dispersed
open Classical Finset Common LowerBounds.Exact

/-! ## Keyed functions -/
section Keyed
variable {K X : Type} {Y : X → Type} [Fintype K] [Nonempty K] [∀ x, Fintype (Y x)] [∀ x, Nonempty (Y x)]
/-- The advantage against a pseudorandom function, whose range may depend on the input: the chance of a true result under
a uniform key, less that under a random function. For one range it is `Common.prf` (claim `IsPrf`). -/
def keyed (F : K → (x : X) → Y x) (D : Prog X Y Prop) : ℝ :=
  Env.closed.Pr (do let k ← sample (unif K); D.via fun x => pure (F k x)) - (Env.random fun x => unif (Y x)).Pr D
/-- The reduction for the key of party `i`, where the game `p` calls one function for each of `N` keys. The functions of
honest parties before `i` are random, that of `i` is the challenge, and all others are the real ones under drawn keys. -/
def toOne {N : ℕ} (F : K → (x : X) → Y x) (C : Finset (Fin N))
    (p : (Fin N → K) → Prog (Fin N × X) (fun x => Y x.2) Prop) (i : Fin N) : Prog X Y Prop := do
  let ks ← sample (unif (Fin N → K))
  aside (fun x : Fin N × X => unif (Y x.2)) ((p ks).via fun x =>
    if x.1 = i then call (R := Two Y fun x : Fin N × X => Y x.2) (.inl x.2)
    else if x.1 ∉ C ∧ x.1 < i then call (R := Two Y fun x : Fin N × X => Y x.2) (.inr x) else pure (F (ks x.1) x.2))
end Keyed
/-- For one range, `keyed` is the advantage of the same program in the common definition. -/
def IsPrf : Prop := ∀ (K X Y : Type) [Fintype K] [Nonempty K] [Fintype Y] [Nonempty Y] (F : K → X → Y)
    (D : Prog X (fun _ => Y) Prop),
  keyed F D = prf .closed (fun k x => pure (F k x)) (D.via fun x => call (R := Two _ fun _ => Y) (.inr x))

/-- On each path, the calls that `value` reads have at most `n` distinct values, those in `seen` included. -/
def Spans {Q α : Type} {R : Q → Type} (value : Q → Option Bytes) (n : ℕ) : Prog Q R α → Finset Bytes → Prop
  | .ret _, seen => #seen ≤ n
  | .draw _ k, seen => ∀ b, Spans value n (k b) seen
  | .ask x k, seen => ∀ r, Spans value n (k r) (seen ∪ (value x).toFinset)

/-! ## The signature scheme -/

/-- The scheme that signs and accepts only messages in a format. With the internal functions of FIPS 204 and the format of
Algorithm 2, it is Algorithms 2 and 3, with context and message written as `M'`. -/
def only (S : Signer) (formed : Bytes → Prop) : SigScheme Empty fun _ => Unit :=
  { S.Γ with
    sign := fun sk msg => if formed msg then S.Γ.sign sk msg else pure none
    verify := fun pk msg σ => (· ∧ formed msg) <$> S.Γ.verify pk msg σ }

/-- What the proof reads of the scheme beside its game: the verifier as a test on `μ`, a hash, and the inputs of the hash
that one run of the signer lists for the search for a collision. -/
structure Stock (S : Signer) where
  valid : S.Γ.PK → Bytes → S.Γ.Sig → Prop
  hash : Bytes → Bytes
  points : S.Γ.SK → S.Coins → Bytes → List Bytes
/-- The signer is hedged, the verifier reads the message through `μ` alone, and two runs on different coins with one
signature list two different inputs with one hash. -/
def Stock.Fits {S : Signer} (Λ : Stock S) : Prop := S.Hedged ∧
  (∀ pk msg σ, S.Γ.verify pk msg σ = pure (Λ.valid pk (S.rep pk msg) σ)) ∧
  ∀ sk c c' mu σ, c ≠ c' → S.signMu sk c mu = some σ → S.signMu sk c' mu = some σ →
    ∃ x ∈ Λ.points sk c mu ++ Λ.points sk c' mu, ∃ x' ∈ Λ.points sk c mu ++ Λ.points sk c' mu, x ≠ x' ∧ Λ.hash x = Λ.hash x'
/-- The first two different members of a list with one hash, if there are such. -/
def clash (hash : Bytes → Bytes) (l : List Bytes) : Bytes × Bytes :=
  ((l ×ˢ l).find? fun p => p.1 ≠ p.2 ∧ hash p.1 = hash p.2).getD ([], [])

/-- At ML-DSA-65 the hash is `H` cut to 64 bytes. A run lists `K ‖ rnd ‖ μ`, and the first input of ExpandMask in each
pass of the loop. -/
def stock (X : Fips204.Xof) (b : Fips204.Bound) : Stock (standard X b) where
  valid pk mu σ := Fips204.verifyMu Fips204.ml65 X b pk.1 mu σ = some true
  hash x := X.h x 64
  points sk rnd mu :=
    let seed := (Fips204.skDecode Fips204.ml65 sk).K ++ List.ofFn rnd ++ mu
    seed :: (List.range b.tries).map fun t => X.h seed 64 ++ Fips204.integerToBytes (5 * t) 2
/-- The format of Algorithm 2: a zero byte, the length of the context, the context and the message. -/
def Formatted (msg : Bytes) : Prop := ∃ ctx M : Bytes, ctx.length ≤ 255 ∧
  msg = Fips204.integerToBytes 0 1 ++ Fips204.integerToBytes ctx.length 1 ++ ctx ++ M
/-- **The tie to the interface.** On a context of at most 255 bytes, the string `M'` is in the format, and `only` signs by
Algorithm 2 on uniform `rnd` and verifies by Algorithm 3. -/
def IsInterface : Prop := ∀ (X : Fips204.Xof) (b : Fips204.Bound) (pk) (sk M ctx σ : Bytes), ctx.length ≤ 255 →
  let msg := Fips204.integerToBytes 0 1 ++ Fips204.integerToBytes ctx.length 1 ++ ctx ++ M
  Formatted msg ∧
  (only (standard X b) Formatted).sign sk msg = (do
    let rnd ← sample (unif (Fin 32 → Fin 256))
    pure (Fips204.sign Fips204.ml65 X b sk M ctx (List.ofFn rnd)).join) ∧
  (only (standard X b) Formatted).verify pk msg σ = pure (Fips204.verify Fips204.ml65 X b pk.1 M σ ctx = some (some true))
/-- **The tie to the game on raw strings.** A strong forger of `only` at the standard is one of the internal functions,
once it keeps back its requests that are not in the format. It asks no more often. -/
def ToRaw : Prop := ∀ (X : Fips204.Xof) (b : Fips204.Bound) (B : Fips204.Fixed.Forger),
  let B' : Fips204.Fixed.Forger := fun pk => (B pk).via fun
    | .inl e => e.elim
    | .inr msg => if Formatted msg then call (R := Two (fun _ : Empty => Unit) fun _ => Option Bytes) (.inr msg) else pure none
  (only (standard X b) Formatted).suf .closed B ≤ Fips204.Fixed.chance X b true false B' ∧
    ∀ pk n, (B pk).Calls Sum.isRight n → (B' pk).Calls Sum.isRight n
/-- **The standard fits**, for all fixed hash functions and loop bounds. Its verifier refuses 3,309 zero bytes. -/
def StandardFits : Prop := ∀ (X : Fips204.Xof) (b : Fips204.Bound), (stock X b).Fits ∧
  ∀ pk mu, ¬ (stock X b).valid pk mu (List.replicate 3309 0)

end LowerBounds.Generic.Dispersed
