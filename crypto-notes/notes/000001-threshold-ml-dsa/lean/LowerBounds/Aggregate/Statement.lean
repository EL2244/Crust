import LowerBounds.Common.Oracle
/-! # How short can an aggregate of finished signatures be?

This file states the lower bound for an abstract Fiat-Shamir signer with aborts. The file `Statement/MLDSA.lean` puts
ML-DSA-65 in its place.

The challenge hash is a random oracle `H` on points `(μ, w₁)`. Each of `N` signers signs one message. An aggregator
with no secret turns the signatures into a string of at most `len` bits that names `T` or more of the signers, and a
verifier accepts or rejects it. All
other hash functions, all keys and all coins of set-up and verifier lie in one value `ω`, which set-up and verifier
may read in full and at no cost. Running time is not bounded. Only calls to `H` are counted.

The claims say: if honest aggregates are accepted, and one explicit cheap party cannot frame a signer, then the verifier
calls `H` at the point of each named signer, and the aggregate is about as long as their `T` values `w₁`.

Here nonces are uniform and reach the signer alone. `Statement/Hedged.lean` prices the step to the hedged signer of
FIPS 204, which derives them by hashing fresh random bytes. A deterministic signer whose seed the verifier holds is not
covered, and the bound fails for it. The other ways out also leave the model: a proof that evaluates the hash inside its
circuit, an aggregator with a secret, signers who sign again, a verifier that got the values `w₁` ahead, and a certificate
that shows by a sample that some `T` signed. The premise on framing asks for more: each named signer did sign. -/
noncomputable section
namespace LowerBounds.Aggregate
open Classical Function Finset LowerBounds.Oracle

/-- The probability of an event under a uniform choice from a finite type. It is `LowerBounds.Oracle.pr` by definition. -/
def Pr {Ω : Type} [Fintype Ω] (E : Ω → Prop) : ℝ := (univ.filter E).card / Fintype.card Ω

/-- A deterministic program that calls an oracle `X → Y`. Its coins, if any, are part of its input. -/
abbrev Alg (X Y O : Type) := Tree Unit X Y O

/-- The points at which the program calls the oracle `H`, in order. -/
def asked {X Y O : Type} (H : X → Y) (p : Alg X Y O) : List X := (p.tr H).map Prod.fst

/-! ## The signer -/

/-- Fiat-Shamir with aborts, where only the call of `H` reads the message. A key of `K` holds the secret key and the tables of all hash functions other than `H`,
and `P` is its public part. `Y` holds nonces, `W` the values `w₁`, `C` the answers of `H`, and `S` signatures. -/
structure Signer (K P Y W C S : Type) where
  pub : K → P
  /-- The value `w₁` that a nonce gives. -/
  commit : K → Y → W
  /-- The signature that a nonce and an answer of `H` give, or `none` if the attempt is rejected. -/
  respond : K → Y → C → Option S
  /-- The value `w₁` that the ordinary verifier recomputes from the public key and the signature. -/
  point : P → S → W
  /-- The answer of `H` that the signature carries. -/
  hash : S → C
  correct : ∀ k y c s, respond k y c = some s → point (pub k) s = commit k y ∧ hash s = c

/-- The first entry that is not `none`. -/
def first {S : Type} : {L : ℕ} → (Fin L → Option S) → Option S
  | 0, _ => none
  | _ + 1, a => (a 0).or (first fun i => a i.succ)

namespace Signer
variable {K P Y W C S : Type} (G : Signer K P Y W C S)

/-- One attempt, where `h` is the oracle `H(μ, ·)` for the digest `μ` that is signed. -/
def attempt (k : K) (h : W → C) (y : Y) : Option S := G.respond k y (h (G.commit k y))
/-- Signing with the nonces `ys`: the first attempt that passes, among at most `L`. -/
def sign {L : ℕ} (k : K) (h : W → C) (ys : Fin L → Y) : Option S := first fun i => G.attempt k h (ys i)
variable [Fintype Y]
/-- The probability that a uniform nonce gives the value `x`. -/
def mass (k : K) (x : W) : ℝ := Pr fun y => G.commit k y = x
/-- The probability that an attempt on a uniform nonce passes. -/
def rate (k : K) (h : W → C) : ℝ := Pr fun y => (G.attempt k h y).isSome
/-- The probability that signing with at most `L` attempts returns a signature whose value `w₁` is `x`. -/
def returns (L : ℕ) (k : K) (h : W → C) (x : W) : ℝ :=
  Pr fun ys : Fin L → Y => ∃ s, G.sign k h ys = some s ∧ G.point (G.pub k) s = x
end Signer

/-! ## The scheme -/

/-- An aggregation scheme for `N` signers, with messages in `M` and digests `μ` in `D`. -/
structure Scheme (K W C S M D : Type) (N : ℕ) where
  /-- All coins other than `H`, the nonces and the aggregator's coins: keys, other hash functions, set-up. -/
  Ω : Type
  /-- What set-up and registration hand to the verifier. It may hold secrets, the signing keys among them. -/
  St : Type
  /-- The public part of it, which is all that the aggregator gets besides the signatures. -/
  Pub : Type
  /-- The aggregator's own coins. -/
  R : Type
  [finΩ : Fintype Ω] [neΩ : Nonempty Ω] [finR : Fintype R] [neR : Nonempty R]
  key : Ω → Fin N → K
  /-- The digest `μ` of a message under a signer's key. Anyone can compute it. -/
  digest : Ω → Fin N → M → D
  /-- The list of messages. It may depend on the keys and on the other hash functions. -/
  msg : Ω → Fin N → M
  setup : Ω → Alg (D × W) C St
  shown : St → Pub
  /-- A signer whose attempts all failed hands in `none`. -/
  agg : Pub → R → (Fin N → Option S) → Alg (D × W) C (List Bool)
  ver : St → List Bool → Alg (D × W) C Bool
  /-- The signers that an aggregate names. The aggregator may choose them once it has seen the signatures, as for a quorum
  certificate, and what names them counts in the length. Reading the set takes no call, and writing it out costs at most
  `N` bits. A scheme for a fixed list names all signers. -/
  named : St → List Bool → Finset (Fin N)

attribute [instance] Scheme.finΩ Scheme.neΩ Scheme.finR Scheme.neR

/-- The coins of one experiment, all uniform and independent. The nonces `ys` reach the signers alone: this is the
first property of the signer, **private nonces**, which hedged signing gives. The value `f` serves the framing party to pick its message. -/
structure Coins (Ω X C R Y F : Type) (N L : ℕ) where
  (ω : Ω) (H : X → C) (r : R) (ys : Fin N → Fin L → Y) (f : F)

instance {Ω X C R Y F : Type} {N L : ℕ} [Fintype Ω] [Fintype X] [Fintype C] [Fintype R] [Fintype Y] [Fintype F] :
    Fintype (Coins Ω X C R Y F N L) :=
  .ofEquiv (Ω × (X → C) × R × (Fin N → Fin L → Y) × F)
    ⟨fun z => ⟨z.1, z.2.1, z.2.2.1, z.2.2.2.1, z.2.2.2.2⟩, fun z => (z.ω, z.H, z.r, z.ys, z.f), fun _ => rfl, fun _ => rfl⟩

namespace Scheme
variable {K P Y W C S M D F : Type} {N L : ℕ} (G : Signer K P Y W C S) (A : Scheme K W C S M D N) (pick : F → M)

/-- The digest that signer `j` signs in an honest run. -/
def mu (ω : A.Ω) (j : Fin N) : D := A.digest ω j (A.msg ω j)
/-- The signature of signer `j` on the digest `d`. -/
def sigOn (z : Coins A.Ω (D × W) C A.R Y F N L) (j : Fin N) (d : D) : Option S :=
  G.sign (A.key z.ω j) (fun w => z.H (d, w)) (z.ys j)
/-- The signatures of an honest run. -/
def sigs (z : Coins A.Ω (D × W) C A.R Y F N L) (j : Fin N) : Option S := A.sigOn G z j (A.mu z.ω j)

/-- The state after set-up. -/
def st (z : Coins A.Ω (D × W) C A.R Y F N L) : A.St := (A.setup z.ω).run z.H
/-- The aggregate of the signatures `σ`. -/
def out (z : Coins A.Ω (D × W) C A.R Y F N L) (σ : Fin N → Option S) : List Bool :=
  (A.agg (A.shown (A.st z)) z.r σ).run z.H
/-- The verifier's calls on that aggregate. -/
def vq (z : Coins A.Ω (D × W) C A.R Y F N L) (σ : Fin N → Option S) : List (D × W) :=
  asked z.H (A.ver (A.st z) (A.out z σ))
/-- All calls of set-up, aggregator and verifier. -/
def trace (z : Coins A.Ω (D × W) C A.R Y F N L) (σ : Fin N → Option S) : List (D × W) :=
  asked z.H (A.setup z.ω) ++ asked z.H (A.agg (A.shown (A.st z)) z.r σ) ++ A.vq z σ

/-- All named signers sign, and the verifier accepts the aggregate. -/
def Accepts (z : Coins A.Ω (D × W) C A.R Y F N L) : Prop :=
  (∀ j ∈ A.named (A.st z) (A.out z (A.sigs G z)), (A.sigs G z j).isSome) ∧
    (A.ver (A.st z) (A.out z (A.sigs G z))).run z.H = true
/-- The honest run succeeds within limits: it is accepted, it names at least `T` signers, set-up, aggregator and verifier
make at most `Q` calls in all, the verifier makes at most `QV` of them, and the aggregate has at most `len` bits. A run that passes a limit counts as a
failure, so the scheme itself need keep no limit. -/
def Succeeds (T Q QV len : ℕ) (z : Coins A.Ω (D × W) C A.R Y F N L) : Prop :=
  A.Accepts G z ∧ (A.trace z (A.sigs G z)).length ≤ Q ∧ (A.vq z (A.sigs G z)).length ≤ QV ∧
    (A.out z (A.sigs G z)).length ≤ len ∧ T ≤ (A.named (A.st z) (A.out z (A.sigs G z))).card
/-- In the honest run the aggregate names signer `j`, and the verifier does not call `H` at its point `(μⱼ, w₁)`. -/
def Miss (z : Coins A.Ω (D × W) C A.R Y F N L) (j : Fin N) : Prop :=
  j ∈ A.named (A.st z) (A.out z (A.sigs G z)) ∧
    ∃ s, A.sigs G z j = some s ∧ (A.mu z.ω j, G.point (G.pub (A.key z.ω j)) s) ∉ A.vq z (A.sigs G z)

/-- **The framing party** wins against signer `j`. It picks the message `pick f` and gets the signature `s` of `j` on
it, and `j` signs nothing else. It runs the aggregator once, with `s` in place `j`, and passes the aggregator's calls
on to `H`, but answers the call at `(μⱼ, w₁)` by the hash value inside `s`. Here `μⱼ` is the digest of the listed
message, and `w₁` is recomputed from `s`. It wins if the verifier, on the true `H`, accepts an aggregate that names `j`. -/
def Framed (j : Fin N) (z : Coins A.Ω (D × W) C A.R Y F N L) : Prop :=
  let st := (A.setup z.ω).run z.H
  ∃ s, A.sigOn G z j (A.digest z.ω j (pick z.f)) = some s ∧ pick z.f ≠ A.msg z.ω j ∧
    let H' := update z.H (A.mu z.ω j, G.point (G.pub (A.key z.ω j)) s) (G.hash s)
    let a := (A.agg (A.shown st) z.r (update (A.sigs G z) j (some s))).run H'
    (A.ver st a).run z.H = true ∧ j ∈ A.named st a

variable [Fintype Y] [Fintype W] [Fintype C] [Fintype D] [Fintype F]

/-- With at most `L` attempts a signer, the honest run fails with probability at most `δ`, and the framing party wins
against each signer with probability at most `ε`. -/
structure Sound (L T Q QV len : ℕ) (δ ε : ℝ) : Prop where
  complete : 1 - δ ≤ Pr fun z : Coins A.Ω (D × W) C A.R Y F N L => A.Succeeds G T Q QV len z
  unframed : ∀ j, (Pr fun z : Coins A.Ω (D × W) C A.R Y F N L => A.Framed G pick j z) ≤ ε

/-- Digests behave well. Two listed digests agree with probability at most `κ`, and no guess made from `ω` hits the
digest of the framing party's message with probability above `ν`. -/
structure Digests (κ ν : ℝ) : Prop where
  distinct : (Pr fun ω => ¬ Injective (A.mu ω)) ≤ κ
  fresh : ∀ j (guess : A.Ω → D), (Pr fun p : A.Ω × F => A.digest p.1 j (pick p.2) = guess p.1) ≤ ν

/-- The second property, **min-entropy of the high bits**. Call a value `w₁` heavy if a nonce gives it with probability
above `m`. Over key and nonce, `w₁` is heavy with probability at most `β`. -/
def Spread (m β : ℝ) : Prop :=
  ∀ j, (Pr fun p : A.Ω × Y => m < G.mass (A.key p.1 j) (G.commit (A.key p.1 j) p.2)) ≤ β

/-- The third property, **a least pass rate**. Over key and oracle, attempts pass at a rate below `α` with probability
at most `β'`. -/
def Passes (α β' : ℝ) : Prop := ∀ j, (Pr fun p : A.Ω × (W → C) => G.rate (A.key p.1 j) p.2 < α) ≤ β'

/-- What the count needs of the second and third property together: except with probability `β'` over key, oracle and
nonces, the signer returns a value that it returns with probability at most `b`, given key and oracle. -/
def Returns (L : ℕ) (b β' : ℝ) : Prop :=
  ∀ j, (Pr fun p : (A.Ω × (W → C)) × (Fin L → Y) => ∃ s, G.sign (A.key p.1.1 j) p.1.2 p.2 = some s ∧
    b < G.returns L (A.key p.1.1 j) p.1.2 (G.point (G.pub (A.key p.1.1 j)) s)) ≤ β'
end Scheme

/-! ## The claims -/

/-- **The verifier calls each point.** An honest run succeeds while the verifier skips the point of signer `j` with
probability at most `ε` and the error terms. -/
def MustCall : Prop :=
  ∀ {K P Y W C S M D F : Type} [Fintype Y] [Fintype W] [Fintype C] [Fintype D] [Fintype F]
    [Nonempty Y] [Nonempty C] [Nonempty F] {N : ℕ} (G : Signer K P Y W C S) (A : Scheme K W C S M D N) (pick : F → M)
    (L T Q QV len : ℕ) (δ ε κ ν m β : ℝ), 0 ≤ m →
    A.Sound G pick L T Q QV len δ ε → A.Digests pick κ ν → A.Spread G m β → ∀ j,
    (Pr fun z : Coins A.Ω (D × W) C A.R Y F N L => A.Succeeds G T Q QV len z ∧ A.Miss G z j) ≤
      ε + κ + (L * β + L * Q * m + (Q + N) * ν)

/-- The conclusion: the limit on the verifier's calls is at least `T`, and the limit on the aggregate is at least
`bits - log₂(QV/T)` bits a named signer, less `log₂(1/p) + 1` in all. -/
def Long (T QV len : ℕ) (bits p : ℝ) : Prop :=
  T ≤ QV ∧ T * (bits - Real.logb 2 (QV / T)) - Real.logb 2 (1 / p) ≤ len + 1

/-- **Size of an aggregate, from a pass rate.** Let `η = Lβ + β' + LQm + (Q + N)ν` pay for rare events, and let
`p = 1 - δ - κ - N(ε + η)` be positive. Then each named signer costs `log₂(α/m) - log₂(QV/T)` bits. -/
def Size : Prop :=
  ∀ {K P Y W C S M D F : Type} [Fintype Y] [Fintype W] [Fintype C] [Fintype D] [Fintype F]
    [Nonempty Y] [Nonempty C] [Nonempty F] {N : ℕ} (G : Signer K P Y W C S) (A : Scheme K W C S M D N) (pick : F → M)
    (L T Q QV len : ℕ) (δ ε κ ν m β α β' : ℝ), 0 < T → 0 < m → 0 < α →
    A.Sound G pick L T Q QV len δ ε → A.Digests pick κ ν → A.Spread G m β → A.Passes G α β' →
    let p := 1 - δ - κ - N * (ε + (L * β + β' + L * Q * m + (Q + N) * ν))
    0 < p → Long T QV len (Real.logb 2 (α / m)) p

/-- **Size of an aggregate, from the cap on attempts alone.** With no pass rate, each named signer costs
`log₂(1/(Lm)) - log₂(QV/T)` bits. -/
def SizeCapped : Prop :=
  ∀ {K P Y W C S M D F : Type} [Fintype Y] [Fintype W] [Fintype C] [Fintype D] [Fintype F]
    [Nonempty Y] [Nonempty C] [Nonempty F] {N : ℕ} (G : Signer K P Y W C S) (A : Scheme K W C S M D N) (pick : F → M)
    (L T Q QV len : ℕ) (δ ε κ ν m β : ℝ), 0 < T → 0 < m →
    A.Sound G pick L T Q QV len δ ε → A.Digests pick κ ν → A.Spread G m β →
    let p := 1 - δ - κ - N * (ε + (L * β + L * Q * m + (Q + N) * ν))
    0 < p → Long T QV len (Real.logb 2 (1 / (L * m))) p

/-- **Size of an aggregate, from the entropy of the returned value.** Each named signer costs `log₂(1/b) - log₂(QV/T)` bits.
Here `m` and `β` enter the error term alone, so it is enough that `N L Q m` and `N L β` are small. -/
def SizeReturned : Prop :=
  ∀ {K P Y W C S M D F : Type} [Fintype Y] [Fintype W] [Fintype C] [Fintype D] [Fintype F]
    [Nonempty Y] [Nonempty C] [Nonempty F] {N : ℕ} (G : Signer K P Y W C S) (A : Scheme K W C S M D N) (pick : F → M)
    (L T Q QV len : ℕ) (δ ε κ ν m β b β' : ℝ), 0 < T → 0 ≤ m → 0 < b →
    A.Sound G pick L T Q QV len δ ε → A.Digests pick κ ν → A.Spread G m β → A.Returns G L b β' →
    let p := 1 - δ - κ - N * (ε + (L * β + β' + L * Q * m + (Q + N) * ν))
    0 < p → Long T QV len (Real.logb 2 (1 / b)) p
end LowerBounds.Aggregate
