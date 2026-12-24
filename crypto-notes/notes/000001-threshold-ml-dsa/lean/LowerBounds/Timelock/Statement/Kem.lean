import Mathlib
/-!
# A timelock that encapsulates and then wraps has a horizon: the model

A sender encrypts to a future view `v` from public data alone, and the committee later publishes a *release* for each
view, in order. With threshold BLS one public key serves every view. For schemes that encapsulate to publicly derived
keys of an ideal KEM and then wrap the message, the public data must grow by about one public key, less the secret key
and half the coins, for each view that can be addressed. This file holds the model, and `Observer` holds the bound.

**The KEM** is ideal. A random injection `Γ` maps secret keys of `κ` bits to public keys of `len > 2κ` bits. For every
string `ek`, valid or not, a random injection maps `λ`-bit coins to ciphertexts and a random function maps them to
session keys. Valid public keys are thus sparse: a random string has no secret key.

**The class.** A public program derives a list of keys for each view. The sender encapsulates to each key of the list
with fresh coins, and wraps a uniform message with the session keys, with no call to the KEM. The session keys of an
authorized subset of the list unwrap it. Releases do not depend on ciphertexts. Outside lie coins derived from the
message, lists that the sender picks, keys that the sender makes, nested encapsulation, and every other use of a KEM.
The bound counts all data that must exist before sending, and not what one sender reads of it.

Programs are deterministic trees of oracle calls over finite uniform draws, so this unit counts outcomes directly and
has its own `Tree` and `Pr`. Calls are counted, and computation between calls is free.
-/
open Finset
open scoped Classical
namespace LowerBounds.Timelock

/-- A deterministic program that makes calls of type `Q`, reads answers of type `A` and returns a value of `O`. -/
inductive Tree (Q A O : Type*) where
  | ret (o : O)
  | ask (x : Q) (k : A → Tree Q A O)

variable {Q A O O' : Type*}

/-- The result of the program when `H` answers its calls. -/
def Tree.run (H : Q → A) : Tree Q A O → O
  | ret o => o
  | ask x k => run H (k (H x))

/-- The calls that the program makes when `H` answers them. -/
def Tree.calls (H : Q → A) : Tree Q A O → List Q
  | ret _ => []
  | ask x k => x :: calls H (k (H x))

/-- The *foreign* strings of a program's output: valid public keys with a secret key that the program never gave
to `Γ`. -/
noncomputable def foreign {K Pb : Type*} [Fintype K] [DecidableEq K] [DecidableEq Pb] (P : Tree K Pb (List Pb))
    (Γ : K → Pb) : Finset Pb :=
  (Tree.run Γ P).toFinset.filter fun y => ∃ x, Γ x = y ∧ x ∉ Tree.calls Γ P

/-- The chance of an event under a uniform draw. -/
noncomputable def Pr {Ω : Type*} [Fintype Ω] (E : Ω → Prop) : ℝ := (univ.filter E).card / Fintype.card Ω

namespace Kem

/-- One program after another. -/
def bind : Tree Q A O → (O → Tree Q A O') → Tree Q A O'
  | .ret o, f => f o
  | .ask x k, f => .ask x fun y => bind (k y) f

/-- The program makes at most `n` calls on every path. -/
def AtMost : Tree Q A O → ℕ → Prop
  | .ret _, _ => True
  | .ask _ k, n => 0 < n ∧ ∀ y, AtMost (k y) (n - 1)

/-- A call to the KEM: the public key of the secret key `x`, the ciphertext or the session key for the public key
`ek` and the coins `z`, or decapsulation of `c` under `x`. -/
inductive Query (K Pb Rho Ct : Type*) where
  | gen (x : K)
  | cipher (ek : Pb) (z : Rho)
  | session (ek : Pb) (z : Rho)
  | dec (x : K) (c : Ct)

/-- An answer: a public key, a ciphertext, a session key or a failure, or a refusal. -/
inductive Answer (Pb Ct Sk : Type*) where
  | pk (y : Pb)
  | ct (c : Ct)
  | key (s : Option Sk)
  | refused

/-- The tables of encapsulation: for each string, an injection from coins to ciphertexts and a function from coins to
session keys. -/
abbrev Encaps (Pb Rho Ct Sk : Type*) := (Pb → (Rho ↪ Ct)) × (Pb → Rho → Sk)

variable {K Pb Rho Ct Sk Pub Rel Seed Msg Rw Wr : Type*}

/-- Decapsulation for the public key `ek`: the session key at the coins that give `c`, or a failure. -/
noncomputable def decaps (θ : Encaps Pb Rho Ct Sk) (ek : Pb) (c : Ct) : Option Sk :=
  if h : ∃ z, θ.1 ek z = c then some (θ.2 ek h.choose) else none

/-- The KEM's answers. -/
noncomputable def answer (Γ : K → Pb) (θ : Encaps Pb Rho Ct Sk) : Query K Pb Rho Ct → Answer Pb Ct Sk
  | .gen x => .pk (Γ x)
  | .cipher ek z => .ct (θ.1 ek z)
  | .session ek z => .key (some (θ.2 ek z))
  | .dec x c => .key (decaps θ (Γ x) c)

/-- A KEM-then-DEM timelock. `setup` makes the public data and all releases from a secret seed. `derive` makes all
public keys from the public data, and `keys v` picks the list of the view `v` among them. `auth` is the family of
authorized subsets of a list. `wrap` and `unwrap` read ciphertexts and session keys and call nothing. `decrypt` is the honest
decryption, from the public data, releases, the list and the ciphertext. -/
structure Scheme (K Pb Rho Ct Sk Pub Rel Seed Msg Rw Wr : Type*) where
  setup : Seed → Tree (Query K Pb Rho Ct) (Answer Pb Ct Sk) (Pub × (ℕ → Rel))
  derive : Pub → Tree (Query K Pb Rho Ct) (Answer Pb Ct Sk) (List Pb)
  keys : ℕ → Pub → List Pb → List Pb
  auth : ℕ → Pub → List Pb → Finset Pb → Prop
  wrap : ℕ → Pub → List Pb → (Pb → Option Ct) → Msg → (Pb → Option Sk) → Rw → Wr
  unwrap : ℕ → Pub → List Pb → (Pb → Option Ct) → Wr → (Pb → Option Sk) → Msg
  decrypt : ℕ → Pub → (ℕ → Option Rel) → List Pb → (Pb → Option Ct) × Wr →
    Tree (Query K Pb Rho Ct) (Answer Pb Ct Sk) Msg

/-- The values of `f` on the keys of `U` alone. -/
noncomputable def restrict {α : Type*} (U : Finset Pb) (f : Pb → α) : Pb → Option α :=
  fun ek => if ek ∈ U then some (f ek) else none

/-- The releases up to the view `v`. Views are counted from 1, and a scheme may leave the release 0 constant. -/
def upTo (rs : ℕ → Rel) (v : ℕ) : ℕ → Option Rel := fun j => if j ≤ v then some (rs j) else none

/-- The ciphertexts and session keys that the coins `ω.2`, one for each key, give. -/
def encapsulated (ω : Encaps Pb Rho Ct Sk × (Pb → Rho)) : (Pb → Ct) × (Pb → Sk) :=
  (fun ek => ω.1.1 ek (ω.2 ek), fun ek => ω.1.2 ek (ω.2 ek))

/-- The key and coins that a call to the tables of encapsulation names. -/
def coinsOf : Query K Pb Rho Ct → Option (Pb × Rho)
  | .cipher ek z => some (ek, z)
  | .session ek z => some (ek, z)
  | _ => none

/-- The calls that would give a session key of the challenge directly: at its coins, or by decapsulating it. -/
def Refused (Γ : K → Pb) (θ : Encaps Pb Rho Ct Sk) (ρ : Pb → Rho) (l : List Pb) (q : Query K Pb Rho Ct) : Prop :=
  (∃ ek ∈ l, coinsOf q = some (ek, ρ ek)) ∨ ∃ x, Γ x ∈ l ∧ q = .dec x (θ.1 (Γ x) (ρ (Γ x)))

/-- The oracle of the game on the wrap: it refuses those calls, and gives a session key of the challenge on request. -/
noncomputable def answerWrap (Γ : K → Pb) (θ : Encaps Pb Rho Ct Sk) (ρ : Pb → Rho) (l : List Pb) :
    Query K Pb Rho Ct ⊕ Pb → Answer Pb Ct Sk
  | .inl q => if Refused Γ θ ρ l q then .refused else answer Γ θ q
  | .inr ek => if ek ∈ l then .key (some (θ.2 ek (ρ ek))) else .refused

namespace Scheme
variable (Z : Scheme K Pb Rho Ct Sk Pub Rel Seed Msg Rw Wr)

/-- Encryption to the list `l`: its ciphertexts, and the message wrapped under its session keys. -/
noncomputable def enc (v : ℕ) (p : Pub) (l : List Pb) (d : (Pb → Ct) × (Pb → Sk)) (mr : Msg × Rw) :
    (Pb → Option Ct) × Wr :=
  (restrict l.toFinset d.1, Z.wrap v p l (restrict l.toFinset d.1) mr.1 (restrict l.toFinset d.2) mr.2)

/-- The set-up followed by the derivation of all keys. -/
def setupDerive (s : Seed) : Tree (Query K Pb Rho Ct) (Answer Pb Ct Sk) ((Pub × (ℕ → Rel)) × List Pb) :=
  bind (Z.setup s) fun pub => bind (Z.derive pub.1) fun out => .ret (pub, out)

/-! Below, `θ` holds the tables of encapsulation and the seed of the set-up, and `c` the sender's coins for each key,
the message and the coins of the wrap. -/
variable (v : ℕ) (Γ : K → Pb) (θ : Encaps Pb Rho Ct Sk × Seed) (c : (Pb → Rho) × Msg × Rw)

/-- The public data and the releases. -/
noncomputable def pub : Pub × (ℕ → Rel) := Tree.run (answer Γ θ.1) (Z.setup θ.2)
/-- All derived keys. -/
noncomputable def out : List Pb := Tree.run (answer Γ θ.1) (Z.derive (Z.pub Γ θ).1)
/-- The list of keys of the view `v`. -/
noncomputable def list : List Pb := Z.keys v (Z.pub Γ θ).1 (Z.out Γ θ)
/-- A ciphertext to the view `v`, from coins, a message and the coins of the wrap. -/
noncomputable def challenge : (Pb → Option Ct) × Wr :=
  Z.enc v (Z.pub Γ θ).1 (Z.list v Γ θ) (encapsulated (θ.1, c.1)) c.2
/-- The honest decryption of that ciphertext, with the releases up to `v`. -/
noncomputable def dec : Tree (Query K Pb Rho Ct) (Answer Pb Ct Sk) Msg :=
  Z.decrypt v (Z.pub Γ θ).1 (upTo (Z.pub Γ θ).2 v) (Z.list v Γ θ) (Z.challenge v Γ θ c)

/-- `B` wins the game on the wrap: given all releases, it finds the message, and the session keys that it requested
are not an authorized set. -/
def WinsWrap (B : Pub → (ℕ → Rel) → List Pb → (Pb → Option Ct) × Wr →
    Tree (Query K Pb Rho Ct ⊕ Pb) (Answer Pb Ct Sk) Msg) (v : ℕ) (Γ : K → Pb) (θ : Encaps Pb Rho Ct Sk × Seed)
    (c : (Pb → Rho) × Msg × Rw) : Prop :=
  Tree.run (answerWrap Γ θ.1 c.1 (Z.list v Γ θ))
      (B (Z.pub Γ θ).1 (Z.pub Γ θ).2 (Z.list v Γ θ) (Z.challenge v Γ θ c)) = c.2.1 ∧
    ¬ Z.auth v (Z.pub Γ θ).1 (Z.list v Γ θ) ((Z.list v Γ θ).toFinset.filter fun ek =>
      .inr ek ∈ Tree.calls (answerWrap Γ θ.1 c.1 (Z.list v Γ θ))
        (B (Z.pub Γ θ).1 (Z.pub Γ θ).2 (Z.list v Γ θ) (Z.challenge v Γ θ c)))

/-- `B` opens a ciphertext to the view `v` early, with the releases before `v` alone. -/
def OpensEarly (B : Pub → (ℕ → Option Rel) → (Pb → Option Ct) × Wr → Tree (Query K Pb Rho Ct) (Answer Pb Ct Sk) Msg)
    (v : ℕ) (Γ : K → Pb) (θ : Encaps Pb Rho Ct Sk × Seed) (c : (Pb → Rho) × Msg × Rw) : Prop :=
  Tree.run (answer Γ θ.1) (B (Z.pub Γ θ).1 (upTo (Z.pub Γ θ).2 (v - 1)) (Z.challenge v Γ θ c)) = c.2.1
end Scheme

variable [Fintype K] [Fintype Pb] [Fintype Rho] [Fintype Ct] [Fintype Sk] [Fintype Pub] [Fintype Seed] [Fintype Msg]
  [Fintype Rw]

/-- The chance of an event over the KEM, the seed of the set-up, the sender's coins and the message, all uniform. -/
noncomputable def chance (E : (K → Pb) → Encaps Pb Rho Ct Sk × Seed → (Pb → Rho) × Msg × Rw → Prop) : ℝ :=
  Pr fun ω : (K ↪ Pb) × (Encaps Pb Rho Ct Sk × Seed) × (Pb → Rho) × Msg × Rw => E ω.1 ω.2.1 ω.2.2

/-- The shape of a scheme for `R` views. Sizes: at most `b` bits of public data, coins of `lam` bits, secret keys of
at most `kap` bits, public keys of at least `len` bits, with `3 ≤ lam ≤ kap` and `2 kap < len`, at most `u ≤ 2^(λ/2)` keys in all and `k` in a list. Calls:
`qs` for set-up and derivation together, `qA` for the derivation, `Td` for a decryption, which fails with chance `ε`. -/
structure Shape (Z : Scheme K Pb Rho Ct Sk Pub Rel Seed Msg Rw Wr) (b lam kap len u k R qs qA Td : ℕ) (ε : ℝ) :
    Prop where
  sizes : Fintype.card Pub ≤ 2 ^ b ∧ Fintype.card K ≤ 2 ^ kap ∧ 2 ^ len ≤ Fintype.card Pb ∧ 2 * kap + 1 ≤ len ∧
    Fintype.card Rho = 2 ^ lam ∧ 2 ^ lam ≤ Fintype.card Ct ∧ 3 ≤ lam ∧ lam ≤ kap ∧ u ^ 2 ≤ 2 ^ lam ∧ 0 < k ∧
    qs + Td ≤ 2 ^ (lam - 1)
  nonempty : Nonempty Sk ∧ Nonempty Seed ∧ Nonempty Msg ∧ Nonempty Rw
  all_keys : ∀ p H, (Tree.run H (Z.derive p)).length ≤ u
  lists : ∀ v p out, (∀ ek ∈ Z.keys v p out, ek ∈ out) ∧ (Z.keys v p out).length ≤ k
  monotone : ∀ v p l s t, s ⊆ t → Z.auth v p l s → Z.auth v p l t
  unwraps : ∀ v p l cts M sk r U, U ⊆ l.toFinset → Z.auth v p l U →
    Z.unwrap v p l cts (Z.wrap v p l cts M (restrict l.toFinset sk) r) (restrict U sk) = M
  calls : (∀ s, AtMost (Z.setupDerive s) qs) ∧ (∀ p, AtMost (Z.derive p) qA) ∧
    ∀ v p rs l ct, AtMost (Z.decrypt v p rs l ct) Td
  correct : ∀ v ∈ Icc 1 R, chance (fun Γ θ c => Tree.run (answer Γ θ.1) (Z.dec v Γ θ c) ≠ c.2.1) ≤ ε

/-- No program with `n` calls wins the game on the wrap at the view `v` with chance above `η`. -/
def WrapHides (Z : Scheme K Pb Rho Ct Sk Pub Rel Seed Msg Rw Wr) (v n : ℕ) (η : ℝ) : Prop :=
  ∀ B, (∀ p rs l ct, AtMost (B p rs l ct) n) → chance (Z.WinsWrap B v) ≤ η

/-- No program with `n` calls opens a ciphertext to the view `v` early with chance above `adv`. -/
def Secure (Z : Scheme K Pb Rho Ct Sk Pub Rel Seed Msg Rw Wr) (v n : ℕ) (adv : ℝ) : Prop :=
  ∀ B, (∀ p rs ct, AtMost (B p rs ct) n) → chance (Z.OpensEarly B v) ≤ adv

/-- The calls of the observer in the proof, doubled: it derives the keys, and for each view it encrypts and
decrypts `⌊λ k / γ⌋` times. -/
noncomputable def observerCalls (lam k R qA Td : ℕ) (γ : ℝ) : ℕ := 2 * (qA + R * ⌊(lam : ℝ) * k / γ⌋₊ * (2 * k + Td))

/-- What one view loses in the count, besides its own insecurity. -/
noncomputable def slack (lam k qs Td : ℕ) (ε η γ : ℝ) : ℝ :=
  ε + η + 2 * (qs + Td) / 2 ^ lam + γ + k * Real.exp (-(lam : ℝ))
end Kem

/-- **Few foreign keys from short advice.** Let `b` bits of advice depend on all of `Γ`, and let a program output `u`
strings from them. Then `r` of them are foreign with chance at most `2^(b - r (len - κ - 1 - log₂ u))`. -/
def ClaimSparse : Prop :=
  ∀ (K Pb Pub : Type) [Fintype K] [Fintype Pb] [Fintype Pub] (P : Pub → Tree K Pb (List Pb))
    (advice : (K → Pb) → Pub) (b kap len u r : ℕ), Fintype.card Pub = 2 ^ b → Fintype.card K = 2 ^ kap →
    Fintype.card Pb = 2 ^ len → 2 * kap + 1 ≤ len → 1 ≤ u → (∀ p Γ, (Tree.run Γ (P p)).length ≤ u) →
    Pr (fun Γ : K ↪ Pb => r ≤ (foreign (P (advice Γ)) Γ).card) ≤
      (2 : ℝ) ^ ((b : ℝ) - r * (len - kap - 1 - Real.logb 2 u))

end LowerBounds.Timelock
