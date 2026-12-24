import LowerBounds.Timelock.Statement.Kem
/-!
# The horizon, against two programs that are written out

The bound asks for security against two programs only, both made from the scheme's own code. The first runs the honest
decryption in the game on the wrap. The second, the observer, encrypts and decrypts test messages for past views,
records the secret keys that it sees, and tries them on the challenge. Both cost a number of honest runs. So wraps and
public data that hide only from efficient programs are covered too, such as tags or digests under a fixed hash.
-/
open Finset
open scoped Classical
namespace LowerBounds.Timelock
namespace Kem
variable {K Pb Rho Ct Sk Pub Rel Seed Msg Rw Wr O O' Q Y : Type*}

/-- **The first program.** It runs a program in the game on the wrap. A decapsulation of a challenge ciphertext
becomes a request for its session key, after one call that tells which key is meant. -/
noncomputable def sim (cts : Pb → Option Ct) :
    Tree (Query K Pb Rho Ct) (Answer Pb Ct Sk) O → Tree (Query K Pb Rho Ct ⊕ Pb) (Answer Pb Ct Sk) O
  | .ret m => .ret m
  | .ask (.gen x) k => .ask (.inl (.gen x)) fun a => sim cts (k a)
  | .ask (.cipher e z) k => .ask (.inl (.cipher e z)) fun a => sim cts (k a)
  | .ask (.session e z) k => .ask (.inl (.session e z)) fun a => sim cts (k a)
  | .ask (.dec x c) k => .ask (.inl (.gen x)) fun a => match a with
    | .pk ek => if cts ek = some c then .ask (.inr ek) fun a' => sim cts (k a')
        else .ask (.inl (.dec x c)) fun a' => sim cts (k a')
    | a => sim cts (k a)

/-- A program with a function applied to its result. -/
def mapT (f : O → O') (P : Tree Q Y O) : Tree Q Y O' := bind P fun o => .ret (f o)
/-- The secret key that a call names. -/
def xOf : Query K Pb Rho Ct → Option K
  | .gen x => some x
  | .dec x _ => some x
  | _ => none
def ctOf : Answer Pb Ct Sk → Option Ct | .ct c => some c | _ => none
def keyOf : Answer Pb Ct Sk → Option Sk | .key s => s | _ => none
/-- The releases up to the view `j`, of those that are known. -/
def trunc (j : ℕ) (rs : ℕ → Option Rel) : ℕ → Option Rel := fun i => if i ≤ j then rs i else none

/-- Encapsulates to each key of a list with the coins `ρ`. -/
noncomputable def encapsAll (ρ : Pb → Rho) : List Pb → (Pb → Option Ct) × (Pb → Option Sk) →
    Tree (Query K Pb Rho Ct) (Answer Pb Ct Sk) ((Pb → Option Ct) × (Pb → Option Sk))
  | [], acc => .ret acc
  | ek :: l, acc => .ask (.cipher ek (ρ ek)) fun a => .ask (.session ek (ρ ek)) fun a' =>
      encapsAll ρ l (Function.update acc.1 ek (ctOf a), Function.update acc.2 ek (keyOf a'))
/-- Runs a program and records the secret keys that its calls name. -/
def recording : Tree (Query K Pb Rho Ct) Y O → Tree (Query K Pb Rho Ct) Y (O × List K)
  | .ret o => .ret (o, [])
  | .ask q k => .ask q fun a => mapT (fun r => (r.1, (xOf q).toList ++ r.2)) (recording (k a))
/-- Runs programs in turn and joins their records. -/
def inTurn : List (Tree Q Y (List K)) → Tree Q Y (List K)
  | [] => .ret []
  | T :: ts => bind T fun a => mapT (a ++ ·) (inTurn ts)
/-- Asks for the public key of each recorded secret key. -/
def keyPairs : List K → Tree (Query K Pb Rho Ct) (Answer Pb Ct Sk) (List (K × Pb))
  | [] => .ret []
  | x :: l => .ask (.gen x) fun a => mapT (fun t => match a with | .pk y => (x, y) :: t | _ => t) (keyPairs l)
noncomputable def pairFor (tb : List (K × Pb)) (ek : Pb) : Option (K × Pb) := tb.find? fun t => t.2 = ek
/-- Decapsulates the ciphertexts under those keys of a list whose secret key is recorded. -/
noncomputable def decapsAll (tb : List (K × Pb)) (cts : Pb → Option Ct) : List Pb → (Pb → Option Sk) →
    Tree (Query K Pb Rho Ct) (Answer Pb Ct Sk) (Pb → Option Sk)
  | [], acc => .ret acc
  | ek :: l, acc => match pairFor tb ek, cts ek with
    | some t, some c => .ask (.dec t.1 c) fun a => decapsAll tb cts l (Function.update acc ek (keyOf a))
    | _, _ => decapsAll tb cts l acc

namespace Scheme
variable (Z : Scheme K Pb Rho Ct Sk Pub Rel Seed Msg Rw Wr)
/-- One test at the view `j`: encrypt with the coins `c`, decrypt, and return the secret keys that were named. -/
noncomputable def test (j : ℕ) (p : Pub) (rs : ℕ → Option Rel) (out : List Pb) (c : (Pb → Rho) × Msg × Rw) :
    Tree (Query K Pb Rho Ct) (Answer Pb Ct Sk) (List K) :=
  bind (encapsAll c.1 (Z.keys j p out) (fun _ => none, fun _ => none)) fun e =>
    mapT Prod.snd (recording (Z.decrypt j p (trunc j rs) (Z.keys j p out)
      (e.1, Z.wrap j p (Z.keys j p out) e.1 c.2.1 e.2 c.2.2)))
/-- The tests before the view `v`: `m` for each earlier view. -/
noncomputable def idx (R m v : ℕ) : List (Fin (R + 1) × Fin m) :=
  ((univ.filter fun j : Fin (R + 1) => 1 ≤ (j : ℕ) ∧ (j : ℕ) ≤ v - 1) ×ˢ (univ : Finset (Fin m))).toList
/-- **The second program.** It derives the keys, runs the tests with the coins `cs`, keeps up to `N` recorded secret
keys, decapsulates the challenge under them and unwraps. -/
noncomputable def observer (R m v N : ℕ) (cs : Fin (R + 1) → Fin m → (Pb → Rho) × Msg × Rw) (p : Pub)
    (rs : ℕ → Option Rel) (ct : (Pb → Option Ct) × Wr) : Tree (Query K Pb Rho Ct) (Answer Pb Ct Sk) Msg :=
  bind (recording (Z.derive p)) fun r0 =>
    bind (inTurn ((idx R m v).map fun ji => Z.test ji.1 p rs r0.1 (cs ji.1 ji.2))) fun xl =>
      bind (keyPairs ((r0.2 ++ xl).take N)) fun tb =>
        mapT (Z.unwrap v p (Z.keys v p r0.1) ct.1 ct.2) (decapsAll tb ct.1 (Z.keys v p r0.1) fun _ => none)
end Scheme

variable [Fintype K] [Fintype Pb] [Fintype Rho] [Fintype Ct] [Fintype Sk] [Fintype Pub] [Fintype Seed] [Fintype Msg]
  [Fintype Rw]

/-- The two premises on security, for `m` tests a view. The honest decryption wins the game on the wrap with chance at
most `η`, and the observer opens the view `v` early with chance at most `adv v`, on average over its uniform coins. A
test reads only the coins for the keys of its list, so the observer draws them as it goes. -/
def Resists (Z : Scheme K Pb Rho Ct Sk Pub Rel Seed Msg Rw Wr) (R m qA Td : ℕ) (η : ℝ) (adv : ℕ → ℝ) : Prop :=
  ∀ v ∈ Icc 1 R, chance (Z.WinsWrap (fun p rs l ct => sim ct.1 (Z.decrypt v p (upTo rs v) l ct)) v) ≤ η ∧
    (∑ cs, chance (Z.OpensEarly (Z.observer R m v (qA + (R - 1) * m * Td) cs) v)) /
      Fintype.card (Fin (R + 1) → Fin m → (Pb → Rho) × Msg × Rw) ≤ adv v
end Kem

/-- **The horizon.** Take a scheme of this shape, any `0 < γ ≤ k`, and `⌊λ k / γ⌋` tests a view. The views count as
`1 - adv v - slack` each, and together at most `(b + λ)/(len - κ - λ/2 - 1) + u 2^(-λ)`. So each secure view needs
about `len - κ - λ/2` public bits. This is most of a key only if `len` is far above `κ`. -/
def ClaimHorizon : Prop :=
  ∀ (K Pb Rho Ct Sk Pub Rel Seed Msg Rw Wr : Type) [Fintype K] [Fintype Pb] [Fintype Rho] [Fintype Ct] [Fintype Sk]
    [Fintype Pub] [Fintype Seed] [Fintype Msg] [Fintype Rw] (Z : Kem.Scheme K Pb Rho Ct Sk Pub Rel Seed Msg Rw Wr)
    (b lam kap len u k R qs qA Td : ℕ) (ε η γ : ℝ) (adv : ℕ → ℝ), Kem.Shape Z b lam kap len u k R qs qA Td ε →
    0 < γ → γ ≤ k → Kem.Resists Z R ⌊(lam : ℝ) * k / γ⌋₊ qA Td η adv →
    ∑ v ∈ Icc 1 R, (1 - adv v - Kem.slack lam k qs Td ε η γ) ≤
      ((b : ℝ) + lam) / (len - kap - lam / 2 - 1) + u / 2 ^ lam

/-- **The calls of the two programs.** Security against all programs with `2 Td` calls for the wrap, and with
`observerCalls` calls for early opening, gives both premises. -/
def ClaimCalls : Prop :=
  ∀ (K Pb Rho Ct Sk Pub Rel Seed Msg Rw Wr : Type) [Fintype K] [Fintype Pb] [Fintype Rho] [Fintype Ct] [Fintype Sk]
    [Fintype Pub] [Fintype Seed] [Fintype Msg] [Fintype Rw] (Z : Kem.Scheme K Pb Rho Ct Sk Pub Rel Seed Msg Rw Wr)
    (b lam kap len u k R qs qA Td : ℕ) (ε η γ : ℝ) (adv : ℕ → ℝ), Kem.Shape Z b lam kap len u k R qs qA Td ε →
    0 < γ → γ ≤ k → (∀ v ∈ Icc 1 R, Kem.WrapHides Z v (2 * Td) η) →
    (∀ v ∈ Icc 1 R, Kem.Secure Z v (Kem.observerCalls lam k R qA Td γ) (adv v)) →
    Kem.Resists Z R ⌊(lam : ℝ) * k / γ⌋₊ qA Td η adv

/-- **Numbers,** for an ideal KEM with coins of 256 bits and public keys of 9,242 bits (ML-KEM-768 has
`3329^768 · 2^256 > 2^9242` well-formed keys, and reading it as ideal is a heuristic). Let each of `R` views lose at
most 1% in the count. With secret keys that are seeds of 256 bits, a view costs 8,768 public bits, or 1,096 bytes.
With expanded secret keys whose coefficients lie in the range of key generation, of 3,823 bits, it costs 5,237 bits,
or 654 bytes. Stock decapsulation checks no range, so wider keys lower this further (range 3 has 4,569 bits), and above
4,620 bits the keys are not sparse enough for `Shape`. -/
def ClaimBits : Prop :=
  ∀ (K Pb Rho Ct Sk Pub Rel Seed Msg Rw Wr : Type) [Fintype K] [Fintype Pb] [Fintype Rho] [Fintype Ct] [Fintype Sk]
    [Fintype Pub] [Fintype Seed] [Fintype Msg] [Fintype Rw] (Z : Kem.Scheme K Pb Rho Ct Sk Pub Rel Seed Msg Rw Wr)
    (b kap u k R qs qA Td : ℕ) (ε η γ : ℝ) (adv : ℕ → ℝ), Kem.Shape Z b 256 kap 9242 u k R qs qA Td ε →
    0 < γ → γ ≤ k → Kem.Resists Z R ⌊((256 : ℕ) : ℝ) * k / γ⌋₊ qA Td η adv →
    (∀ v ∈ Icc 1 R, adv v + Kem.slack 256 k qs Td ε η γ ≤ 0.01) →
    (kap = 256 → 8768 * R ≤ b + 266) ∧ (kap = 3823 → 5237 * R ≤ b + 262)

end LowerBounds.Timelock
