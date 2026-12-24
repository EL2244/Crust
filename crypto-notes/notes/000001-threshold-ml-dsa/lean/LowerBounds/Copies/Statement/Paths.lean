import Common.MLDSA
/-! # Certificate paths and cold starts

Short-lived keys need no lasting count, but a verifier must reach them from something fixed. This file asks what a path of
X.509 certificates adds, and what the fixed key above it must do. The first claim holds for any signature scheme. The
second is about the verifier of ML-DSA-65, with its hash as a random oracle. -/
noncomputable section
namespace LowerBounds.Copies
open Classical Common
open scoped ENNReal

/-- A certificate as a verifier gets it. The fields are all that the issuer signs besides the key: names, serial number,
dates, algorithms, constraints, policies and other extensions. `answer` is what a responder says of its status. -/
structure Cert (Fld PK Sig Ans : Type) where
  fields : Fld
  key : PK
  sig : Sig
  answer : Ans

section Paths
variable {Fld PK Msg Sig Ans : Type}

/-- Each certificate of a path with the key that verifies it: the anchor's key, and then the key of the certificate above. -/
def issued (anchor : PK) : List (Cert Fld PK Sig Ans) → List (PK × Cert Fld PK Sig Ans)
  | [] => []
  | c :: rest => (anchor, c) :: issued c.key rest

/-- The key in which a path ends. -/
def lastKey (anchor : PK) : List (Cert Fld PK Sig Ans) → PK
  | [] => anchor
  | c :: rest => lastKey c.key rest

/-- Path validation after RFC 5280, section 6.1. A certificate's key serves only to check the next certificate. All tests on
names, dates, constraints and policies read the fields alone, and so do revocation lists, which name issuer and serial
number. An answer by OCSP (RFC 6960) also names the issuer's key, and may come from a delegate. The issuer itself may always
answer, by signing the string `good`. A list that must be signed under the issuer's own key is an answer of this kind. A
verifier that reads no answers has a `status` that always holds. -/
structure Validation (Fld PK Msg Sig Ans : Type) where
  verify : PK → Msg → Sig → Prop
  signed : Fld → PK → Msg
  tests : List Fld → Prop
  status : PK → Fld → Ans → Prop
  good : PK → Fld → Msg
  direct : PK → Fld → Sig → Ans
  issuer : ∀ k x σ, verify k (good k x) σ → status k x (direct k x σ)

/-- The path passes: its fields pass all tests, no certificate appears twice, and each has a valid signature and status under
the key above it. -/
def Validation.Passes (V : Validation Fld PK Msg Sig Ans) (anchor : PK) (path : List (Cert Fld PK Sig Ans)) : Prop :=
  V.tests (path.map (·.fields)) ∧ (path.map fun c => (c.fields, c.key)).Nodup ∧
    ∀ p ∈ issued anchor path, V.verify p.1 (V.signed p.2.fields p.2.key) p.2.sig ∧ V.status p.1 p.2.fields p.2.answer

/-- Someone with keys of its own, under which it signs any string. -/
structure Chooser (V : Validation Fld PK Msg Sig Ans) where
  key : ℕ → PK
  sign : ℕ → Msg → Sig
  valid : ∀ j m, V.verify (key j) m (sign j m)

namespace Chooser
variable {V : Validation Fld PK Msg Sig Ans} (A : Chooser V)

/-- Twins of certificates that the chooser issues itself, the first under its key `j`. Each keeps its fields, gets the next key
of the chooser, and has a fresh answer on its status. -/
def below : ℕ → List (Cert Fld PK Sig Ans) → List (Cert Fld PK Sig Ans)
  | _, [] => []
  | j, c :: rest => ⟨c.fields, A.key (j + 1), A.sign j (V.signed c.fields (A.key (j + 1))),
      V.direct (A.key j) c.fields (A.sign j (V.good (A.key j) c.fields))⟩ :: below (j + 1) rest

/-- The new path. It keeps the certificates above `c`, puts the twin of `c` with the signature `σ` and the old answer on its
status, and then the chooser's own twins. It reads the old path, `σ` and the chooser's keys, and nothing else. -/
def twins (above : List (Cert Fld PK Sig Ans)) (c : Cert Fld PK Sig Ans) (rest : List (Cert Fld PK Sig Ans)) (σ : Sig) :
    List (Cert Fld PK Sig Ans) :=
  above ++ ⟨c.fields, A.key 0, σ, c.answer⟩ :: A.below 0 rest
end Chooser
end Paths

/-- **One key suffices.** Let a path pass, and let `c` be any one of its certificates. Let `σ` be a signature, under the key that
verifies `c`, on a string that the chooser names: the fields of `c` with a key of the chooser. If the chooser's keys are fresh,
the path of twins passes, has the same fields, and ends in a key of the chooser. So no certificate above or below `c` forces
a second signer. -/
def OneKey : Prop :=
  ∀ (Fld PK Msg Sig Ans : Type) (V : Validation Fld PK Msg Sig Ans) (A : Chooser V) (anchor : PK)
    (above rest : List (Cert Fld PK Sig Ans)) (c : Cert Fld PK Sig Ans) (σ : Sig),
    V.Passes anchor (above ++ c :: rest) → V.verify (lastKey anchor above) (V.signed c.fields (A.key 0)) σ →
    Set.InjOn A.key (Set.Iic rest.length) → (∀ j ≤ rest.length, ∀ d ∈ above, A.key j ≠ d.key) →
    V.Passes anchor (A.twins above c rest σ) ∧
      (A.twins above c rest σ).map (·.fields) = (above ++ c :: rest).map (·.fields) ∧
      lastKey anchor (A.twins above c rest σ) = A.key rest.length

/-! ## A fresh signature under an old key -/

/-- A public key `(ρ, t₁)` of ML-DSA-65. -/
abbrev StockKey := Rho × Vec 6 (Fin 1024)
/-- The inputs of the hash that were asked so far, with their answers. -/
abbrev Asked := Bytes → Option Out

/-- A run around a time `θ`. All parties together are one program with calls to the hash. `before` is all that happens up to `θ`,
and fixes the anchor's key. Then a message is drawn, and `after` gives a path and a signature on the message. Strings are the
formatted messages `M'` of FIPS 204, and the key of a certificate can be read from its signed string. -/
structure ColdRun (St Fld Ans : Type) where
  expandA : Rho → Mat
  signed : Fld → StockKey → Bytes
  keyIn : Bytes → StockKey
  reads : ∀ x k, keyIn (signed x k) = k
  before : P St
  anchor : St → StockKey
  message : St → PMF Bytes
  after : St → Bytes → P (List (Cert Fld StockKey Sig Ans) × Sig)

namespace ColdRun
variable {St Fld Ans : Type} (R : ColdRun St Fld Ans)

/-- The verifier on one signature. It gives the key, the point `μ ‖ w₁` at which it hashes, and its verdict. -/
def check (k : StockKey) (m : Bytes) (σ : Sig) : P (StockKey × Bytes × Prop) := do
  let (mu, w1, _) ← recompute call ⟨k.1, R.expandA k.1, k.2⟩ m σ
  pure (k, mu ++ w1Encode w1, ← accepts call 55 ⟨k.1, R.expandA k.1, k.2⟩ m σ)

/-- All that happens after the message is drawn, with the verifier's work on each certificate and on the message. -/
def verified (st : St) (m : Bytes) : P (List (StockKey × Bytes × Prop)) := do
  let (path, σ) ← R.after st m
  let certs ← (issued (R.anchor st) path).mapM fun p => R.check p.1 (R.signed p.2.fields p.2.key) p.2.sig
  pure (certs ++ [← R.check (lastKey (R.anchor st) path) m σ])

/-- The whole run with a random oracle. It gives the anchor's key, the inputs asked up to `θ`, and what the verifier found. -/
def law : PMF (StockKey × Asked × List (StockKey × Bytes × Prop)) := do
  let oracle := (Env.random fun _ : Bytes => unif Out).answer
  let (st, T) ← lawWith oracle R.before fun _ => none
  let (links, _) ← lawWith oracle (R.verified st (← R.message st)) T
  pure (R.anchor st, T, links)

/-- The key was fixed at `θ`: it is the anchor's, or it stands in a string whose digest `H(tr ‖ M')` was asked up to `θ`. -/
def Old (anchor : StockKey) (T : Asked) (k : StockKey) : Prop :=
  k = anchor ∨ ∃ x, T x ≠ none ∧ k = R.keyIn (x.drop 64)

/-- The chance that all signatures verify, while none is under an old key at a point first asked after `θ`. -/
def stale : ℝ≥0∞ := R.law.toOuterMeasure {(anchor, T, links) | (∀ l ∈ links, l.2.2) ∧
  ¬ ∃ l ∈ links, l.2.2 ∧ R.Old anchor T l.1 ∧ T l.2.1 = none}
end ColdRun

/-- **An old key signs afresh.** Let there be at most `Q₁` calls of the hash up to `θ` and `Q₂` after it, the verifier's among them,
and let no message have a chance above `ε`, given all that went before. If the message passes on a path, then some signature
on the path is under a key fixed at `θ` and at a point first asked after `θ`, but for a chance of `Q₁ ε + Q₁ Q₂ / 2^512`. -/
def SignsAfresh : Prop :=
  ∀ (St Fld Ans : Type) (R : ColdRun St Fld Ans) (Q₁ Q₂ : ℕ) (ε : ℝ≥0∞),
    R.before.Calls (fun _ => true) Q₁ → (∀ st m, (R.verified st m).Calls (fun _ => true) Q₂) →
    (∀ st m, R.message st m ≤ ε) → R.stale ≤ Q₁ * ε + Q₁ * Q₂ / 2 ^ 512
end LowerBounds.Copies
