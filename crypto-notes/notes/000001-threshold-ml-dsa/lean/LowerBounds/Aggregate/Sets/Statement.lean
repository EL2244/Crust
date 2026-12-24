import LowerBounds.Aggregate.Statement
/-! # Each signer set costs the honest side a hash call

Parties run any protocol, and a public combiner outputs ordinary signatures, each for a set of signers. The key and the
signed string of a set `s` on the message `m` enter the verifier through the digest `μ(s, m)`, so the model covers schemes in
which distinct pairs `(s, m)` give distinct inputs of the digest hash: the signed string names the set, or the keys of
distinct sets differ. All sets hold one honest party, and all other parties may be corrupt.

The digest hash `μ` and the challenge hash `H` are random oracles with counted calls. The claims say: if one explicit
forger fails, each set that is completed owes a hash call to the honest side, and one call serves one set.

The claims count calls and say nothing of their time. A party that is to serve each set that others may choose after
its last message must have made a call for each: 735,471 calls at 17 of 25, and `2^87` at 67 of 100. So the count bars a
late choice only for large groups. Calls of an honest party that acts later, such as a trusted coordinator, serve sets too.
`Statement/Chosen.lean` bounds the chance that a set chosen after the last honest call is completed.

The key of a set is fixed before the session and does not depend on the message. Tag the combiner's calls and the calls
that verify an output as corrupt, since an honest tag serves the set for free. The premise on the forger is meant to
follow from unforgeability with all parties outside the honest side corrupt, and `Statement/Game.lean` models that game. It gives a small
error only if `q ε` is small. Ways out: fix the set before the last message, give all sets one key and string, let the
message pick one-time keys, assume an honest majority, or output a list or a proof that evaluates the hash. Calls are
classical. Collisions of the key's own digest and the use of one SHAKE256 for both oracles are in sections 6 and 8 of proofs/lower-bounds/aggregate.md. -/
noncomputable section
namespace LowerBounds.Aggregate.Sets
open Classical Function Finset

/-- The joint run of all parties on fixed coins. Each call tells whether the honest side makes it. The honest side is the
honest party and each further party that the game leaves honest. Calls that nobody else can see any effect of, such as those
of a party after its last message, may be left out of the tree. -/
inductive Run (A D W C O : Type)
  | ret (o : O)
  | hash (honest : Bool) (x : D × W) (k : C → Run A D W C O)
  | digest (honest : Bool) (a : A) (k : D → Run A D W C O)

namespace Run
variable {A D W C O : Type} (H : D × W → C) (μ : A → D)
def eval : Run A D W C O → O
  | ret o => o
  | hash _ x k => (k (H x)).eval
  | digest _ a k => (k (μ a)).eval
/-- The calls of the run, in order. -/
def calls : Run A D W C O → List (Bool × (D × W ⊕ A))
  | ret _ => []
  | hash b x k => (b, .inl x) :: (k (H x)).calls
  | digest b a k => (b, .inr a) :: (k (μ a)).calls
/-- At most `n` calls on each path. -/
def Within : Run A D W C O → ℕ → Prop
  | ret _, _ => True
  | hash _ _ k, n => 0 < n ∧ ∀ c, (k c).Within (n - 1)
  | digest _ _ k, n => 0 < n ∧ ∀ d, (k d).Within (n - 1)
/-- The rest of a run in which the corrupt side takes `y` for the value of `H` at `x`. -/
def pinned (x : D × W) (y : C) : Run A D W C O → O
  | ret o => o
  | hash b x' k => (k (if b = false ∧ x' = x then y else H x')).pinned x y
  | digest _ a k => (k (μ a)).pinned x y
end Run

/-- **The forger** with guess `t` runs the session on `m` and logs the sets whose digest the corrupt side computes. At the
corrupt side's challenge call number `t` it looks the digest up in its log. If it finds a set `s`, it answers this call, and
each repeat, by the value of `H` under the digest of `(s, m')`. It returns the outcome with that set and value `w₁`. -/
def redirect {S M D W C O : Type} (H : D × W → C) (μ : S × M → D) (m m' : M) :
    Run (S × M) D W C O → List S → ℕ → O × Option (S × W)
  | .ret o, _, _ => (o, none)
  | .digest b a k, log, t => redirect H μ m m' (k (μ a)) (if b = false ∧ a.2 = m then a.1 :: log else log) t
  | .hash true x k, log, t => redirect H μ m m' (k (H x)) log t
  | .hash false x k, log, t + 1 => redirect H μ m m' (k (H x)) log t
  | .hash false x k, log, 0 => match log.find? fun s => μ (s, m) = x.1 with
    | none => ((k (H x)).eval H μ, none)
    | some s => ((k (H (μ (s, m'), x.2))).pinned H μ x (H (μ (s, m'), x.2)), some (s, x.2))

/-- A combining scheme with sets in `S` and messages in `M`. -/
structure Combining (S M D W C : Type) where
  /-- All coins other than the two oracles. -/
  Ω : Type
  (St Out Sig : Type)
  [finΩ : Fintype Ω] [neΩ : Nonempty Ω]
  /-- Key generation and all that happens before the message is known. -/
  before : Ω → Run (S × M) D W C St
  /-- The session on a message, up to the last output, with whatever runs beside it. -/
  session : St → M → Run (S × M) D W C Out
  /-- The signature that the combiner gave for a set, if any. -/
  output : Out → S → Option Sig
  /-- The messages of all sessions in which the honest party took part. -/
  joined : Out → List M
  /-- The ordinary verifier under the key of a set: the values `w₁` and `c~` of a signature, or `none` if a norm check fails. -/
  reads : St → S → Sig → Option (W × C)

attribute [instance] Combining.finΩ Combining.neΩ

/-- The coins: `g` picks the session's message and `f` the forger's. -/
structure Coins (Ω A D W C G F : Type) where (ω : Ω) (H : D × W → C) (μ : A → D) (g : G) (f : F)

instance {Ω A D W C G F : Type} [Fintype Ω] [Fintype A] [Fintype D] [Fintype W] [Fintype C] [Fintype G] [Fintype F] :
    Fintype (Coins Ω A D W C G F) :=
  .ofEquiv (Ω × (D × W → C) × (A → D) × G × F)
    ⟨fun z => ⟨z.1, z.2.1, z.2.2.1, z.2.2.2.1, z.2.2.2.2⟩, fun z => (z.ω, z.H, z.μ, z.g, z.f), fun _ => rfl, fun _ => rfl⟩

namespace Combining
variable {S M D W C G F : Type} (A : Combining S M D W C) (msg : G → M) (pick : F → M) (z : Coins A.Ω (S × M) D W C G F)

def st : A.St := (A.before z.ω).eval z.H z.μ
def run : Run (S × M) D W C A.Out := A.session (A.st z) (msg z.g)
/-- The outcome `o` holds a signature for the set `s` that verifies on `m`, with the value `w₁ = w`. -/
def Lands (o : A.Out) (s : S) (m : M) (w : W) : Prop :=
  ∃ σ, A.output o s = some σ ∧ A.reads (A.st z) s σ = some (w, z.H (z.μ (s, m), w))
/-- The set `s` is completed in the run, at the value `w`. -/
def Completed (s : S) (w : W) : Prop := A.Lands z ((A.run msg z).eval z.H z.μ) s (msg z.g) w
/-- In the session the honest side calls the point of this signature, or the digest of its set. -/
def Served (s : S) (w : W) : Prop :=
  (true, .inl (z.μ (s, msg z.g), w)) ∈ (A.run msg z).calls z.H z.μ ∨ (true, .inr (s, msg z.g)) ∈ (A.run msg z).calls z.H z.μ
/-- The forger's signature verifies on its own message, which the honest party never joined. -/
def Forges (t : ℕ) : Prop :=
  let r := redirect z.H z.μ (msg z.g) (pick z.f) (A.run msg z) [] t
  ∃ s w, r.2 = some (s, w) ∧ A.Lands z r.1 s (pick z.f) w ∧ pick z.f ∉ A.joined r.1

variable [Fintype S] [Fintype M] [Fintype D] [Fintype W] [Fintype C] [Fintype G] [Fintype F]
/-- At most `q₀` calls before the session, `Q` in it, of which `q` are challenge calls of the corrupt side, and `n` sessions of
the honest party. The run holds the two calls that verify each output. -/
structure Premises (q₀ Q q n : ℕ) (ε : ℝ) : Prop where
  before : ∀ ω, (A.before ω).Within q₀
  session : ∀ st m, (A.session st m).Within Q
  corrupt : ∀ st m H μ, ((A.session st m).calls H μ).countP (fun c => !c.1 && c.2.isLeft) ≤ q
  joined : ∀ o, (A.joined o).length ≤ n
  verified : ∀ (z : Coins A.Ω (S × M) D W C G F) s w, A.Completed msg z s w →
    .inl (z.μ (s, msg z.g), w) ∈ ((A.run msg z).calls z.H z.μ).map Prod.snd ∧
    .inr (s, msg z.g) ∈ ((A.run msg z).calls z.H z.μ).map Prod.snd
  unforged : ∀ t < q, (Pr fun z : Coins A.Ω (S × M) D W C G F => A.Forges msg pick z t) ≤ ε
end Combining

/-- The error: the forger's guess, a call before the session that names its message, a call or a session that names the forger's
message, and digests that were guessed or collide. For a message that is fixed ahead, put all calls into the session
and take `q₀ = 0`. The count then prices all work since key generation. -/
def error (q₀ Q q n g f d : ℕ) (ε : ℝ) : ℝ := q * ε + q₀ / g + (q₀ + Q + n) / f + 2 * Q * (q₀ + Q) / d

/-- **The honest side serves each set**, and **no more sets are completed than it makes calls in the session.** Both
hold, except with probability at most `error`. -/
def Late : Prop :=
  ∀ {S M D W C G F : Type} [Fintype S] [Fintype M] [Fintype D] [Fintype W] [Fintype C] [Fintype G] [Fintype F]
    [Nonempty D] [Nonempty C] [Nonempty G] [Nonempty F] (A : Combining S M D W C) (msg : G → M) (pick : F → M)
    (q₀ Q q n : ℕ) (ε : ℝ), Injective msg → Injective pick → A.Premises msg pick q₀ Q q n ε →
    (Pr fun z : Coins A.Ω (S × M) D W C G F => (∃ s w, A.Completed msg z s w ∧ ¬ A.Served msg z s w) ∨
      ((A.run msg z).calls z.H z.μ).countP (·.1) < #{s | ∃ w, A.Completed msg z s w}) ≤
    error q₀ Q q n (Fintype.card G) (Fintype.card F) (Fintype.card D) ε

/-- At FIPS 204's 64-byte digests and messages with 32 random bytes, `2^100` calls and `2^100` sessions leave an error of
`q ε + 2^-152`. -/
def Numbers : Prop := ∀ (q₀ Q q n : ℕ) (ε : ℝ), q₀ ≤ 2 ^ 100 → Q ≤ 2 ^ 100 → n ≤ 2 ^ 100 →
  error q₀ Q q n (2 ^ 256) (2 ^ 256) (2 ^ 512) ε ≤ q * ε + 1 / 2 ^ 152
end LowerBounds.Aggregate.Sets
