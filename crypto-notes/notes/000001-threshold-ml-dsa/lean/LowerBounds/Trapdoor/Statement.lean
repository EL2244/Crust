import Common.Hardness
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
/-! # Short inner proofs force a hidden trapdoor

An aggregate that merges once has inner proofs, which hold signatures, and one outer proof, which shows that the inner
proofs verify. Only the outer proof draws its challenges from a random oracle. Its circuit computes the inner proofs'
hash, which is then a fixed function, so an extractor can read only what the outer proof's oracle calls show: the inner
proofs, and not the signatures.

This file states the bound for one inner proof and the `u` signers whose signatures reach no other proof, its *private*
signers. Everything else that a run needs (other signers' keys and signatures, other inner proofs) counts as part of the
set-up's output or is done by the outer prover, so one inner and one outer prover describe the whole merge (this is
Theorem 1 of `proofs/lower-bounds/merge-trees.md`, with one step in `LowerBounds.Trapdoor.Fold.Statement`). The inner prover makes no oracle call, holds no
secret of the set-up and sees only public data and
its signatures. Oracle answers that it needs, such as matrices expanded from labels, count as part of the set-up.

For each private signer `j`, an extractor makes the set-up, runs once beside an attacker that holds every secret key,
answers the attacker's oracle calls as they come, and must return a valid signature of `j` on `j`'s message without
asking `j`'s signer for that message. Three claims follow.

* (i) `HidesClaim`. If the extractors' set-ups for different signers have nearly the same distribution, the inner proof
  has at least `(1 - ζ - β) κ - h₂(min(ζ, 1/2))` bits for each private signer. Here `κ` bounds the min-entropy of a signature,
  `β` is the share of keys that fall short of it, `ζ` sums the errors and `h₂` is the binary entropy in bits.
  At ML-DSA-65, `κ = 25,590` and `β = 0` with no heuristic (`EntropyClaim`).
* (ii) `LooksRealClaim`. The extractor's set-up looks like the real one to every efficient test that makes no oracle
  call.
* (iii) `TrapdoorClaim`. So if the inner proof is shorter, then for some private signer every efficient decoder that
  reads the view and the inner proof misses that signer's signature with chance over `ζ₀`, while the extractor's own
  state decodes it up to the errors. The gap `ζ₀` is about the share of the entropy that the inner proof lacks: under
  0.007 for a proof with 96% of its signatures' bits, and over 0.6 for one with 36%. It says something once `ζ₀` passes
  the errors, and it needs two private signers or more, since one signer is always hidden.

The bound is on security proofs, and it breaks no scheme. These lie outside it: one proof directly over the signatures,
inner proofs whose oracle queries the verifier repeats, an inner prover that holds a secret, and extractors that read
the attacker's code, rewind it, or fail beside a holder of `j`'s secret key. Extractors that lose a factor are treated in
`LowerBounds.Trapdoor.Loss.Statement`.

At ML-DSA-65 the signer is the stock signer with a uniform nonce in each attempt, and all premises are read for it. The
standard's signers expand the nonce from a seed, and have 256 bits of entropy given the key, or none. The bound still
binds a scheme that is complete for all valid signatures, since such a scheme is complete for these. The extractor's
signing oracle and strong unforgeability are those of this signer too. They reach the standard's hedged signer if the map
from the secret seed, the fresh bytes and the message to the nonces is a pseudorandom function keyed by the seed, and
`LowerBounds.Trapdoor.Hedged.Statement` makes that step for a model whose seed is drawn apart from the key and read by no attacker.

"Efficient" is any class of programs that holds the few programs that the proofs build (`Efficient.Closed`). Those
programs are written out below: `Merge.honest`, `Merge.tested`, `Merge.missTest`, `negate`, `Extractor.quiet` and
`Extractor.forger`.

Campanelli, Ganesh, Khoshakhlagh and Siim (ePrint 2022/638, Theorem 2) bound the size of an argument with a black-box
extractor by the hardness of guessing its witness. Hall-Andersen and Nielsen (ePrint 2022/542, Result 3) argue so for
a stretch of an incremental proof whose oracle queries the verifier never reads. The statements here are not those of these papers.

What is left out: running time (the class of efficient programs is a parameter), extractors that rewind or read the
attacker's code, and quantum programs. -/
noncomputable section
namespace LowerBounds.Trapdoor
open Classical Function Common
open scoped ENNReal

/-! ## Signers -/

/-- A signature scheme whose algorithms call nothing: ML-DSA with SHAKE computed, as it is inside a circuit. -/
abbrev Scheme := SigScheme Empty fun _ => Unit
/-- The distribution of a program that makes no calls. -/
def distr {α : Type} (p : Prog Empty (fun _ => Unit) α) : PMF α := Env.closed.law p
/-- A program that may ask one signer for signatures: the type of a forger's program. -/
abbrev Asks (Γ : Scheme) (α : Type) := Prog (Empty ⊕ Bytes) (Two (fun _ => Unit) fun _ => Option Γ.Sig) α

variable {Γ : Scheme} {u : ℕ}

/-- Independent keys of the `u` private signers. -/
def keys (Γ : Scheme) (u : ℕ) : PMF (Fin u → Γ.PK × Γ.SK) := each u fun _ => distr Γ.keygen
/-- The public keys. -/
def pub (k : Fin u → Γ.PK × Γ.SK) : Fin u → Γ.PK := fun i => (k i).1
/-- The secret keys of all signers but `j`. -/
def others (k : Fin u → Γ.PK × Γ.SK) (j : Fin u) : (i : Fin u) → i ≠ j → Γ.SK := fun i _ => (k i).2
/-- All signatures, or `none` if some signer gave up. -/
def allSome {Sg : Type} (σ : Fin u → Option Sg) : Option (Fin u → Sg) :=
  if h : ∀ i, (σ i).isSome then some fun i => (σ i).get (h i) else none
/-- Each signature of the key `sk` on the message `m` has probability at most `2^-κ`: a bound on min-entropy. -/
def Spread (Γ : Scheme) (κ : ℝ) (sk : Γ.SK) (m : Bytes) : Prop :=
  ∀ s, distr (Γ.sign sk m) (some s) ≤ ENNReal.ofReal (2 ^ (-κ))

/-! ## One merge -/

/-- One merge, seen from one inner proof with `u` private signers. -/
structure Merge (Γ : Scheme) (u : ℕ) where
  /-- The plan: the message that each private signer signs. It is fixed ahead. -/
  msg : Fin u → Bytes
  /-- The outer proof's oracle: its points, its answers, and what answers it in the real game. -/
  X : Type
  A : X → Type
  oracle : Env X A
  /-- The set-up's output, with all that the run needs and that no private signature touches. -/
  PP : Type
  setup : (Fin u → Γ.PK) → Prog X A PP
  /-- The inner proof. Its prover calls nothing and holds no secret. -/
  Y : Type
  inner : PP → (Fin u → Γ.PK) → (Fin u → Γ.Sig) → PMF Y
  /-- The outer proof, and its verifier. `none` stands for no proof. -/
  Out : Type
  outer : PP → (Fin u → Γ.PK) → Y → Prog X A Out
  verify : PP → (Fin u → Γ.PK) → Option Out → Prog X A Prop

namespace Merge
variable (S : Merge Γ u)
/-- What a test of the set-up sees: every key pair and the set-up's output. -/
abbrev View := (Fin u → Γ.PK × Γ.SK) × S.PP
/-- An attacker gets the view and calls the oracle. -/
abbrev Attacker := S.View → Prog S.X S.A (Option S.Out)
/-- A decoder guesses a signature from the view and the inner proof. -/
abbrev Decoder := S.View → S.Y → PMF Γ.Sig

/-- The honest signers and inner prover on a view: the signatures and the inner proof, or `none` if a signer gave up. -/
def trial (w : S.View) : PMF (Option ((Fin u → Γ.Sig) × S.Y)) := do
  let σ ← each u fun i => distr (Γ.sign (w.1 i).2 (S.msg i))
  match allSome σ with
  | some s => (fun y => some (s, y)) <$> S.inner w.2 (pub w.1) s
  | none => pure none
/-- The honest attacker: it signs with every key, runs the inner and the outer prover, and gives the outer proof. -/
def honest : S.Attacker := fun w => do
  match ← sample (S.trial w) with
  | some (_, y) => some <$> S.outer w.2 (pub w.1) y
  | none => pure none
/-- The attacker that first runs the test `χ` on the view, and acts honestly only if it says `true`. -/
def tested (χ : S.View → PMF Bool) : S.Attacker := fun w => do
  if ← sample (χ w) then S.honest w else pure none
/-- The test that runs a trial and says `true` if the decoder misses signer `j`'s signature. It calls no oracle. -/
def missTest (j : Fin u) (d : S.Decoder) (w : S.View) : PMF Bool := do
  match ← S.trial w with
  | some (σ, y) => (fun g => decide (g ≠ σ j)) <$> d w y
  | none => pure true
/-- The chance that the decoder misses signer `j` in a trial on views drawn from `D`. -/
def miss (D : PMF S.View) (j : Fin u) (d : S.Decoder) : ℝ := ((D.bind (S.missTest j d)) true).toReal
/-- The chance that a test says `true` on views drawn from `D`. -/
def chance (D : PMF S.View) (χ : S.View → PMF Bool) : ℝ := ((D.bind χ) true).toReal

/-- The real game: honest keys and set-up, the attacker, and the verifier, with the oracle answered as `S.oracle` does. -/
def accept (B : S.Attacker) : ℝ := S.oracle.Pr do
  let k ← sample (keys Γ u)
  let pp ← S.setup (pub k)
  S.verify pp (pub k) (← B (k, pp))
/-- The distribution of the view in the real game. -/
def real : PMF S.View := S.oracle.law do
  let k ← sample (keys Γ u)
  pure (k, ← S.setup (pub k))
/-- The share of views under `D` in which signer `i`'s key falls short of min-entropy `κ` on its message. -/
def short (D : PMF S.View) (κ : ℝ) (i : Fin u) : ℝ :=
  (D.toOuterMeasure {w | ¬ Spread Γ κ (w.1 i).2 (S.msg i)}).toReal
end Merge

/-! ## Extractors -/

/-- A straight-line, black-box extractor for the private signer `j`. It gets the public keys and the other signers'
secret keys, and may ask `j`'s signer for signatures. It makes the set-up, answers the attacker's oracle calls as they
come, and sees the attacker's output once. -/
structure Extractor (S : Merge Γ u) (j : Fin u) where
  St : Type
  start : (Fin u → Γ.PK) → ((i : Fin u) → i ≠ j → Γ.SK) → Asks Γ (S.PP × St)
  answer : (x : S.X) → St → Asks Γ (S.A x × St)
  finish : St → Option S.Out → Asks Γ Γ.Sig

namespace Extractor
variable {S : Merge Γ u} {j : Fin u} (E : Extractor S j)
/-- The extraction game beside the attacker `B`: the extractor wins if it returns a valid signature of `j` on `j`'s
message and never asked `j`'s signer for that message. -/
def extract (B : S.Attacker) : ℝ := Env.closed.Pr do
  let k ← sample (keys Γ u)
  let (s, log) ← (do
    let (pp, st) ← E.start (pub k) (others k j)
    let (o, st) ← (B (k, pp)).serve E.answer st
    E.finish st o).serve (Γ.oracle (k j).2) []
  pure ((← Γ.verify (k j).1 (S.msg j) s) ∧ S.msg j ∉ log.map Prod.fst)
/-- The view and the extractor's state once the set-up is made. -/
def planted : PMF (S.View × E.St) := distr do
  let k ← sample (keys Γ u)
  let ((pp, st), _) ← (E.start (pub k) (others k j)).serve (Γ.oracle (k j).2) []
  pure ((k, pp), st)
/-- The distribution of the view under the extractor. -/
def view : PMF S.View := E.planted.map Prod.fst
/-- The decoder that also holds the extractor's state: it runs the outer prover on the inner proof, with the extractor
answering its oracle calls, and returns what the extractor returns. -/
def decode (st : E.St) : S.Decoder := fun w y =>
  (distr ((do
    let (o, st') ← (S.outer w.2 (pub w.1) y).serve E.answer st
    E.finish st' (some o)).serve (Γ.oracle (w.1 j).2) [])).map Prod.fst
/-- Its chance to miss, with the state drawn together with the view. -/
def missWithState : ℝ := ((E.planted.bind fun p => S.missTest j (E.decode p.2) p.1) true).toReal

/-- The forger for part (ii): the extractor beside an attacker that sends nothing. It embeds its challenge key at `j`. -/
def quiet : Γ.Forger (Bytes × Γ.Sig) := fun pk => do
  let k ← sample (keys Γ u)
  let (_, st) ← E.start (update (pub k) j pk) (others k j)
  pure (S.msg j, ← E.finish st none)
/-- The forger for part (i): the extractor beside the honest attacker. It makes every key but `j`'s, signs for the
other signers itself, and asks its oracle for `j`'s signature last, and only if the others signed. -/
def forger : Γ.Forger (Bytes × Γ.Sig) := fun pk => do
  let k ← sample (keys Γ u)
  let pks := update (pub k) j pk
  let (pp, st) ← E.start pks (others k j)
  let σ₀ ← sample (each u fun i => if i = j then pure none else distr (Γ.sign (k i).2 (S.msg i)))
  let σ ← if ∀ i, i ≠ j → (σ₀ i).isSome then (fun s => update σ₀ j s) <$> call (Sum.inr (S.msg j)) else pure σ₀
  let t ← match allSome σ with
    | some s => sample ((fun y => some (s, y)) <$> S.inner pp pks s)
    | none => pure none
  let (o, st) ← (match t with
    | some (_, y) => some <$> S.outer pp pks y
    | none => pure none).serve E.answer st
  pure (S.msg j, ← E.finish st o)
end Extractor

/-! ## Efficient programs, and the premises -/

/-- A test that says the opposite. -/
def negate {V : Type} (χ : V → PMF Bool) : V → PMF Bool := fun w => (χ w).map not

/-- What counts as efficient: a class of tests of the view, attackers, extractors, forgers and decoders. -/
structure Efficient (S : Merge Γ u) where
  test : (S.View → PMF Bool) → Prop
  attacker : S.Attacker → Prop
  extractor : {j : Fin u} → Extractor S j → Prop
  forger : Γ.Forger (Bytes × Γ.Sig) → Prop
  decoder : Fin u → S.Decoder → Prop

/-- The steps under which the proofs need the class closed. Each builds a program that runs the given ones once. -/
structure Efficient.Closed {S : Merge Γ u} (C : Efficient S) : Prop where
  honest : C.attacker S.honest
  tested : ∀ χ, C.test χ → C.attacker (S.tested χ)
  negate : ∀ χ, C.test χ → C.test (negate χ)
  missTest : ∀ j d, C.decoder j d → C.test (S.missTest j d)
  quiet : ∀ {j} (E : Extractor S j), C.extractor E → C.forger E.quiet
  forger : ∀ {j} (E : Extractor S j), C.extractor E → C.forger E.forger

/-- The premises, with their errors: completeness `δ`, extraction `δ'` and strong unforgeability `φ` of the stock
signer against efficient forgers. -/
structure Premises {S : Merge Γ u} (C : Efficient S) (E : (j : Fin u) → Extractor S j) (δ δ' φ : ℝ) : Prop where
  closed : C.Closed
  efficient : ∀ j, C.extractor (E j)
  complete : 1 - δ ≤ S.accept S.honest
  extracts : ∀ j B, C.attacker B → S.accept B - δ' ≤ (E j).extract B
  strong : ∀ B, C.forger B → Γ.suf Env.closed B ≤ φ

/-- The extractors' set-ups for any two signers are within statistical distance `ε`. -/
def Hides {S : Merge Γ u} (E : (j : Fin u) → Extractor S j) (ε : ℝ) : Prop :=
  ∀ j j', statDist (E j).view (E j').view ≤ ε
/-- At most a share `β` of keys falls short of min-entropy `κ` on its signer's message. -/
def KeysSpread (S : Merge Γ u) (κ β : ℝ) : Prop :=
  ∀ i, ((distr Γ.keygen).toOuterMeasure {k | ¬ Spread Γ κ k.2 (S.msg i)}).toReal ≤ β
/-- The least bits that an inner proof carries for each private signer, at errors `ζ`. The last term is the binary
entropy of `ζ` in bits, or one bit if `ζ` passes one half. -/
def minBits (κ β ζ : ℝ) : ℝ := (1 - ζ - β) * κ - Real.binEntropy (min ζ (1 / 2)) / Real.log 2

/-! ## The claims -/

/-- **Counting.** Decoders that each miss with chance at most `ζ`, on views drawn from `D`, need an inner proof of
`u · minBits κ β ζ` bits, where `β` bounds each signer's share of views whose key falls short of min-entropy `κ`.
This is Fano's inequality, for independent signatures and one inner proof. -/
def CountClaim : Prop :=
  ∀ (S : Merge Γ u) [Fintype S.Y] [Nonempty S.Y] (D : PMF S.View) (dec : Fin u → S.Decoder) (κ β ζ : ℝ),
    0 ≤ κ → 0 < ζ → (∀ i, S.short D κ i ≤ β) → (∀ i, S.miss D i (dec i) ≤ ζ) →
    u * minBits κ β ζ ≤ Real.logb 2 (Fintype.card S.Y)

/-- **Part (i).** If the set-up hides the signer, the inner proof carries `minBits κ β ζ` bits for each private signer,
where `ζ` bounds the sum of all errors. -/
def HidesClaim : Prop :=
  ∀ (S : Merge Γ u) [Fintype S.Y] [Nonempty S.Y] (C : Efficient S) (E : (j : Fin u) → Extractor S j)
    (δ δ' φ ε κ β ζ : ℝ),
    Premises C E δ δ' φ → Hides E ε → KeysSpread S κ β → 0 ≤ κ → 0 < ζ → δ + δ' + φ + ε ≤ ζ →
    u * minBits κ β ζ ≤ Real.logb 2 (Fintype.card S.Y)

/-- **Part (ii).** Every efficient test that calls no oracle tells the extractor's set-up from the real one with
advantage at most `δ + δ' + φ`. -/
def LooksRealClaim : Prop :=
  ∀ (S : Merge Γ u) (C : Efficient S) (E : (j : Fin u) → Extractor S j) (δ δ' φ : ℝ), Premises C E δ δ' φ →
    ∀ j χ, C.test χ → |S.chance S.real χ - S.chance (E j).view χ| ≤ δ + δ' + φ

/-- **Part (iii).** If the inner proof is short, the set-ups do not hide the signer. For some private signer every
efficient decoder misses with chance over `ζ₀` on the extractor's views, while the decoder that holds the extractor's
state misses with chance at most `δ + δ' + φ`: that state is a trapdoor. -/
def TrapdoorClaim : Prop :=
  ∀ (S : Merge Γ u) [Fintype S.Y] [Nonempty S.Y] (C : Efficient S) (E : (j : Fin u) → Extractor S j)
    (δ δ' φ κ β ζ₀ : ℝ),
    Premises C E δ δ' φ → KeysSpread S κ β → 0 ≤ κ → 0 < ζ₀ + δ + δ' + φ →
    Real.logb 2 (Fintype.card S.Y) < u * minBits κ β (ζ₀ + δ + δ' + φ) →
    ¬ Hides E ζ₀ ∧ (∃ j, ∀ d, C.decoder j d → ζ₀ < S.miss (E j).view j d) ∧ ∀ j, (E j).missWithState ≤ δ + δ' + φ

/-! ## ML-DSA-65 -/

/-- Stock ML-DSA-65 with the fixed function `H` in place of SHAKE256 and `expandA` in place of ExpandA, at most `L`
passes of the signer's loop, and a uniform nonce in each attempt. -/
abbrev mldsa (H : Bytes → Out) (expandA : Rho → Mat) (full : Bool) (L : ℕ) : Scheme :=
  (World.plain H expandA).mldsa full Stock.key L 55
/-- **A signature carries its nonce.** Given the key, a signature fixes its nonce, one of `2^25600`. So a signer that
gives up after `L` attempts returns each signature with chance at most `L / 2^25600`, for every key, matrix and hash.
How often an attempt passes does not enter here. A signer that gives up counts against completeness. -/
def EntropyClaim : Prop :=
  ∀ (H : Bytes → Out) (expandA : Rho → Mat) (full : Bool) (L : ℕ) sk m,
    Spread (mldsa H expandA full L) (25600 - Real.logb 2 L) sk m
/-- **Part (i) at ML-DSA-65.** Let the signer give up after at most 1,024 attempts (FIPS 204 allows a bound of 814
or more), and let all
errors sum to at most `2^-19`. If the set-up hides the signer, the inner proof carries 25,589.95 bits for each private
signer, of a signature's 26,472. -/
def Mldsa65Claim : Prop :=
  ∀ (H : Bytes → Out) (expandA : Rho → Mat) (full : Bool) (L : ℕ) (S : Merge (mldsa H expandA full L) u)
    [Fintype S.Y] [Nonempty S.Y] (C : Efficient S) (E : (j : Fin u) → Extractor S j) (δ δ' φ ε : ℝ),
    L ≤ 1024 → Premises C E δ δ' φ → Hides E ε → δ + δ' + φ + ε ≤ 1 / 2 ^ 19 →
    25589.95 * u ≤ Real.logb 2 (Fintype.card S.Y)
/-- **Part (iii) at ML-DSA-65.** Let the signer give up after at most 1,024 attempts, let the errors sum to at most `2^-20`, and let the inner proof have at most the share `ρ ≤ 0.966`
of its signatures' bits. Then for some private signer every efficient decoder misses with chance over
`0.9999 - 1.0345 ρ`, and the extractor's state decodes but for `2^-20`. -/
def Mldsa65TrapdoorClaim : Prop :=
  ∀ (H : Bytes → Out) (expandA : Rho → Mat) (full : Bool) (L : ℕ) (S : Merge (mldsa H expandA full L) u)
    [Fintype S.Y] [Nonempty S.Y] (C : Efficient S) (E : (j : Fin u) → Extractor S j) (δ δ' φ ρ : ℝ),
    L ≤ 1024 → Premises C E δ δ' φ → δ + δ' + φ ≤ 1 / 2 ^ 20 → 0 < u → ρ ≤ 0.966 →
    Real.logb 2 (Fintype.card S.Y) ≤ ρ * 26472 * u →
    (∃ j, ∀ d, C.decoder j d → 0.9999 - 1.0345 * ρ < S.miss (E j).view j d) ∧
      ∀ j, (E j).missWithState ≤ 1 / 2 ^ 20

end LowerBounds.Trapdoor
