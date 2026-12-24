import Common.Oracle
/-! # A plain reduction shows only what its signer gave

A *plain* reduction proves a threshold protocol secure from the strong unforgeability of one stock signer. It hands the
adversary the public key that it was given, it leaves the hash functions of the verifier alone, and it uses the adversary
as a black box that it may rewind. Here the verifier's hash functions are fixed functions inside `valid` and `sign`, so
nobody can set them. Each claim holds for every choice of these functions. A random oracle is the case where key
generation draws the function and puts it in the public key.

The protocol is arbitrary. Any other oracle, such as the one that gives a binding factor, is part of the honest side of
the protocol, and a reduction may answer it as it likes. The reduction is classical, and it neither reads nor sets the
adversary's coins. It sees the adversary's hash inputs only if the adversary sends them as messages. Running time is no
part of the model: the claims bound probabilities of explicit programs, and they have content when the reduction and the
rules of the watcher below are efficient.

The argument is a meta-reduction. An adversary follows the protocol until it sees a valid signature of some kind that the
stock signer seldom gives, and then forges by exhaustive search. A reduction that works for every adversary works for this
one. But a program that runs the reduction can play the adversary up to that moment, and output the signature. -/
noncomputable section
namespace LowerBounds.Reductions
open Common Classical Function
open scoped ENNReal
variable {PK SK Sig Msg Rep View Coins α β : Type}

/-- The probability of an event. -/
def chance (p : PMF α) (E : α → Prop) : ℝ≥0∞ := p.toOuterMeasure {a | E a}

/-! ## The stock signer and the strong game -/

/-- A signature scheme whose hash functions are fixed. The signer may give up. -/
structure Signer (PK SK Sig : Type) where
  keygen : PMF (PK × SK)
  sign : SK → Bytes → PMF (Option Sig)
  valid : PK → Bytes → Sig → Prop

/-- The messages that the signer was asked to sign, with its answers. -/
abbrev Log (Sig : Type) := List (Bytes × Option Sig)
/-- The signing oracle. -/
def Signer.oracle (S : Signer PK SK Sig) (sk : SK) (m : Bytes) (log : Log Sig) : PMF (Option Sig × Log Sig) :=
  (S.sign sk m).map fun s => (s, (m, s) :: log)
/-- A program with calls to the signing oracle. -/
abbrev WithSigner (Sig α : Type) := Prog Bytes (fun _ => Option Sig) α
/-- The key, the result and the signer's log when `B` runs on a fresh key. -/
def Signer.run (S : Signer PK SK Sig) (B : PK → WithSigner Sig α) : PMF (PK × α × Log Sig) :=
  S.keygen.bind fun k => (lawWith (S.oracle k.2) (B k.1) []).map fun r => (k.1, r)
/-- The strong game, judged by the verifier `V`: output a pair that `V` accepts and that the signer did not give. -/
def Signer.strong (S : Signer PK SK Sig) (V : PK → Bytes → Sig → Prop) (B : PK → WithSigner Sig (Bytes × Sig)) : ℝ≥0∞ :=
  chance (S.run B) fun (pk, f, log) => V pk f.1 f.2 ∧ (f.1, some f.2) ∉ log

/-! ## Adversaries as black boxes -/

/-- A rule that maps the public key and the current view to a value. It reads its coins from a random function of views,
so a run that is rewound to the same view acts in the same way. -/
abbrev Rule (PK View Coins α : Type) := PK → View → Prog View (fun _ => Coins) α
/-- The rule has no other source of randomness. -/
def Rule.Fixed (A : Rule PK View Coins α) : Prop := ∀ pk v, NoDraw (A pk v)
/-- The rule reads at most `b` coins for one value. -/
def Rule.Reads (A : Rule PK View Coins α) (b : ℕ) : Prop := ∀ pk v, (A pk v).Calls (fun _ => true) b
/-- The coins drawn so far, for each copy of the adversary. -/
abbrev Table (View Coins : Type) := ℕ × View → Option Coins
/-- The coin of copy `c` at the view `v`. It is drawn from `ν` when it is first read, and kept. -/
def coin (ν : PMF Coins) (c : ℕ) (v : View) (T : Table View Coins) : WithSigner Sig (Coins × Table View Coins) :=
  match T (c, v) with
  | some g => pure (g, T)
  | none => do let g ← sample ν; pure (g, update T (c, v) (some g))

/-! ## The threshold game -/

/-- The honest side of a threshold protocol: the set-up, the honest parties, and any oracle besides the verifier's. It
answers each message of the adversary, who is the coordinator and all corrupt parties. The set-up draws the key before the adversary's first move, so a key that
depends on the adversary's messages lies outside. `request x` is the message that
`x` asks an honest party to sign, if any. -/
structure Protocol (PK Msg Rep : Type) where
  State : Type
  setup : PMF (PK × State)
  step : Msg → State → PMF (Rep × State)
  request : Msg → Option Bytes

/-- The adversary's view: what it sent and what it got back, newest first. -/
abbrev Transcript (Msg Rep : Type) := List (Msg × Rep)
/-- An adversary sends a message, or stops with a forgery. -/
abbrev Move (Msg Sig : Type) := Msg ⊕ Bytes × Sig
abbrev Adversary (PK Sig Msg Rep Coins : Type) := Rule PK (Transcript Msg Rep) Coins (Move Msg Sig)

/-- At most `n` moves of the game. `A` sends messages until it stops with a value, which `wins` judges beside the view. -/
def Protocol.play (P : Protocol PK Msg Rep) (A : Transcript Msg Rep → Prog (Transcript Msg Rep) (fun _ => Coins) (Msg ⊕ β))
    (wins : β → Transcript Msg Rep → Prop) :
    ℕ → Transcript Msg Rep → P.State → Prog (Transcript Msg Rep) (fun _ => Coins) Prop
  | 0, _, _ => pure False
  | n + 1, v, st => do
    match ← A v with
    | .inr f => pure (wins f v)
    | .inl x => let r ← sample (P.step x st); P.play A wins n ((x, r.1) :: v) r.2
/-- The probability that `A` wins within `n` moves. -/
def Protocol.chance (P : Protocol PK Msg Rep) (ν : PMF Coins) (n : ℕ) (A : Rule PK (Transcript Msg Rep) Coins (Msg ⊕ β))
    (wins : PK → β → Transcript Msg Rep → Prop) : ℝ≥0∞ :=
  Reductions.chance (P.setup.bind fun k => lazy (fun _ => ν) (P.play (A k.1) (wins k.1) n [] k.2) fun _ => none) id
/-- TS-UF-0: output a valid signature on a message that no honest party was asked to sign. -/
def Protocol.forges (P : Protocol PK Msg Rep) (S : Signer PK SK Sig) (ν : PMF Coins) (n : ℕ)
    (A : Adversary PK Sig Msg Rep Coins) : ℝ≥0∞ :=
  P.chance ν n A fun pk f v => S.valid pk f.1 f.2 ∧ ∀ e ∈ v, P.request e.1 ≠ some f.1

/-! ## Plain reductions -/

/-- A reduction asks the signer for a signature, or asks copy `c` of the adversary for its move at a view. It chooses the
views freely, so it may rewind. -/
abbrev Call (View : Type) := Bytes ⊕ ℕ × View
abbrev Answer (Sig Msg Rep : Type) : Call (Transcript Msg Rep) → Type := Two (fun _ => Option Sig) fun _ => Move Msg Sig
abbrev Reduction (PK Sig Msg Rep : Type) := PK → Prog (Call (Transcript Msg Rep)) (Answer Sig Msg Rep) (Bytes × Sig)
/-- Passes calls to the signer on, and answers the others by running `A` on the signer's own public key. -/
def Adversary.host (A : Adversary PK Sig Msg Rep Coins) (ν : PMF Coins) (pk : PK) : (x : Call (Transcript Msg Rep)) →
    Table (Transcript Msg Rep) Coins → WithSigner Sig (Answer Sig Msg Rep x × Table (Transcript Msg Rep) Coins)
  | .inl m, T => do pure (← call m, T)
  | .inr (c, v), T => (A pk v).serve (coin ν c) T
/-- The reduction with the adversary `A` inside, as a forger against the signer. -/
def Reduction.using (R : Reduction PK Sig Msg Rep) (ν : PMF Coins) (A : Adversary PK Sig Msg Rep Coins) (pk : PK) :
    WithSigner Sig (Bytes × Sig) :=
  Prod.fst <$> (R pk).serve (A.host ν pk) fun _ => none
/-- The reduction proves the bound `φ(success in the strong game) + δ(A)` for every adversary `A`, efficient or not. The
usual `φ` is a product with a loss factor `Λ`, and a root or another power is allowed too. The term `δ(A)` holds all else:
statistical terms, and the advantages of further reductions that run `A` against other problems. The claims below read
`δ` at an adversary that forges by search. A further term is small there if its reduction makes the key itself and keeps
it, and if `forge` below is a function that the holder of the key computes, such as `z = c s₁` from the one short preimage
of a stock key. A step that swaps the key for another makes `δ` large, and the claims empty. -/
def Reduction.Proves (R : Reduction PK Sig Msg Rep) (P : Protocol PK Msg Rep) (S : Signer PK SK Sig) (ν : PMF Coins)
    (n : ℕ) (φ : ℝ≥0∞ →o ℝ≥0∞) (δ : Adversary PK Sig Msg Rep Coins → ℝ≥0∞) : Prop :=
  ∀ A, A.Fixed → P.forges S ν n A ≤ φ (S.strong S.valid (R.using ν A)) + δ A
/-- The reduction makes at most `Q` calls to the signer and `N` to the adversary. -/
def Reduction.Makes (R : Reduction PK Sig Msg Rep) (Q N : ℕ) : Prop :=
  ∀ pk, (R pk).Calls Sum.isLeft Q ∧ (R pk).Calls Sum.isRight N

/-! ## The watcher and the meta-reduction -/

/-- A coalition that never forges. At each view it looks for a signature of the kind that it watches for (`test`). If
there is none, it sends its next message (`follow`). -/
structure Watcher (PK Sig Msg Rep Coins : Type) where
  test : Rule PK (Transcript Msg Rep) Coins (Option (Bytes × Sig))
  follow : Rule PK (Transcript Msg Rep) Coins Msg
variable (W : Watcher PK Sig Msg Rep Coins)
/-- The next message, or the pair that was found. -/
def Watcher.look : Rule PK (Transcript Msg Rep) Coins (Move Msg Sig) := fun pk v => do
  match ← W.test pk v with
  | some f => pure (.inr f)
  | none => .inl <$> W.follow pk v
/-- The probability that the watcher finds a pair within `n` moves of the real protocol. -/
def Watcher.finds (P : Protocol PK Msg Rep) (ν : PMF Coins) (n : ℕ) : ℝ≥0∞ := P.chance ν n W.look fun _ _ _ => True
/-- Each pair that the watcher finds meets `E`. -/
def Watcher.Only (E : PK → Bytes → Sig → Prop) : Prop :=
  ∀ pk v, Leaves (fun o => ∀ f, o = some f → E pk f.1 f.2) (W.test pk v)

/-- The state of the meta-reduction: the pair that was found, if any, and the coins. -/
abbrev Kept (Sig Msg Rep Coins : Type) := Option (Bytes × Sig) × Table (Transcript Msg Rep) Coins
/-- Plays the watcher, keeps the first pair that any copy finds, and from then on calls nothing. -/
def Watcher.host (ν : PMF Coins) (pk : PK) : (x : Call (Transcript Msg Rep)) → Kept Sig Msg Rep Coins →
    WithSigner Sig (Answer Sig Msg Rep x × Kept Sig Msg Rep Coins)
  | .inl _, (some f, T) => pure (none, some f, T)
  | .inr _, (some f, T) => pure (.inr f, some f, T)
  | .inl m, (none, T) => do pure (← call m, none, T)
  | .inr (c, v), (none, T) => do
    let r ← (W.look pk v).serve (coin ν c) T
    pure (r.1, r.1.getRight?, r.2)
/-- The meta-reduction runs `R` once and plays the watcher for it. Its work is that of `R` and of the watcher. -/
def Watcher.around (ν : PMF Coins) (R : Reduction PK Sig Msg Rep) (pk : PK) :
    WithSigner Sig ((Bytes × Sig) × Kept Sig Msg Rep Coins) :=
  (R pk).serve (W.host ν pk) (none, fun _ => none)
/-- It outputs the pair that was found or, if there is none, the output of `R`. -/
def Watcher.forger (ν : PMF Coins) (R : Reduction PK Sig Msg Rep) (pk : PK) : WithSigner Sig (Bytes × Sig) :=
  (fun r => r.2.1.getD r.1) <$> W.around ν R pk
/-- The probability that the pair that was found is one that the signer gave. -/
def Watcher.given (S : Signer PK SK Sig) (ν : PMF Coins) (R : Reduction PK Sig Msg Rep) : ℝ≥0∞ :=
  chance (S.run (W.around ν R)) fun (_, r, log) => ∃ f, r.2.1 = some f ∧ (f.1, some f.2) ∈ log

/-- The adversary that follows the watcher and, at a view where it finds a pair, acts as `rest`. -/
def Watcher.andThen (rest : Adversary PK Sig Msg Rep Coins) : Adversary PK Sig Msg Rep Coins := fun pk v => do
  match ← W.look pk v with
  | .inl x => pure (.inl x)
  | .inr _ => rest pk v

/-- **Simulation.** Let a watcher find only pairs that `V` accepts, where `V` accepts all that the stock verifier accepts.
Whatever the adversary does once it finds a pair, the reduction wins with it no more often than the meta-reduction wins
the strong game or holds an answer of its own signer. -/
def Simulation : Prop :=
  ∀ (PK SK Sig Msg Rep Coins : Type) (S : Signer PK SK Sig) (V : PK → Bytes → Sig → Prop) (ν : PMF Coins)
    (R : Reduction PK Sig Msg Rep) (W : Watcher PK Sig Msg Rep Coins) (rest : Adversary PK Sig Msg Rep Coins),
    (∀ pk m s, S.valid pk m s → V pk m s) → W.Only V →
    S.strong S.valid (R.using ν (W.andThen rest)) ≤ S.strong V (W.forger ν R) + W.given S ν R

/-- Under each key of the protocol, `forge` gives a valid signature on a message that was not requested. It may search for
the secret key. -/
def Forges (P : Protocol PK Msg Rep) (S : Signer PK SK Sig) (forge : PK → Transcript Msg Rep → Bytes × Sig) : Prop :=
  ∀ k ∈ P.setup.support, ∀ v,
    S.valid k.1 (forge k.1 v).1 (forge k.1 v).2 ∧ ∀ e ∈ v, P.request e.1 ≠ some (forge k.1 v).1
/-- The adversary of the lower bounds: it forges as soon as it finds a pair. -/
def Watcher.forcing (forge : PK → Transcript Msg Rep → Bytes × Sig) : Adversary PK Sig Msg Rep Coins :=
  W.andThen fun pk v => pure (.inr (forge pk v))

/-- **Shown signatures.** Let a plain reduction prove the bound `φ, δ`. Then the real protocol shows a pair that the watcher
finds no more often than `φ` of the chance that the meta-reduction wins the strong game or holds an answer of its own
signer, plus `δ` at the adversary that forges after a find. -/
def ShownSignatures : Prop :=
  ∀ (PK SK Sig Msg Rep Coins : Type) (P : Protocol PK Msg Rep) (S : Signer PK SK Sig) (V : PK → Bytes → Sig → Prop)
    (ν : PMF Coins) (n : ℕ) φ δ (R : Reduction PK Sig Msg Rep) (W : Watcher PK Sig Msg Rep Coins) forge,
    R.Proves P S ν n φ δ → Forges P S forge → W.test.Fixed → W.follow.Fixed → (∀ pk m s, S.valid pk m s → V pk m s) →
    W.Only V → W.finds P ν n ≤ φ (S.strong V (W.forger ν R) + W.given S ν R) + δ (W.forcing forge)

/-- **A rare kind.** If the watcher finds only pairs of a kind `E`, and one answer of the signer is of that kind with
probability at most `ε`, then the pair found is an answer of the signer with probability at most `Q ε`. -/
def RareKind : Prop :=
  ∀ (PK SK Sig Msg Rep Coins : Type) (S : Signer PK SK Sig) (E : PK → Bytes → Sig → Prop) (ν : PMF Coins)
    (R : Reduction PK Sig Msg Rep) (W : Watcher PK Sig Msg Rep Coins) (Q N : ℕ) (ε : ℝ≥0∞), R.Makes Q N → W.Only E →
    (∀ k ∈ S.keygen.support, ∀ m, chance (S.sign k.2 m) (fun o => ∃ s, o = some s ∧ E k.1 m s) ≤ ε) →
    W.given S ν R ≤ Q * ε

/-! ## Kinds that are chosen with the message -/

/-- A coalition that fixes, when it draws the message of a session, the kind of signature that it watches for in that
session. At the view where a session starts it reads one coin `g`, which gives the message and the kind. `start v` is that
view for the session that ends at `v`, `shown v` is the output of the session, read from the view alone (a coalition that forms it with the key or its coin
sends it to itself through the view), and `ends` is the check on it. The kind need
not be written out. It may be the list of points where the session can end, over all answers of an oracle that the
reduction sets. -/
structure Lister (S : Signer PK SK Sig) (Msg Rep Coins : Type) where
  follow : Rule PK (Transcript Msg Rep) Coins Msg
  start : Transcript Msg Rep → Transcript Msg Rep
  shown : Transcript Msg Rep → Bytes × Sig
  message : PK → Transcript Msg Rep → Coins → Bytes
  kind : PK → Transcript Msg Rep → Coins → Sig → Prop
  ends : PK → Transcript Msg Rep → Coins → Prop
  sound : ∀ pk v g, ends pk v g → S.valid pk (shown v).1 (shown v).2 ∧ (shown v).1 = message pk (start v) g ∧
    kind pk (start v) g (shown v).2
/-- The lister watches for a session whose output is of its own kind. -/
def Lister.watcher {S : Signer PK SK Sig} (L : Lister S Msg Rep Coins) : Watcher PK Sig Msg Rep Coins where
  test pk v := do let g ← call (L.start v); pure (if L.ends pk v g then some (L.shown v) else none)
  follow := L.follow

/-- **A chosen kind.** Let each message be drawn with probability at most `κ`. Under each good key and at each view, let the
signer's answer on the drawn message be of the drawn kind with probability at most `ε`. Then the pair found is an answer of
the signer with probability at most `Q N (b + 1) (κ + ε)`, beside the chance of a key that is not good. Here `b` bounds the
coins that one message of the coalition reads. Nobody needs to test whether a key is good. -/
def ChosenKind : Prop :=
  ∀ (PK SK Sig Msg Rep Coins : Type) (S : Signer PK SK Sig) (ν : PMF Coins) (R : Reduction PK Sig Msg Rep)
    (L : Lister S Msg Rep Coins) (good : PK → Prop) (Q N b : ℕ) (κ ε : ℝ≥0∞), R.Makes Q N → L.follow.Reads b →
    (∀ pk v m, chance ν (fun g => L.message pk v g = m) ≤ κ) →
    (∀ k ∈ S.keygen.support, good k.1 → ∀ v, chance (ν.bind fun g => (S.sign k.2 (L.message k.1 v g)).map (g, ·))
      (fun (g, o) => ∃ s, o = some s ∧ L.kind k.1 v g s) ≤ ε) →
    L.watcher.given S ν R ≤ chance S.keygen (¬ good ·.1) + Q * (N * (b + 1)) * (κ + ε)

end LowerBounds.Reductions
