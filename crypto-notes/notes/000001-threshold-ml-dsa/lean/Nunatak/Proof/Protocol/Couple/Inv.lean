import Nunatak.Proof.Protocol.Lin
import Nunatak.Proof.Protocol.Facts
/-! # The relation between the ideal parties and the simulator above the online game

The coupling of the ideal parties (with the bookkeeping) and the simulator (with the hidden attempt pieces drawn at
preparation) keeps the two states related by `Inv`. The ideal state holds every piece; the simulator holds the pieces
that `P*` names, and the online game holds the hidden nonce pieces and, once an attempt has started, its view. -/
noncomputable section
namespace Nunatak.Protocol
variable [EarlyRule]
set_option linter.unusedSectionVars false
open Classical Finset Function Common
open LowerBounds.Exact (law)

section Values
variable (H : Bytes → Out) (E : Rho → Mat)
/-- The value of a program of this world that draws nothing. -/
def valOf {α : Type} [Inhabited α] : (PW H E).Prog α → α
  | .ret a => a
  | _ => default

/-- The outcome of an attempt whose pieces are all fixed. -/
def settleVal (A : Mat) (s : Pair) (J : Piece) (X : Piece → NoncePiece) (P : Piece → AttemptPiece) (mu : Bytes) :
    Shown × Option Sig := valOf H E (settle (PW H E).hash A s J X P mu)
theorem settle_eq (A : Mat) (s : Pair) (J : Piece) (X : Piece → NoncePiece) (P : Piece → AttemptPiece) (mu : Bytes) :
    settle (PW H E).hash A s J X P mu = pure (settleVal H E A s J X P mu) := rfl

/-- `μ` of a message. -/
def muOf (pk : PK) (m : Bytes) : Bytes := valOf H E (digest (PW H E).hash pk m)
theorem digest_eq (pk : PK) (m : Bytes) : digest (PW H E).hash pk m = pure (muOf H E pk m) := rfl

/-- `c~` and `c` of `μ` and `w₁`. -/
def chalOf (mu : Bytes) (w1 : Vec 6 (ZMod 16)) : Bytes × (Fin 256 → ℤ) := valOf H E (challengeOf (PW H E).hash mu w1)
theorem challengeOf_eq (mu : Bytes) (w1 : Vec 6 (ZMod 16)) :
    challengeOf (PW H E).hash mu w1 = pure (chalOf H E mu w1) := rfl

/-- Whether the stock verifier accepts. -/
def acceptsOf (pk : PK) (m : Bytes) (σ : Sig) : Prop := valOf H E (accepts (PW H E).hash 55 pk m σ)
theorem accepts_eq (pk : PK) (m : Bytes) (σ : Sig) : accepts (PW H E).hash 55 pk m σ = pure (acceptsOf H E pk m σ) := rfl
end Values

variable {M : EtaMac}

section Defs
variable (c : Corruption)
/-- The piece that `P*` lacks in these roles. -/
abbrev hid (roles : Roles) : Piece := lackedBy (c.role roles)
/-- A signer is corrupt in these roles. -/
def SignerCorrupt (roles : Roles) : Prop := c.At roles 1 ∨ c.At roles 2
/-- An attempt in these roles opens when `E₁` sends step 3. -/
def AtThree (roles : Roles) : Prop := c.role roles = 2
/-- The true `w₁` of an attempt on a nonce. -/
def trueW1 (A : Mat) (n : NonceRec) (t : AttemptRec M) : Vec 6 (ZMod 16) :=
  w1Of (x's A n.X (fun K => maskImage A (t.P K)) fun K => dither'Of (t.P K))
/-- The attempt has started in the online game: at step 1 if the second signer is corrupt, and else at step 2. -/
def Started (n : NonceRec) (t : AttemptRec M) : Prop :=
  if c.At n.roles 2 then t.message 0 ≠ none else t.challenge 1 ≠ none
/-- The message on which the attempt started. -/
def startMsg (n : NonceRec) (t : AttemptRec M) : Option Bytes := if c.At n.roles 2 then t.message 0 else t.message 1

structure BatchRel (bL bS : BatchRec) : Prop where
  roles : bL.roles = bS.roles
  key : bL.key = bS.key
  keyTag : ∀ i, pieceOf i ≠ hid c bL.roles → bL.keyTag i = bS.keyTag i
end Defs

section Rel
variable (H : Bytes → Out) (E : Rho → Mat) (c : Corruption) (a : Rho × Mat) (s : Pair) (piece : Party → ModPair)

structure NonceRel (nL nS : NonceRec) (nO : Nunatak.NonceRec) : Prop where
  roles : nL.roles = nS.roles
  g : nL.g = nS.g
  gX : nL.g = gOf nL.X
  live : nL.live = nS.live
  spent : nL.spent = nS.spent
  J : nO.J = hid c nL.roles
  X : nO.X = nL.X
  XS : ∀ K, K ≠ hid c nL.roles → nS.X K = nL.X K
  ospent : nO.spent = true → if AtThree c nL.roles then nL.spent 0 = true else nL.spent 1 = true

/-- The online attempt `oa` is the one that attempt `t` on nonce `n` started. -/
structure OnlineRel (n : NonceRec) (t : AttemptRec M) (oa : Nunatak.AttemptRec) : Prop where
  nonce : oa.nonce = t.nonce
  msg : startMsg c n t = some oa.msg
  X : oa.X = n.X
  P : oa.P = t.P
  out : ((oa.view, oa.rel), oa.sig) =
    settleVal H E a.2 s (hid c n.roles) n.X t.P (muOf H E (PK.of a (image a.2 s)) oa.msg)
  stops : oa.stops = false

/-- An attempt of the ideal parties and the same attempt of the simulator, with the drawn hidden piece `p`. -/
structure AttRel (nL : NonceRec) (tL tS : AttemptRec M) (p : AttemptPiece) : Prop where
  batch : BatchRel c tL.batch tS.batch
  broles : tL.batch.roles = nL.roles
  nonce : tL.nonce = tS.nonce
  P : ∀ K, K ≠ hid c nL.roles → tL.P K = tS.P K
  PJ : tL.P (hid c nL.roles) = p
  eta : ∀ i, (pieceOf i ≠ hid c nL.roles ∨ ¬ SignerCorrupt c nL.roles) → tL.eta i = tS.eta i
  masked : tL.maskedW1 = trueW1 a.2 nL tL + tL.eta 0 + tL.eta 1
  maskedS : SignerCorrupt c nL.roles → tL.maskedW1 = tS.maskedW1
  key : tL.key = tS.key
  tagD : c.At nL.roles 0 → tL.tag = tS.tag
  tagS : ∀ i, pieceOf i ≠ hid c nL.roles → tL.tag i = tS.tag i
  tagL : ¬ c.At nL.roles 0 → ∀ i, tL.tag i = attemptTags (tL.batch.key i).1 (tL.key i)
    (xi (nL.X (pieceOf i)), xi' a.2 nL.g (pieceOf i) (nL.X (pieceOf i)) (tL.P (pieceOf i))) (tL.eta i)
  keyTagL : ¬ c.At nL.roles 0 → ∀ i,
    tL.batch.keyTag i = keyTags (tL.batch.key i) (keyPieceAt piece nL.roles (pieceOf i))
  tagEta : ¬ c.At nL.roles 0 → ∀ i, (tS.tag i).2.2 = M.tag (tS.key i).2.2 (tS.eta i)
  message : tL.message = tS.message
  challenge : tL.challenge = tS.challenge
  topHeard : tL.topHeard = tS.topHeard
  sent1 : tL.sent1 = tS.sent1
  sent2 : tL.sent2 = tS.sent2
  sent3 : tL.sent3 = tS.sent3
  sent4 : tL.sent4 = tS.sent4
  chal : ∀ i w ch, tL.challenge i = some (w, ch) → ∃ m, tL.message i = some m ∧ w = trueW1 a.2 nL tL ∧
    ch = chalOf H E (muOf H E (PK.of a (image a.2 s)) m) w
  s01 : tL.sent1 ≠ none → tL.message 0 ≠ none
  s12 : ¬ c.At nL.roles 1 → tL.sent2 ≠ none → tL.sent1 ≠ none
  s3 : tL.sent3 ≠ none → tL.challenge 0 ≠ none
  s4 : tL.sent4 ≠ none → tL.challenge 1 ≠ none
  s34 : ¬ c.At nL.roles 1 → tL.sent4 ≠ none → tL.sent3 ≠ none
  s2c : tL.sent2 ≠ none → tL.challenge 1 ≠ none
  s23 : ¬ c.At nL.roles 2 → tL.sent3 ≠ none → tL.sent2 ≠ none
  topS : ¬ c.At nL.roles 2 → tL.topHeard ≠ none → tL.sent2 ≠ none
  c0s3 : tL.challenge 0 ≠ none → tL.sent3 ≠ none
  same01 : ¬ c.At nL.roles 1 → tL.challenge 1 ≠ none → tL.message 1 = tL.message 0
  sent1v : ∀ m, tL.sent1 = some m → m.1 = tL.eta 0 ∧ m.2 = (tL.tag 0).2.2
  sent2v : ∀ m, tL.sent2 = some m → m.1 = tL.eta 1 ∧ m.2.1 = (tL.tag 1).2.2 ∧
    ∀ w ch, tL.challenge 1 = some (w, ch) → m.2.2 = topBits (responseAt a.2 piece nL tL ch.2 1).2
  topv : ¬ c.At nL.roles 2 → ∀ hi m, tL.topHeard = some hi → tL.sent2 = some m → hi = m.2.2
  sent3v : ∀ m w ch, tL.sent3 = some m → tL.challenge 0 = some (w, ch) →
    m.1 = responseAt a.2 piece nL tL ch.2 0 ∧ m.2 = proverTag tL ch.2 0
  sent4v : ∀ o w ch, tL.sent4 = some (some o) → tL.challenge 1 = some (w, ch) →
    o = (lowBits7 (responseAt a.2 piece nL tL ch.2 1).2, (responseAt a.2 piece nL tL ch.2 1).1, proverTag tL ch.2 1,
      dither (nL.X 1), maskOf (tL.P 1))
  sp3 : tL.sent3 ≠ none → nL.spent 0 = true
  closed : tL.closed = tS.closed

/-- **The relation.** `u` is the state of the ideal parties with the bookkeeping, `v` the state of the simulator and the
online game with the drawn hidden attempt pieces. -/
structure Inv (u : State M × Extra M) (v : (SimState M × Nunatak.State) × List AttemptPiece) : Prop where
  lenB : u.1.batches.length = v.1.1.st.batches.length
  batch : ∀ (b : ℕ) bL bS, u.1.batches[b]? = some bL → v.1.1.st.batches[b]? = some bS → BatchRel c bL bS
  lenN : u.1.nonces.length = v.1.1.st.nonces.length
  lenNO : u.1.nonces.length = v.1.2.nonces.length
  nonce : ∀ (k : ℕ) nL nS nO, u.1.nonces[k]? = some nL → v.1.1.st.nonces[k]? = some nS → v.1.2.nonces[k]? = some nO →
    NonceRel c nL nS nO
  lenA : u.1.attempts.length = v.1.1.st.attempts.length
  lenP : v.2.length = u.1.attempts.length
  att : ∀ (j : ℕ) tL tS, u.1.attempts[j]? = some tL → v.1.1.st.attempts[j]? = some tS →
    ∃ nL, u.1.nonces[tL.nonce]? = some nL ∧ AttRel H E c a s piece nL tL tS (v.2.getD j default)
  started : ∀ (j k : ℕ) w1 psi', v.1.1.started j = some (k, w1, psi') → ∃ tL nL oa, u.1.attempts[j]? = some tL ∧
    u.1.nonces[tL.nonce]? = some nL ∧ v.1.2.attempts[k]? = some oa ∧ OnlineRel H E c a s nL tL oa ∧
    w1 = oa.view.1 ∧ psi' = oa.view.2.1
  startedIff : ∀ (j : ℕ) tL nL, u.1.attempts[j]? = some tL → u.1.nonces[tL.nonce]? = some nL →
    (v.1.1.started j ≠ none ↔ Started c nL tL)
  startedOut : ∀ (j : ℕ), u.1.attempts.length ≤ j → v.1.1.started j = none
  count : v.1.1.count = v.1.2.attempts.length
  last2 : ∀ (k : ℕ) nL nO (j : ℕ), u.1.nonces[k]? = some nL → v.1.2.nonces[k]? = some nO → c.At nL.roles 2 →
    nL.live 0 = some j → ∃ k' w p, v.1.1.started j = some (k', w, p) ∧ nO.last = some k'
  last1 : ∀ (k : ℕ) nL nO (j : ℕ), u.1.nonces[k]? = some nL → v.1.2.nonces[k]? = some nO → ¬ c.At nL.roles 2 →
    nL.live 1 = some j → ∃ k' w p, v.1.1.started j = some (k', w, p) ∧ nO.last = some k'
  last0 : ∀ (k : ℕ) nL nO (j : ℕ) tL, u.1.nonces[k]? = some nL → v.1.2.nonces[k]? = some nO →
    ¬ SignerCorrupt c nL.roles → nL.live 0 = some j → u.1.attempts[j]? = some tL → tL.sent2 ≠ none →
    ∃ k' w p, v.1.1.started j = some (k', w, p) ∧ nO.last = some k'
  pending : ∀ (k : ℕ) nL (j : ℕ) tL, u.1.nonces[k]? = some nL → ¬ SignerCorrupt c nL.roles → u.1.attempts[j]? = some tL →
    tL.nonce = k → tL.sent1 ≠ none → tL.message 1 = none → nL.live 0 = some j ∨ (nL.spent 0 = true ∧ nL.live 0 = none)
  pendingO : ∀ (k : ℕ) nL nO (j : ℕ) tL, u.1.nonces[k]? = some nL → v.1.2.nonces[k]? = some nO →
    ¬ SignerCorrupt c nL.roles → AtThree c nL.roles → u.1.attempts[j]? = some tL → tL.nonce = k → tL.sent1 ≠ none →
    tL.message 1 = none → nO.spent = false
  spentLive : ∀ (k : ℕ) nL (j : ℕ) tL, u.1.nonces[k]? = some nL → ¬ SignerCorrupt c nL.roles → nL.spent 0 = true →
    nL.live 0 = some j → u.1.attempts[j]? = some tL → tL.message 1 ≠ none
  opening3 : ∀ (j : ℕ) tL nL, u.1.attempts[j]? = some tL → u.1.nonces[tL.nonce]? = some nL → AtThree c nL.roles →
    tL.sent3 ≠ none → ∃ k w p oa, v.1.1.started j = some (k, w, p) ∧ v.1.2.attempts[k]? = some oa ∧
      v.1.1.opening j = some (oa.view.2.2, oa.rel)
  opening4 : ∀ (j : ℕ) tL nL o, u.1.attempts[j]? = some tL → u.1.nonces[tL.nonce]? = some nL → ¬ AtThree c nL.roles →
    tL.sent4 = some (some o) → ∃ k w p oa, v.1.1.started j = some (k, w, p) ∧ v.1.2.attempts[k]? = some oa ∧
      v.1.1.opening j = some (oa.view.2.2, oa.rel)
  log1 : ∀ m, m ∈ v.1.2.log.map Prod.fst → m ∈ u.1.log.map Prod.fst
  log2 : ∀ m σ, (m, some σ) ∈ v.1.2.log → (m, some σ) ∈ u.1.log
  stopped : v.1.2.stopped = false
  liveLt : ∀ (k : ℕ) nL (i : Signer) (j : ℕ), u.1.nonces[k]? = some nL → nL.live i = some j → j < u.1.attempts.length
  liveOn : ∀ (k : ℕ) nL (i : Signer) (j : ℕ), u.1.nonces[k]? = some nL → nL.live i = some j →
    ∃ t, u.1.attempts[j]? = some t ∧ t.nonce = k
  batchTrue : ∀ (b : ℕ) bL (i : Signer), u.1.batches[b]? = some bL → ¬ c.At bL.roles 0 →
    bL.keyTag i = keyTags (bL.key i) (keyPieceAt piece bL.roles (pieceOf i))

/-- The empty simulator state. -/
def simStart : SimState M := ⟨⟨[], [], [], []⟩, fun _ => none, fun _ => none, 0⟩

theorem inv_start : Inv H E c a s piece ((⟨[], [], [], []⟩ : State M), (⟨[], []⟩ : Extra M))
    ((simStart, Nunatak.State.empty), []) := by
  refine ⟨rfl, ?_, rfl, rfl, ?_, rfl, rfl, ?_, ?_, ?_, ?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, ?_, ?_, ?_⟩ <;>
    simp [simStart, Nunatak.State.empty]
end Rel
end Nunatak.Protocol
