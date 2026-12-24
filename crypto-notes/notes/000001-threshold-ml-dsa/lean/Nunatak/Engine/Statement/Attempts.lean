import Nunatak.Engine.Statement.Delivers
/-! # Delivered batches sign, at later attempts too

`Statement.Delivers` follows a first batch of one nonce into its first attempt. The design needs about 6.6 attempts for a
signature, and it takes a further attempt on a nonce after a close. This file follows any delivered batch into a session of
several attempts, with no corrupt party, and gives a rate for one attempt.

**A session.** The network takes a list of attempts in order. It delivers steps 1 to 3 of each. If `E₁` closes the attempt, the
network gives `E₂` the close and goes on. Otherwise it delivers steps 4 and 5, and stops if `E₁` outputs a signature (`session`).

**The claims.** Each step of signing keeps the records of nonces, the truth of records, the other attempts and the free nonces
of other attempts, under every corruption (`SigningKeeps`). So `Delivers` and `BesideDelivers` apply after steps of signing as
well. From any state with true records, a session signs if one of its attempts is unused, has a free nonce and passes both
tests, and the earlier attempts of the session are unused and, on the same nonce, closed at step 3 (`SessionSigns`). A session
leaves the attempts that it does not name as they were, and a free nonce free if its attempts on that nonce close
(`SessionKeeps`). So a later session, on another message or after another batch, can meet the same premise. A delivered batch
gives true records, unused attempts and free fresh nonces, so a session after it signs under that premise on the new state
(`BatchSigns`). With a uniform function in place of the PRF, the first attempt of a first batch signs at least as often as
uniform pieces pass both tests, which is at least the rate of `HonestRate` (`SignsOften`).

**The rate has two premises,** as `Nunatak.Statement.Completes` says. The good share is a premise on the key and the hash,
and it is zero at some short keys. The term for the matrix cannot be checked for a given seed. The message is fixed before the
batch, and the witness of the rate has the zero key and the hash whose every byte is 0. The bound of `StockKeyRate` (0.053 for a
run after key generation) is not carried over, so the engine has no number at a key that key generation draws.

**What is not covered.** A corrupt party in a session, attempts side by side, and skips. A chance for a session of several
attempts: the attempts on one nonce share its pieces, and no claim bounds their joint chance. The step from the uniform
function to the design's PRF costs a term of the same kind as the PRF term of `Statement.Sim`, with its own solver, which is not
written here. The design's function is not uniform as one record (`Statement.Labels`). A spent nonce stays in stock, and signing
refuses each attempt on it. The form of the claims and the modelling choices are those of `Statement.Delivers`. -/
noncomputable section
namespace Nunatak.Engine.Delivery
open Classical Finset Function Common Nunatak.Protocol
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000

section Session
variable {M : EtaMac}
/-- The network takes the attempts `js` in order on the message `msg`, until `E₁` outputs a signature. The messages `m₁`, `m₂`, `m₃`
that the asks name are not read, since both signers are honest. -/
def session (W : World) (msg : Bytes) (m₁ : Msg1 M) (m₂ : Msg2 M) (m₃ : Msg3) :
    List ℕ → Prog (W.Q ⊕ Protocol.Ask M) (Two W.R Protocol.Ask.Reply) (Option Sig)
  | [] => .ret none
  | j :: js => .ask (.inr (.step1 j msg)) fun _ => .ask (.inr (.step2 j msg m₁)) fun _ => .ask (.inr (.step3 j m₂)) fun r =>
    if r = some none then .ask (.inr (.close j)) fun _ => session W msg m₁ m₂ m₃ js
    else .ask (.inr (.step4 j m₃)) fun _ => .ask (.inr (.step5 j none)) fun r =>
      (Option.join r).elim (session W msg m₁ m₂ m₃ js) fun σ => .ret (some σ)
/-- The attempt that an ask of signing names, if any. -/
def attemptOf : Protocol.Ask M → Option ℕ
  | .step1 j _ | .step2 j _ _ | .step3 j _ | .step4 j _ | .step5 j _ | .close j | .skip j _ => some j
  | _ => none
/-- The nonce is free at both signers: neither serves an attempt on it or has spent it. -/
def Free (n : Protocol.NonceRec) : Prop := ∀ i, n.live i = none ∧ n.spent i = false
/-- No signer has given the attempt a message. -/
def Untouched (t : Protocol.AttemptRec M) : Prop := ∀ i, t.message i = none
variable (E : EarlyRule) (H : Bytes → Out) (a : Rho × Mat) (s : Pair) (piece : Party → ModPair) (msg : Bytes)
/-- Both tests pass on the values of attempt `t` and its nonce `n`, and the challenge has its 49 nonzero coefficients. These are
the premises of `Completes`. -/
def Signs (t : Protocol.AttemptRec M) (n : Protocol.NonceRec) : Prop :=
  (∃ J σ, PassesBoth E H a s piece n.roles J n.X t.P msg σ) ∧
    Whole (cOf H (fixedMu H (.of a (image a.2 s)) msg) (highBitsOf a.2 n.X t.P))
/-- On the values of attempt `t` and its nonce `n`, the rule at step 3 neither goes on nor aborts, so `E₁` closes the attempt. -/
def Closes (t : Protocol.AttemptRec M) (n : Protocol.NonceRec) : Prop :=
  let c := cOf H (fixedMu H (.of a (image a.2 s)) msg) (highBitsOf a.2 n.X t.P)
  let v (K : Piece) := responsePiece a.2 (gOf n.X) K (n.X K) (t.P K) c (keyPieceAt piece n.roles K)
  ¬ E.opens (image a.2 s) c (highBitsOf a.2 n.X t.P) ((v 0).2 + (v 2).2) (topBits (v 1).2) ∧ ¬ E.drops (topBits (v 1).2)
/-- Some attempt of the list `js` is untouched, has a free nonce and signs, and each attempt before it in the list is untouched
and, if it is on the same nonce, closes. The attempts of the list differ. -/
def SomeSigns (st : Protocol.State M) (js : List ℕ) : Prop :=
  js.Nodup ∧ ∃ before j after t n, js = before ++ j :: after ∧ st.find j = some (t, n) ∧ Untouched t ∧ Free n ∧
    Signs E H a s piece msg t n ∧
    ∀ i ∈ before, ∀ t', st.attempts[i]? = some t' → Untouched t' ∧ (t'.nonce = t.nonce → Closes E H a s piece msg t' n)
end Session

/-- **What a step of signing keeps.** Under every corruption and on every path, one ask of signing leaves the engine's state as it
was, keeps each record of a nonce (`Recorded`), and keeps true records true. So a nonce in stock stays in stock, and a plan that
an honest signer can run beside a corrupt one stays so. The ask leaves each attempt that it does not name as it was, and each
free nonce too, unless the attempt that it names is on that nonce. -/
def SigningKeeps : Prop := ∀ [EarlyRule] (W : World) (F : Field₂) (M : EtaMac) (c : Corruption) (Fpr : PairKey → Sid → Seed F M)
    (key : Party → PairKey) (a : Rho × Mat) (s : Pair) (piece : Party → ModPair) (x : Protocol.Ask M) (z : RState F M)
    (st : Protocol.State M),
  Leaves (fun r => r.2.1 = z ∧ (∀ roles y, Recorded Fpr key z st roles y → Recorded Fpr key z r.2.2 roles y) ∧
      (TrueRecords a.2 piece st → TrueRecords a.2 piece r.2.2) ∧
      (∀ j, attemptOf x ≠ some j → r.2.2.attempts[j]? = st.attempts[j]?) ∧
      ∀ k n, st.nonces[k]? = some n → Free n → (∀ j ∈ attemptOf x, ∀ t ∈ st.attempts[j]?, t.nonce ≠ k) → r.2.2.nonces[k]? = some n)
    (play W c a s piece Fpr key (Net.ask (.sign x)) z st)

/-- **A session signs.** Let no party be corrupt. Take any states with true records and a list of attempts of which some signs
(`SomeSigns`). On every path the session outputs a signature, and the stock verifier accepts it. A list of one attempt is
`Completes` for any attempt in any such state. A list of two attempts on one nonce is a further attempt after a close. -/
def SessionSigns : Prop := ∀ [E : EarlyRule] (H : Bytes → Out) (expandA : Rho → Mat) (F : Field₂) (M : EtaMac)
    (Fpr : PairKey → Sid → Seed F M) (key : Party → PairKey) (p : Party) (a : Rho × Mat) (s : Pair)
    (piece : Party → ModPair) (msg : Bytes) (m₁ : Msg1 M) (m₂ : Msg2 M) (m₃ : Msg3) (js : List ℕ) (z : RState F M)
    (st : Protocol.State M),
  size s.1 ≤ 4 → size s.2 ≤ 4 → ∑ p, piece p = (modq s.1, modq s.2) → TrueRecords a.2 piece st →
  SomeSigns E H a s piece msg st js →
  let W : World := .plain H expandA
  Leaves (fun r => ∃ σ, r.1 = some σ ∧ accepts W.hash 55 (.of a (image a.2 s)) msg σ = pure True)
    (play W ⟨p, false⟩ a s piece Fpr key (Net.signing (session W msg m₁ m₂ m₃ js)) z st)

/-- **What a session keeps.** Let no party be corrupt. Take any states with true records and a list of distinct attempts. On every
path the session leaves the engine's state as it was, keeps each record of a nonce, and keeps the records true. It leaves each
attempt outside the list as it was. It leaves a free nonce as it was if each attempt of the list on that nonce is untouched and
closes. So a close frees its nonce, and a session on other nonces does not touch it. -/
def SessionKeeps : Prop := ∀ [E : EarlyRule] (H : Bytes → Out) (expandA : Rho → Mat) (F : Field₂) (M : EtaMac)
    (Fpr : PairKey → Sid → Seed F M) (key : Party → PairKey) (p : Party) (a : Rho × Mat) (s : Pair)
    (piece : Party → ModPair) (msg : Bytes) (m₁ : Msg1 M) (m₂ : Msg2 M) (m₃ : Msg3) (js : List ℕ) (z : RState F M)
    (st : Protocol.State M),
  TrueRecords a.2 piece st → js.Nodup →
  let W : World := .plain H expandA
  Leaves (fun r => r.2.1 = z ∧ (∀ roles y, Recorded Fpr key z st roles y → Recorded Fpr key z r.2.2 roles y) ∧
      TrueRecords a.2 piece r.2.2 ∧ (∀ j ∉ js, r.2.2.attempts[j]? = st.attempts[j]?) ∧
      ∀ k n, st.nonces[k]? = some n → Free n →
        (∀ j ∈ js, ∀ t ∈ st.attempts[j]?, t.nonce = k → Untouched t ∧ Closes E H a s piece msg t n) → r.2.2.nonces[k]? = some n)
    (play W ⟨p, false⟩ a s piece Fpr key (Net.signing (session W msg m₁ m₂ m₃ js)) z st)

/-- **A session after any delivered batch signs.** Let no party be corrupt. Take any states with true records and a well-formed
plan whose old nonces are in stock. The network runs the schedule and then a session on attempts `js`, new or old. On every path,
if the batch's name was unused and some attempt of the list signs in the state that the batch's true records give
(`joined`), the session outputs a signature that the stock verifier accepts. In that state attempt `k` of the plan has the number
`k` after the earlier attempts, it is untouched, and its nonce is free if it is fresh. -/
def BatchSigns : Prop := ∀ [E : EarlyRule] (H : Bytes → Out) (expandA : Rho → Mat) (F : Field₂) (M : EtaMac)
    (Fpr : PairKey → Sid → Seed F M) (key : Party → PairKey) (p : Party) (a : Rho × Mat) (s : Pair)
    (piece : Party → ModPair) (plan : Plan) (msg : Bytes) (m₁ : Msg1 M) (m₂ : Msg2 M) (m₃ : Msg3) (js : List ℕ)
    (z : RState F M) (st : Protocol.State M),
  size s.1 ≤ 4 → size s.2 ≤ 4 → ∑ p, piece p = (modq s.1, modq s.2) → TrueRecords a.2 piece st →
  plan.Ok → (∀ x ∈ plan.old, InStock Fpr key z st plan.roles x) →
  let W : World := .plain H expandA
  Leaves (fun r => ∃ rq sd ok, r.1.1 = some (rq, sd, ok) ∧ rq.plan = plan ∧ (Unused z sd →
      let st' := joined a.2 piece Fpr key rq sd z st
      (∀ k < plan.attempts.length, ∃ t n, st'.find (st.attempts.length + k) = some (t, n) ∧ Untouched t ∧
        (plan.placeOf k < plan.fresh → Free n)) ∧
      (SomeSigns E H a s piece msg st' js →
        ∃ σ, r.1.2 = some σ ∧ accepts W.hash 55 (.of a (image a.2 s)) msg σ = pure True)))
    (play W ⟨p, false⟩ a s piece Fpr key
      (do pure (← schedule askDealer plan z.runs.length, ← Net.signing (session W msg m₁ m₂ m₃ js))) z st)

/-- The chance that a first batch of one nonce and one attempt signs, with no corrupt party and a uniform function in place of
the PRF: the schedule runs from the empty states, the five steps follow, and `E₁` outputs a signature that the stock verifier
accepts. -/
def firstSigns [EarlyRule] (H : Bytes → Out) (expandA : Rho → Mat) (F : Field₂) (M : EtaMac) (key : Party → PairKey) (p : Party)
    (a : Rho × Mat) (s : Pair) (piece : Party → ModPair) (roles : Roles) (msg : Bytes) (m₁ : Msg1 M) (m₂ : Msg2 M) (m₃ : Msg3) :
    ℝ :=
  let W : World := .plain H expandA
  W.Pr do
    let f ← sample (unif (PairKey → Sid → Seed F M))
    let r ← play W ⟨p, false⟩ a s piece f key
      (do pure (← schedule askDealer ⟨roles, 1, [], [0]⟩ 0, ← Net.signing (deliver W msg m₁ m₂ m₃)))
      (RState.init F M) ⟨[], [], [], []⟩
    r.1.2.elim (pure False) (accepts W.hash 55 (.of a (image a.2 s)) msg)
/-- **A first attempt signs often.** Let the three pair keys differ. Under every rule at step 3, a first batch signs at least
as often as uniform pieces of a nonce and an attempt meet the premises of `Completes`. Under each named rule this is at least
the rate of `HonestRate`: an eighth of the good share less `7/4 · coarse A`. That rate can be zero or less, and both of its terms
are premises on the key, the hash and the matrix. -/
def SignsOften : Prop := ∀ [E : EarlyRule] (H : Bytes → Out) (expandA : Rho → Mat) (F : Field₂) (M : EtaMac)
    (key : Party → PairKey) (p : Party) (a : Rho × Mat) (s : Pair) (piece : Party → ModPair) (roles : Roles) (msg : Bytes)
    (m₁ : Msg1 M) (m₂ : Msg2 M) (m₃ : Msg3),
  Injective key → size s.1 ≤ 4 → size s.2 ≤ 4 → ∑ p, piece p = (modq s.1, modq s.2) →
  (Env.closed.Pr do
      let X ← sample (unif (Piece → NoncePiece)); let P ← sample (unif (Piece → AttemptPiece))
      pure ((∃ J σ, PassesBoth E H a s piece roles J X P msg σ) ∧
        Whole (cOf H (fixedMu H (.of a (image a.2 s)) msg) (highBitsOf a.2 X P)))) ≤
    firstSigns H expandA F M key p a s piece roles msg m₁ m₂ m₃ ∧
  (E.Named → goodShare H (image a.2 s) (fixedMu H (.of a (image a.2 s)) msg) / 8 - 7 / 4 * coarse a.2 ≤
    firstSigns H expandA F M key p a s piece roles msg m₁ m₂ m₃)
end Nunatak.Engine.Delivery
