import Graupel.Turns.Crew.Statement.Protocol
import Graupel.Turns.Whole.Statement.Rows
/-! # Graupel with tokens and by turns: what an honest party does

These are forms 1 and 3 of Graupel by turns. The opening key is shared at degree
f, and a signature needs the approval of T parties, f + 1 ≤ T. A batch names a crew of f + 1 or more members, and a request
to sign names a signer set S of T or more parties. Approvers and helpers are those of Graupel/Turns/Crew. The lock carries
a fresh token of each member at places of its own. A member sends its share of z in a fourth round, and only if the
coordinator returns its token up to small noise. In form 1 the share comes from the table's row on s1. In form 3 it comes
from a share of s1 modulo q.

The steps keep the shapes of Graupel/Statement/Protocol, with these choices and limits.
* A party keeps each batch identifier for the life of the key and stops a second batch under it. The proofs use this memory.
* A party may keep several signing runs on one batch, and a new request abandons no open run.
  A run with no live attempt stays open, and a spent batch is not erased.
* The first message of a signing run also shows the view and the crew, and a failed test of a token gets an answer.
* Lists that rise strictly, the range of v' and the lengths of messages hold by type. The test of the table's hash (C0 in specs/graupel.md),
  the test on the length of the context string, requests for the key file, orders to abandon a run, timers and devices
  that only approve are not modelled.
* The size of the crew fixes the row, so the digest of the task stands for the hash of the task and the row.
* The dealer gives the table and no key file. The key file of specs/graupel-keygen.md holds a signature on a hash of its report, which the
  adversary may ask for by a command to sign, and which then counts as approved.
* The inputs of the PRF name the size of a token and the guard on z (see Keyed).
* In form 3 all builds form the same weights and the same product with the share of s1. So no claim needs the hash of the
  weights, and builds that differ there are not covered. -/
noncomputable section
namespace Graupel.Turns.Whole
open Classical Finset Function Common
open Crew (Direction Approval Session Mask xorAll)

/-- The sizes of Graupel by turns, and the form: exact is false in form 1 and true in form 3. -/
structure Sizes extends Crew.Sizes where (exact : Bool)

/-! ## What a party hashes and calls -/
/-- The new inputs of the hash: the group key, the first view of a signing run, and the members' weights (form 3). -/
inductive Named
  | key (pub : Published) (Z : Sizes)
  | request (view : Digest) (attempts : Finset Attempt) (signers : Finset Party) (μ : Bytes)
  | weights (w : List Fq)
/-- The new inputs of the PRF: a token, from the party's own key and the string of the batch, a pad on z, and an approval
key, from the key of a pair. T and g fix the type of the answer. They follow from the view unless the hash collides. -/
inductive Keyed
  | token (i : Party) (string : Seed) (T : ℕ) (x : Context)
  | pad (i j : Party) (g : Fin 9) (x : Context)
  | approvalKey (d : Direction)
abbrev Keyed.Ans : Keyed → Type | token _ _ T _ => Token T | pad _ _ g _ => Response g | approvalKey _ => Key
/-- One hash and one PRF on Graupel's inputs and the new ones, and the PRF under an approval key. -/
structure Primitives (E : Evaluator) where
  (hash : HashInput E ⊕ Named → Digest) (prf : Key → (x : PrfInput ⊕ Keyed) → Two PrfInput.Ans Keyed.Ans x)
  (approve : Key → Approval → Key)
/-- A party's new calls: the oracle for masks, the hash and the PRF on new inputs, and an approval value under its key
with another party. -/
inductive Extra | mask (q : Mask) | hash (x : Named) | prf (j : Party) (x : Keyed) | approval (other : Party) (x : Approval)
abbrev Extra.Ans : Extra → Type | mask _ => Opener | hash _ => Digest | prf _ x => x.Ans | approval .. => Key
abbrev Code (E : Evaluator) := Prog (Call E ⊕ Extra) (Two Call.Ans Extra.Ans)
variable {E : Evaluator} {β : Type}
/-- Graupel's code, as code of this scheme. -/
def old (p : Graupel.Code E β) : Code E β := p.via fun x => call (Sum.inl x)
def new (x : Extra) : Code E x.Ans := call (Sum.inr x)
/-- One value for each party of a set. -/
def among (D : Finset Party) (f : Party → Code E Key) : Code E (ByParty Key) :=
  each 128 fun j => if j ∈ D then some <$> f j else pure none
variable (Z : Sizes) (p : Secrets) (A : Finset Party)
/-- The gate value of the pair of the party and j, on a view and toward a receiver. -/
def gateValue (view : Digest) (j towards : Party) : Code E Key :=
  call (Sum.inl (Call.prf j (.gate (min p.id j) (max p.id j) view towards)))
/-- The approval value of the pair of the party and j, toward a receiver. -/
def approvalValue (rid : Digest) (S : Finset Party) (μ : Bytes) (j towards : Party) : Code E Key :=
  new (.approval j ⟨⟨min p.id j, max p.id j, p.handle, towards⟩, rid, S, μ⟩)
/-- The two keys of a session's masks: the xor of the gate values of all other members, and the xor of the approval
values of all approvers. -/
def maskKeys (x : Session) : Code E (Key × Key) := do
  let own ← among (x.crew.erase p.id) fun j => gateValue p x.view j p.id
  (xorAll own, xorAll ·) <$> among (x.signers \ x.crew) fun j => approvalValue p x.rid x.signers x.μ j p.id
/-- The party's pad on z. The pads of all members in one context add up to 0. -/
def padResponse (g : Fin 9) (x : Context) : Code E (Response g) := (fun v => ∑ j, if p.id < j then v j else -v j) <$>
  each 128 fun j => if j ∈ A.erase p.id then new (.prf j (.pad (min p.id j) (max p.id j) g x)) else pure 0

/-! ## The steps on one attempt -/
/-- P3: as in Graupel, with the body on 14 - drop bits. -/
def commitW (string : Seed) (rid : Digest) (a : Attempt) (b : E.Block) : Graupel.Code E (Kept E × Digest × Rounded) := do
  let x := readNonce a.position fun j => phaseShare p A (E.ctNonce b j)
  let u ← coins p string .wideNoise ⟨rid, a, 0⟩; let u' ← coins p string .narrowNoise ⟨rid, a, 0⟩
  let y : Pair := (fun i => smudge E .wide q (x (i.castAdd _)) (u i), fun i => smudge E .narrow q (x (i.natAdd _)) (u' i))
  let v ← pad p A .w ⟨rid, a, 0⟩
  let r ← coins p string .wOpener ⟨rid, a, 0⟩; let c ← oracle (.wCommit rid a p.id r)
  pure (⟨string, b, modq y.1, r⟩, c.1, lowBits (drop #A) (c.2 + roundCoarse (drop #A) (image p.table.A y + v)))
/-- The seven bits that a member sends at each place of the lock. -/
abbrev LockBits := LockPlace → ZMod 128
/-- R3, for the reported value v': the share of the lock with a fresh token. The last part of the context is LockHash. -/
def shareLock (rid view : Digest) (a : Attempt) (k : (Kept E × Pick) × Fin P4) : Code E (LockBits × Token #A) := do
  let ((kept, ctilde, c), v') := k
  let ct (j : Fin 5) := E.switch p.id p.table j (E.lockInput p.id p.table kept.block a.position c v' j)
  let h ← old (hash (.ciphertext (E.valueAt p.id p.table kept.block a.position c)))
  let halves ← old (each 5 fun j => hash (.half (ct j).2))
  let x : Context := ⟨view, a, ← old (hash (.lock h halves))⟩
  let B ← old (each 5 fun j => oracle (.lockMatrix rid a ctilde (lockTag j v')))
  let tk ← new (.prf p.id (.token p.id kept.string #A x))
  let u ← old (coins p kept.string .lockNoise x); let v ← old (pad p A .lock x)
  pure (fun π => if π.val < lockLength #A then
    topBits (smudge E .lock (2 ^ 11) (lockValues p A B ct π) (u π) + (16 * ownPlaces A p.id tk π : ℕ) + v π) else 0, tk)
/-- R4, once the token has come back: the padded share of z. s1 is the party's share of s1, which form 3 alone reads. -/
def shareResponse (s1 : Vec 5 Fq) (view : Digest) (a : Attempt) (k : Kept E × Pick) : Code E (Response (guard Z.exact #A)) :=
  let g := guard Z.exact #A; let c := k.2.2
  if Z.exact then do
    let x : Context := ⟨view, a, ← new (.hash (.weights (A.sort.map (weight A))))⟩
    (fun v i => ((k.1.y + scale c (weight A p.id • s1)) i).val + v i) <$> padResponse p A g x
  else do
    let ct := p.table.ctResponse c
    let x : Context := ⟨view, a, ← old (hash (.ciphertext ct))⟩
    let u ← old (coins p k.1.string .responseNoise x)
    (fun v i => (2 ^ g.val * (k.1.y i).val : ℕ) +
      smudge E .flood (q * 2 ^ g.val) (coefficients (phaseShare p A ct) (i.castLE (by decide))) (u i) + v i) <$> padResponse p A g x

/-! ## The state machine -/
/-- The state of a run. locked follows R3, and holds the live attempts with their tokens. -/
inductive Run (E : Evaluator)
  | idle
  | coinCommitted (t : Task) (string : Seed) (tid : Digest) (r : Opener) (c : Digest)
  | coinOpened (t : Task) (string : Seed) (tid : Digest) (r : Opener) (L : ByParty Digest)
  | bound (rid : Digest)
  | opened (t : Task) (rid view : Digest) (μ : Bytes) (x : Bodies) (kept : ByAttempt (Kept E))
  | told (t : Task) (rid view : Digest) (live : ByAttempt (Kept E × Pick))
  | locked (t : Task) (rid view : Digest) (live : ByAttempt ((Kept E × Pick) × Token #t.signers))
structure State (E : Evaluator) where
  (secrets : Secrets) (s1 : Vec 5 Fq) (run : ℕ → Run E) (batch : Digest → Option (Batch E))
/-- What starts a run, and the coordinator's messages. reply returns the sums at the member's places for one attempt. -/
inductive Input
  | start (t : Task)
  | opening (signers : Finset Party) (rid : Digest) (attempts : Finset Attempt) (msg : Bytes)
  | approval (signers : Finset Party) (rid : Digest) (members : Finset Party) (msg : Bytes)
  | coinCommitments (L : ByParty Digest)
  | coinOpeners (r : ByParty Opener)
  | bodies (x : Bodies)
  | openers (r : Attempt → ByParty Opener)
  | values (v' : ByAttempt (Fin P4))
  | reply (a : Attempt) (x : List (ZMod 128))
/-- What a party sends. refused answers an input that fits no step, dropped a failed test that ends the batch, and failed
a reply that fails the test of the token. -/
inductive Output
  | refused | dropped | done | failed
  | coinCommitment (c : Digest) | coinOpener (r : Opener)
  | commitments (rid : Digest) (x : ByAttempt (Digest × Rounded))
  | openers (view : Digest) (crew : Finset Party) (masked : ByAttempt Opener) (gates : ByParty Key)
  | approvals (values : ByParty Key)
  | valueShares (x : ByAttempt ValueShare)
  | locks (x : ByAttempt LockBits)
  | response (g : Fin 9) (z : Response g)
variable (s : State E) (r : ℕ)
def State.put (x : Run E) : State E := { s with run := update s.run r x }
def State.store (rid : Digest) (x : Batch E) : State E := { s with batch := update s.batch rid (some x) }
def State.Alive (rid : Digest) : Prop := ∃ t view x kept, s.batch rid = some (.ready t view x kept)
/-- One step of run r. The threshold p.T in the party's record is f + 1. -/
def step (x : Input) : Code E (Output × State E) :=
  let p := s.secrets
  let refuse : Code E (Output × State E) := pure (.refused, s)
  let stop : Code E (Output × State E) := pure (.dropped, s.put r .idle)
  let abort (rid : Digest) : Code E (Output × State E) := pure (.dropped, (s.put r .idle).store rid .dropped)
  match s.run r, x with
  -- P1: draw the batch's string, the only fresh randomness, and commit to a piece of the coin.
  | .idle, .start t =>
    if p.id ∈ t.signers ∧ p.T ≤ #t.signers ∧ (Z.approvers ∨ Z.T ≤ #t.signers) ∧ ∀ j ∈ t.signers, j.val < p.N then old do
      let string ← sample (unif Seed); let tid ← hash (.task p.handle t)
      let o ← coins p string .coinOpener ⟨tid, 0, 0⟩; let c ← oracle (.coinCommit tid p.id o)
      pure (.coinCommitment c.1, s.put r (.coinCommitted t string tid o c.1))
    else refuse
  -- P2: open it, once the list of commitments is fixed and holds the party's own.
  | .coinCommitted t string tid o c, .coinCommitments L => if On (· ∈ t.signers) L ∧ L p.id = some c then
      pure (.coinOpener o, s.put r (.coinOpened t string tid o L)) else stop
  -- P3: toss the coin, evaluate the blocks, test their noise bounds, and commit to w for each attempt.
  | .coinOpened t string tid own L, .coinOpeners o => if ¬ (On (· ∈ t.signers) o ∧ o p.id = some own) then stop else
      old (openAll t.signers (fun j o => oracle (.coinCommit tid j o)) L o) >>= fun
      | none => stop
      | some pieces => old do
        let coin ← oracle (.coin tid L (t.signers.sort.map fun j => (pieces j).getD 0))
        let α ← each (t.extra + 1) fun b => oracle (.blockId coin (b.castLE t.extra.2)) >>= fun id => oracle (.streams id)
        let blocks := List.ofFn fun b => E.eval p.table (α b)
        let rid ← hash (.blocks (← hash (.batch tid L coin)) (← blocks.mapM fun b => hash (.block b)))
        if (∀ b ∈ blocks, E.passes b) ∧ s.batch rid = none then do
          let y ← forEach (fun a => blocks[a.val / 7]?) (commitW p t.signers string rid)
          pure (.commitments rid fun a => (y a).map (·.2),
            (s.put r (.bound rid)).store rid (.committed t fun a => (y a).map fun v => (v.1, v.2.1)))
        else pure (.dropped, s.put r .idle)
  -- End: the coordinator returns the sums of the bodies, on 14 - drop bits, and the lists of commitments.
  | .bound rid, .bodies x => match s.batch rid with
    | some (.committed t kept) =>
      if ∀ a, On (fun j => j ∈ t.signers ∧ t.Has a) (x a).2 ∧ lowBits (drop #t.signers) (x a).1 = (x a).1 ∧
          (kept a).elim ((x a).1 = 0) fun v => (x a).2 p.id = some v.2 then
        (fun view => (.done, (s.put r .idle).store rid (.ready t view x fun a => (kept a).map (·.1)))) <$> old (hash (.bodies rid x))
      else abort rid
    | _ => refuse
  -- Approve (the consent of the application is the game's command): read the public key and the pairs' keys, draw nothing and keep nothing.
  | _, .approval S rid members msg => if Z.Approves p.id S members then do
      let μ ← old (digest shake p.table.pk msg)
      (fun v => (.approvals v, s)) <$> among members fun j => approvalValue p rid S μ j j
    else refuse
  -- R1: take unused attempts and send their openers under masks that need the gate value of each other member
  -- and the approval value of each approver.
  | .idle, .opening S rid I msg => match s.batch rid with
    | some (.ready t view x kept) => if Z.Opens S t.signers I kept then do
        let A := t.signers
        let μ ← old (digest shake p.table.pk msg); let view' ← new (.hash (.request view I S μ))
        let session : Session := ⟨view', p.id, rid, A, S, μ⟩
        let keys ← maskKeys p session; let others ← among (A.erase p.id) fun j => gateValue p view' j j
        let taken a := if a ∈ I then kept a else none
        let masked ← each 56 fun a => (taken a).elim (pure none) fun k =>
          (fun y => some (xor k.opener y)) <$> new (.mask ⟨session, a, keys⟩)
        pure (.openers view' A masked others, (s.put r (.opened t rid view' μ x taken)).store rid
          (.ready t view x fun a => if a ∈ I then none else kept a))
      else refuse
    | _ => refuse
  -- R2: recover w, pick the challenge, and send the share of v.
  | .opened t rid view μ x kept, .openers o =>
      if ¬ s.Alive rid then refuse else if ¬ ∀ a, On (fun j => j ∈ t.signers ∧ (kept a).isSome) (o a) ∧
          ∀ v ∈ kept a, o a p.id = some v.opener then abort rid else old do
        let c ← forEach kept fun a _ => openAll t.signers (fun j o => oracle (.wCommit rid a j o)) (x a).2 (o a) >>= fun
          | none => pure none
          | some streams => some <$>
              pickChallenge p.table.A μ (widen (drop #t.signers) ((x a).1 - ∑ j ∈ t.signers, (streams j).getD 0))
        if ∃ a, c a = some none then pure (.dropped, (s.put r .idle).store rid .dropped) else do
          let live a := do pure (← kept a, ← (c a).join.join)
          let view' ← hash (.openers view o)
          (fun y => (.valueShares y, s.put r (.told t rid view' live))) <$> forEach live (shareValue p t.signers view')
  -- R3: send the lock with a fresh token, for the values that the coordinator reports.
  | .told t rid view live, .values v' =>
      if ¬ s.Alive rid then refuse else if ¬ On (fun a => (live a).isSome) v' then abort rid else do
        let view' ← old (hash (.values view v'))
        let y ← each 56 fun a => (do pure (← live a, ← v' a) : Option _).elim (pure none) fun k =>
          some <$> shareLock p t.signers rid view' a k
        pure (.locks fun a => (y a).map (·.1), s.put r (.locked t rid view' fun a => do pure (← live a, (← y a).2)))
  -- R4: test the returned token once, erase the attempt, and respond only if the test passes.
  | .locked t rid view live, .reply a x => if ¬ s.Alive rid then refuse else match live a with
      | none => refuse
      | some (k, tk) => if x.length = places #t.signers then
          let s' := s.put r (.locked t rid view (update live a none))
          if Accepted #t.signers (fun i => x.getD i 0) tk then
            (fun z => (.response _ z, s')) <$> shareResponse Z p t.signers s.s1 view a k
          else pure (.failed, s')
        else abort rid
  | _, _ => refuse
end Graupel.Turns.Whole
