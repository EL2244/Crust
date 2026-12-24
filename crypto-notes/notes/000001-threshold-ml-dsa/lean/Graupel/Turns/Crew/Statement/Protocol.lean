import Graupel.Statement.Protocol
/-! # Graupel by turns: what an honest party does

The opening key is shared at degree f, and a signature needs the approval of T parties, f + 1 ≤ T. A batch names a crew
of f + 1 or more members, who run Graupel's steps. A request to sign names a signer set S of T or more parties. A party
of S outside the crew is an approver: it sends one value for each member and holds no part of the batch. A member
outside S is a helper, and its application is not asked. This is form 0 of Graupel by turns, in which an approval names its batch: the lock carries Graupel's unlock strings.
Here the form is taken whole, so the last round sends the lock and the masked share of z together. OnRequest has the form that sends the share on request.

Two steps are new, the first online round and the approval. All other steps are those of Graupel/Statement/Protocol,
with the crew as the signers and f + 1 as the threshold. As there, a party may keep several signing runs on one batch at a time. As there too, a party keeps each batch identifier
for the life of the key and stops a second batch under it. The proofs here use this memory. The digest that names the key is Graupel's at threshold f + 1, so it
does not hash T or the form, which are constants
of the scheme here. Requests for the key file, the test on the length of the context string, orders to abandon a run,
timers, devices that only approve, and forms 1 and 3 (tokens) are not modelled. -/
noncomputable section
namespace Graupel.Turns.Crew
open Classical Finset Function Common

/-- At most f parties are corrupt, T parties approve, and N parties hold shares. approvers says whether a signer set may
hold parties outside the crew. -/
structure Sizes where (f T N : ℕ) (approvers : Bool)
/-- The input that gives the approval key of the pair lo < hi toward the receiver. -/
structure Direction where (lo hi : Party) (handle : Digest) (receiver : Party)
/-- The input of an approval value: the direction, the batch, the signer set and μ. -/
structure Approval extends Direction where (rid : Digest) (signers : Finset Party) (μ : Bytes)
/-- Graupel's hash and PRF, the PRF of a pair's key on directions, and the PRF under an approval key. -/
structure Primitives (E : Evaluator) extends Graupel.Primitives E where
  (approvalKey : Key → Direction → Key) (approve : Key → Approval → Key)
/-- A member's signing run, as its masks name it. -/
structure Session where (view : Digest) (party : Party) (rid : Digest) (crew signers : Finset Party) (μ : Bytes)
/-- The input of the oracle for masks: a session, an attempt, the key from the members' gate values and the key from the
approvals. -/
structure Mask where (session : Session) (attempt : Attempt) (keys : Key × Key)
/-- A party's new calls: the oracle for masks, and an approval value under its key with another party. -/
inductive Extra | mask (q : Mask) | approval (other : Party) (x : Approval)
abbrev Extra.Ans : Extra → Type | mask _ => Opener | approval .. => Key
abbrev Code (E : Evaluator) := Prog (Call E ⊕ Extra) (Two Call.Ans Extra.Ans)
variable {E : Evaluator} {β : Type}
/-- Graupel's code, as code of this scheme. -/
def old (p : Graupel.Code E β) : Code E β := p.via fun x => call (Sum.inl x)
/-- One value for each party of a set. -/
def among (D : Finset Party) (f : Party → Code E Key) : Code E (ByParty Key) :=
  each 128 fun j => if j ∈ D then some <$> f j else pure none
/-- The xor of all entries. -/
def xorAll (v : ByParty Key) : Key := ((List.finRange 128).filterMap v).foldl xor 0
/-- A set of parties as 128 bytes. The first view of a signing run hashes them ahead of μ. -/
def code (S : Finset Party) : Bytes := List.ofFn fun j : Party => if j ∈ S then 1 else 0
variable (Z : Sizes) (p : Secrets)
/-- The gate value of the pair of the party and j, on a view and toward a receiver. -/
def gateValue (view : Digest) (j towards : Party) : Code E Key :=
  call (Sum.inl (Call.prf j (.gate (min p.id j) (max p.id j) view towards)))
/-- The approval value of the pair of the party and j, toward a receiver. -/
def approvalValue (rid : Digest) (S : Finset Party) (μ : Bytes) (j towards : Party) : Code E Key :=
  call (Sum.inr (Extra.approval j ⟨⟨min p.id j, max p.id j, p.handle, towards⟩, rid, S, μ⟩))
/-- The two keys of a session's masks: the xor of the gate values of all other members, and the xor of the approval
values of all approvers. -/
def maskKeys (x : Session) : Code E (Key × Key) := do
  let own ← among (x.crew.erase p.id) fun j => gateValue p x.view j p.id
  (xorAll own, xorAll ·) <$> among (x.signers \ x.crew) fun j => approvalValue p x.rid x.signers x.μ j p.id
/-- The signer set has T or more parties, all of which hold shares. -/
def Sizes.Takes (S : Finset Party) : Prop := Z.T ≤ #S ∧ ∀ j ∈ S, j.val < Z.N

/-- A request of the first online round, a request to approve toward some members, or an input of Graupel's steps. -/
inductive Input
  | opening (signers : Finset Party) (rid : Digest) (attempts : Finset Attempt) (msg : Bytes)
  | approval (signers : Finset Party) (rid : Digest) (members : Finset Party) (msg : Bytes)
  | other (x : Graupel.Input)
/-- A member's message, with the crew of its batch in the first online round, or the values of an approver. -/
inductive Output
  | openers (view : Digest) (crew : Finset Party) (masked : ByAttempt Opener) (gates : ByParty Key)
  | approvals (values : ByParty Key)
  | other (y : Graupel.Output)
variable (s : State E) (r : ℕ)
/-- The tests of the first online round on the request, for a batch of the crew A with the unused attempts kept. -/
def Sizes.Opens (S A : Finset Party) (I : Finset Attempt) (kept : ByAttempt (Kept E)) : Prop :=
  Z.Takes S ∧ (Z.approvers ∨ S ⊆ A) ∧ I.Nonempty ∧ ∀ a ∈ I, (kept a).isSome
/-- The tests of an approver. -/
def Sizes.Approves (i : Party) (S members : Finset Party) : Prop :=
  Z.approvers ∧ Z.Takes S ∧ i ∈ S ∧ i ∉ members ∧ ∀ j ∈ members, j.val < Z.N
/-- One step of run r. -/
def step : Input → Code E (Output × State E)
  -- The first online round: the view holds S, and the mask on the openers needs the gate value of each other member
  -- and the approval value of each approver.
  | .opening S rid I msg => match s.run r, s.batch rid with
    | .idle, some (.ready t view x kept) => if Z.Opens S t.signers I kept then do
        let p := s.secrets; let A := t.signers
        let μ ← old (digest shake p.table.pk msg); let view' ← old (hash (.request view I (code S ++ μ)))
        let session : Session := ⟨view', p.id, rid, A, S, μ⟩
        let keys ← maskKeys p session; let others ← among (A.erase p.id) fun j => gateValue p view' j j
        let taken a := if a ∈ I then kept a else none
        let masked ← each 56 fun a => (taken a).elim (pure none) fun k =>
          (fun y => some (xor k.opener y)) <$> call (Sum.inr (Extra.mask ⟨session, a, keys⟩))
        pure (.openers view' A masked others, (s.put r (.opened t rid view' μ x taken)).store rid
          (.ready t view x fun a => if a ∈ I then none else kept a))
      else pure (.other .refused, s)
    | _, _ => pure (.other .refused, s)
  -- The approval reads no table and no share, draws nothing and keeps nothing.
  | .approval S rid members msg => if Z.Approves s.secrets.id S members then do
      let μ ← old (digest shake s.secrets.table.pk msg)
      (fun v => (.approvals v, s)) <$> among members fun j => approvalValue s.secrets rid S μ j j
    else pure (.other .refused, s)
  | .other x => (fun y => (.other y.1, y.2)) <$> old (Graupel.step s r x)
end Graupel.Turns.Crew
