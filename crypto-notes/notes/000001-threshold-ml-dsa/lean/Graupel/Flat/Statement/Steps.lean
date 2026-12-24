import Graupel.Flat.Statement.Protocol
/-! # Flat Graupel: the state machine -/
noncomputable section
namespace Graupel.Flat
open Classical Finset Function Common
variable {E : Evaluator} {Q' : Type} {R : Q' → Type}

/-- What a party keeps of an attempt: the batch's secret string, the attempt's public data and the first part of the party's share of the nonce. -/
abbrev Kept (E : Evaluator) := Place E × Vec 5 Fq
/-- A batch after P3, which its identifier names. Once the coordinator has returned the sums W, view is their digest. -/
inductive Batch (E : Evaluator)
  | sent (t : Task) (kept : ByAttempt (Kept E))
  | ready (t : Task) (view : Digest) (kept : ByAttempt (Kept E × Rounded))
  | dropped
/-- The state of a run: the first steps of a batch, or a signing run on the attempts I of the batch rid. -/
inductive Run (E : Evaluator)
  | idle
  | coinCommitted (t : Task) (string : Seed) (tid : Digest) (o : Opener) (c : Digest)
  | coinOpened (t : Task) (string : Seed) (tid : Digest) (o : Opener) (L : ByParty Digest)
  | bound (rid : Digest)
  | opened (rid : Digest) (I : Finset Attempt) (μ : Bytes) (view : Digest) (kept : ByAttempt (Kept E × Rounded))
  | told (rid : Digest) (I : Finset Attempt) (μ : Bytes) (view : Digest) (live : ByAttempt (Kept E × Report × Pick))
structure State (E : Evaluator) where
  (secrets : Secrets) (run : ℕ → Run E) (batch : Digest → Option (Batch E))
/-- What starts a run, and the coordinator's messages. -/
inductive Input
  | start (t : Task)
  | sign (signers : Finset Party) (rid : Digest) (attempts : Finset Attempt) (msg : Bytes)
  | coinCommitments (L : ByParty Digest)
  | coinOpeners (o : ByParty Opener)
  | sums (W : Attempt → Rounded)
  | keys (r : ByAttempt Report)
  | values (v' : ByAttempt (Fin P4))
/-- What a party sends. refused answers an input that fits no step, a command that fails its test and a message on a dropped batch, and dropped any other failed test. -/
inductive Output
  | refused | dropped | done
  | coinCommitment (c : Digest) | coinOpener (o : Opener)
  | bodies (rid : Digest) (x : ByAttempt Rounded)
  | keyShares (x : ByAttempt KeyShare)
  | valueShares (x : ByAttempt ValueShare)
  | responseShares (x : ByAttempt (Mark × LockShare × ResponseShare))
variable (X : Acts R E)
/-- The hash of FIPS 204. -/
def Acts.shake (y : Bytes) : Prog Q' R Out := X.oracle (.inner (.inl (.H y)))
/-- The coin of a batch, once each signer's opener fits its commitment. -/
def Acts.toss (t : Task) (tid : Digest) (L : ByParty Digest) (o : ByParty Opener) : Prog Q' R (Option Digest) := do
  let y ← each 128 fun j => if j ∈ t.signers then X.test tid j ((L j).getD 0) ((o j).getD 0) else pure none
  if ∀ j ∈ t.signers, (y j).isSome then some <$> X.oracle (.label (.coin tid L (t.signers.sort.map fun j => (y j).getD 0)))
  else pure none
/-- R2 for one attempt with a pick: the share of v, on a pad that names the hash of ct_v. -/
def Acts.tell (p : Secrets) (view : Digest) (a : Attempt) (x : Kept E × Report × Pick) : Prog Q' R ValueShare := do
  let h ← X.hash (.ciphertext (E.value p.id p.table.toTable x.1.1.block a.position x.2.2.2))
  X.value x.1.1 ⟨view, a, h⟩ x.2.1 x.2.2
/-- R3 for one attempt and the reported value: the lock, on a pad that names ct_v and the halves c1 of all eight
products, and the masked share of z, on a pad that names ct_z. -/
def Acts.close (p : Secrets) (rid : Digest) (I : Finset Attempt) (μ : Bytes) (view : Digest) (a : Attempt)
    (x : (Kept E × Report × Pick) × Fin P4) : Prog Q' R (Mark × LockShare × ResponseShare) := do
  let (((y, z), r, o), v') := x
  let h ← X.hash (.ciphertext (E.value p.id p.table.toTable y.block a.position o.2))
  let halves ← each 8 fun n => X.hash (.half (E.products p.table y.block a.position p.id o.2 r v' n).2)
  let m : Mark := ⟨rid, I, μ, ⟨view, a, ← X.hash (.lock h halves)⟩,
    ⟨view, a, ← X.hash (.ciphertext (p.table.ctResponse o.2))⟩, y.streams, o, r, v'⟩
  (m, ·) <$> X.response y z m
variable (s : State E) (r : ℕ)
def State.put (x : Run E) : State E := { s with run := update s.run r x }
def State.store (rid : Digest) (x : Batch E) : State E := { s with batch := update s.batch rid (some x) }
def State.Alive (rid : Digest) : Prop := ∃ t view kept, s.batch rid = some (.ready t view kept)
/-- One step of run r. -/
def step (x : Input) : Prog Q' R (Output × State E) :=
  let p := s.secrets
  let refuse : Prog Q' R (Output × State E) := pure (.refused, s)
  let stop : Prog Q' R (Output × State E) := pure (.dropped, s.put r .idle)
  let drop (rid : Digest) : Prog Q' R (Output × State E) := pure (.dropped, (s.put r .idle).store rid .dropped)
  match s.run r, x with
  -- P1: draw the batch's string, the only fresh randomness, and commit to a piece of the coin.
  | .idle, .start t => if p.id ∈ t.signers ∧ p.T ≤ #t.signers ∧ ∀ j ∈ t.signers, j.val < p.N then do
      let string ← sample (unif Seed); let tid ← X.hash (.task p.handle t); let y ← X.commit t string tid
      pure (.coinCommitment y.2, s.put r (.coinCommitted t string tid y.1 y.2))
    else refuse
  -- P2: open it, once the list of commitments is fixed and holds the party's own.
  | .coinCommitted t string tid o c, .coinCommitments L => if On (· ∈ t.signers) L ∧ L p.id = some c then
      (fun o => (.coinOpener o, s.put r (.coinOpened t string tid o L))) <$> X.reveal t tid L o else stop
  -- P3: toss the coin, evaluate the blocks, test their bounds, and send the masked share of w for each attempt.
  | .coinOpened t string tid own L, .coinOpeners o => if ¬ (On (· ∈ t.signers) o ∧ o p.id = some own) then stop else
      X.toss t tid L o >>= fun
      | none => stop
      | some coin => do
        let α ← each (t.extra + 1) fun b => do
          let id ← X.oracle (.label (.blockId coin (b.castLE t.extra.2))); (id, ·) <$> X.oracle (.label (.streams id))
        let blocks := List.ofFn fun b => (α b, E.eval p.id p.table.toTable (α b).2)
        let rid ← X.hash (.blocks (← X.hash (.batch tid L coin)) (← blocks.mapM fun b => X.hash (.block b.2)))
        if (∀ b ∈ blocks, E.passes b.2) ∧ s.batch rid = none then do
          let y ← forEach (fun a => blocks[a.val / 7]?) fun a b =>
            let x : Place E := ⟨t.signers, string, (rid, a), b.1.1, b.1.2, b.2⟩; (x, ·) <$> X.body t L x
          pure (.bodies rid fun a => (y a).map (·.2.2),
            (s.put r (.bound rid)).store rid (.sent t fun a => (y a).map fun v => (v.1, v.2.1)))
        else stop
  -- End: the coordinator returns the sums W, which enter the view. Only their form is tested.
  | .bound rid, .sums W => match s.batch rid with
    | some (.sent t kept) => if ∀ a, ¬ t.Has a → W a = 0 then
        (fun view => (.done, (s.put r .idle).store rid (.ready t view fun a => (kept a).map (·, W a)))) <$> X.hash (.sums rid t W)
      else drop rid
    | _ => refuse
  -- R1: on an approved message, take unused attempts and send the shares of their gate keys.
  | .idle, .sign signers rid I msg => match s.batch rid with
    | some (.ready t view kept) => if signers = t.signers ∧ I.Nonempty ∧ ∀ a ∈ I, (kept a).isSome then do
        let μ ← digest X.shake p.table.pk msg; let view' ← X.hash (.request view I μ)
        let taken a := if a ∈ I then kept a else none
        let y ← forEach taken fun a x => X.key x.1.1 ⟨view', a, 0⟩ msg x.2
        pure (.keyShares y, (s.put r (.opened rid I μ view' taken)).store rid
          (.ready t view fun a => if a ∈ I then none else kept a))
      else refuse
    | _ => refuse
  -- R2: test the reported keys, unmask W, pick the challenge, and send the share of v.
  | .opened rid I μ view kept, .keys k =>
      if ¬ s.Alive rid then refuse else if ¬ (On (· ∈ I) k ∧ ∀ a, ∀ y ∈ k a, X.fits y) then drop rid else do
        let view' ← X.hash (.keys view k)
        let c ← forEach (fun a => do pure (← kept a, ← k a)) fun _ x =>
          pick X.shake p.table.A μ (unmasked p.table.wMatrix x.1.2 x.2.key)
        let live a := do pure ((← kept a).1, ← k a, ← (c a).join)
        (fun y => (.valueShares y, s.put r (.told rid I μ view' live))) <$> forEach live (X.tell p view')
  -- R3: send the lock and the masked share of z, for the values that the coordinator reports.
  | .told rid I μ view live, .values v' =>
      if ¬ s.Alive rid then refuse else if ¬ On (fun a => (live a).isSome) v' then drop rid else do
        let view' ← X.hash (.values view v')
        (fun y => (.responseShares y, s.put r .idle)) <$>
          forEach (fun a => do pure (← live a, ← v' a)) (X.close p rid I μ view')
  | _, _ => refuse
end Graupel.Flat
