import Graupel.Statement.Setup
/-! # Graupel: what an honest party does

A party keeps its Shamir share of the opening key, one PRF key for each other party and one of its own for coins. It
prepares attempts in batches before any message is known (steps B1 to B4), and signs in three rounds (steps W1 to W3).
The coordinator relays all messages, so each step reads a list that the adversary chose. A failed test on such a list
drops the batch with all its signing runs. A command that fails its test (steps B1 and W1) is refused and changes
nothing.

The specification names the steps P1 (B1), P2 (B2), P3 (B3 and B4), End (the step on the bodies) and R1 to R3 (W1 to W3).
A party here keeps each batch identifier for the life of the key and stops a second batch under it. The specification
has no such memory: its party erases a finished batch, and one batch for each identifier is a duty that no check
enforces. A party here may also keep several signing runs on one batch at a time, where the specification allows one.
-/
noncomputable section
namespace Graupel
open Classical Finset Function Common

/-! ## What a party hashes and sends -/
/-- A batch of extra + 1 blocks for one set of signers. -/
structure Task where (signers : Finset Party) (extra : Fin 8)
def Task.Has (t : Task) (a : Attempt) : Prop := a.val < 7 * (t.extra + 1)
/-- The coordinator's reply to B4: for each attempt, the sum of the bodies and the list of commitments. -/
abbrev Bodies := Attempt → Rounded × ByParty Digest
/-- The inputs of the collision-resistant hash. Each line but two stands for an injective encoding under its own label. The line sharing stands for the
specification's kid, which reads t1 and the table's hash in place of t and the table, so fixed pairs of its inputs collide; no step of a party hashes it, so
toCollision does not list it. The line block stands for BlockHash, a hash of the block's bounds and of the digests of its 137 ciphertexts. -/
inductive HashInput (E : Evaluator)
  | sharing (pub : Published) (T N : ℕ)
  | task (handle : Digest) (t : Task)
  | batch (tid : Digest) (commitments : ByParty Digest) (coin : Digest)
  | block (b : E.Block)
  | blocks (sid : Digest) (blocks : List Digest)
  | bodies (view : Digest) (x : Bodies)
  | request (view : Digest) (attempts : Finset Attempt) (μ : Bytes)
  | openers (view : Digest) (x : Attempt → ByParty Opener)
  | values (view : Digest) (x : ByAttempt (Fin P4))
  | ciphertext (ct : Ciphertext)
  | half (c : RQ)
  | lock (ctv : Digest) (halves : Fin 5 → Digest)
/-- The four values that a party masks with pairwise pads. -/
inductive Masked | w | value | lock | response
abbrev Masked.Pad : Masked → Type
  | w => Vec 6 Fq | value => ValueShare | lock => LockShare | response => ResponseShare
instance : (m : Masked) → AddCommGroup m.Pad | .w | .value | .lock | .response => inferInstance
/-- The uses of secret coins. A value of noise reads 20 strings of 16 bytes. -/
inductive Use | coinOpener | wideNoise | narrowNoise | wOpener | valueNoise | unlock | lockNoise | responseNoise
abbrev NoiseBytes := Fin 20 → Fin 16 → Fin 256
abbrev Use.Coins : Use → Type
  | coinOpener | wOpener => Opener | unlock => Key | wideNoise | responseNoise => Fin (5 * 256) → NoiseBytes
  | narrowNoise => Fin (6 * 256) → NoiseBytes | valueNoise => Fin 1 → NoiseBytes | lockNoise => LockPlace → NoiseBytes
/-- Where a pad or a coin is used: the digest of the party's view, the attempt, and a hash of ciphertexts. For v and z it
is the hash of the ciphertext that the party decrypts. For the lock it is the specification's LockHash, a hash of the
hashes of ct_v and of the halves c1 of the lock's five ciphertexts. LockHash leaves out the halves c0 of these five, the
encryption of 1 - b, c~ and the lock's matrices. So parties with different views, ct_v or halves c1 name different pads
on the lock, unless the hash collides.

The five halves guard against builds that form the products differently (Evaluator.switch). Pads on ct_v alone would
cancel between such builds, and the sum of the locks would show a function of the opening key (Witness/Builds). The
hash on the pads of v guards in the same way against builds that form another ct_v (Evaluator.valueAt, with the control
in Witness/Builds/Value). The hash on the pads of z does no work in this model, since ct_z is an exact product. -/
structure Context where (view : Digest) (attempt : Attempt) (ciphertexts : Digest)
/-- The inputs of the PRF. Pads and gate values come from the key of the pair i < j. Coins come from a party's own key
and the fresh string of the batch. -/
inductive PrfInput
  | pad (i j : Party) (m : Masked) (x : Context)
  | gate (i j : Party) (view : Digest) (towards : Party)
  | coins (i : Party) (string : Seed) (u : Use) (x : Context)
abbrev PrfInput.Ans : PrfInput → Type | pad _ _ m _ => m.Pad | gate .. => Key | coins _ _ u _ => u.Coins
/-- The hash function and the PRF, as fixed functions. -/
structure Primitives (E : Evaluator) where
  (hash : HashInput E → Digest) (prf : Key → (x : PrfInput) → x.Ans)
/-- A party's code calls a random oracle, the hash, or the PRF under its key with party j, where j may be itself. -/
inductive Call (E : Evaluator) | oracle (z : Oracle) | hash (x : HashInput E) | prf (j : Party) (x : PrfInput)
abbrev Call.Ans {E : Evaluator} : Call E → Type | oracle z => z.Ans | hash _ => Digest | prf _ x => x.Ans
abbrev Code (E : Evaluator) := Prog (Call E) Call.Ans
variable {E : Evaluator} {β γ : Type} {n : ℕ}
def oracle (z : Oracle) : Code E z.Ans := call (Call.oracle z)
def hash (x : HashInput E) : Code E Digest := call (Call.hash x)
/-- The hash of FIPS 204. -/
def shake (x : Bytes) : Code E Out := oracle (.H x)
/-- The list has an entry exactly where p holds. -/
def On (p : Fin n → Prop) (L : Fin n → Option β) : Prop := ∀ k, (L k).isSome ↔ p k
/-- Runs f on each entry of a list. -/
def forEach (L : Fin n → Option β) (f : Fin n → β → Code E γ) : Code E (Fin n → Option γ) :=
  each n fun k => (L k).elim (pure none) fun v => some <$> f k v

/-! ## Noisy decryption shares -/
/-- The four widths of noise: about 7,887.6 and 1,315.0 on the two parts of the nonce, 4.251 on the lock, and 2.002 on
v and z. -/
inductive Noise | wide | narrow | lock | flood
/-- A draw lies on the grid 2 ^ -bits. -/
def Noise.bits : Noise → ℕ | wide => 43 | narrow => 45 | lock => 54 | flood => 55
/-- A weighted sum of 20 draws from a table for the discrete Gaussian of width 13.2. -/
def Noise.value (d : Noise) (u : NoiseBytes) : ℤ :=
  let last := match d with | wide => 587 * 2 ^ 43 | narrow => 765 * 2 ^ 42 | lock => 650 * 2 ^ 43 | flood => 611 * 2 ^ 43
  ∑ j : Fin 20, (chainWeights 19 last).getD j 0 * tableScan (u j)
variable (E) in
/-- Scales x from the modulus Q to the modulus m, adds noise from the bytes u, and rounds to an integer. -/
def smudge (d : Noise) (m : ℕ) (x : ZQ) (u : NoiseBytes) : ℤ := roundGrid d.bits (E.scaled d.bits m x) (d.value u)
/-- What a party holds for the life of the key. handle is a public digest that names the key and its sharing. keys j is
the key that the party shares with j, and keys id is its own. -/
structure Secrets where (id : Party) (T N : ℕ) (table : Table) (handle : Digest) (share : RQ) (keys : Party → Key)
/-- The Lagrange weight of party j at 0, for the signer set S. -/
def lagrange (S : Finset Party) (j : Party) : ZQ :=
  ∏ k ∈ S.erase j, (0 - (k.val + 1 : ℕ)) * Ring.inverse (((j.val + 1 : ℕ) : ZQ) - (k.val + 1 : ℕ))
variable (p : Secrets) (S : Finset Party)
/-- The party's additive share of the phase of ct. The least signer adds c0. -/
def phaseShare (ct : Ciphertext) : RQ := ct.2 * (lagrange S p.id • p.share) + if IsLeast (S : Set Party) p.id then ct.1 else 0
/-- The party's pad. The pads of all signers in one context add up to 0. -/
def pad (m : Masked) (x : Context) : Code E m.Pad := (fun v => ∑ j, if p.id < j then v j else -v j) <$>
  each 128 fun j => if j ∈ S.erase p.id then call (Call.prf j (.pad (min p.id j) (max p.id j) m x)) else pure 0
def coins (string : Seed) (u : Use) (x : Context) : Code E u.Coins := call (Call.prf p.id (.coins p.id string u x))

/-! ## Preprocessing -/
/-- What a party keeps of an attempt: the batch's string, its block, the first part of its share of the nonce, and the
opener. -/
structure Kept (E : Evaluator) where (string : Seed) (block : E.Block) (y : Vec 5 Fq) (opener : Opener)
/-- Opens the commitments of all signers, and gives their streams if each opener fits. -/
def openAll (commit : Party → Opener → Code E (Digest × β)) (L : ByParty Digest) (r : ByParty Opener) :
    Code E (Option (Party → Option β)) :=
  (fun y => if ∀ j ∈ S, (y j).map (·.1) = L j then some fun j => (y j).map (·.2) else none) <$>
    each 128 fun j => if j ∈ S then some <$> commit j ((r j).getD 0) else pure none
/-- B4, for one attempt: convert the nonce to a noisy share y, and commit to a stream that hides the padded share of w. -/
def commitW (string : Seed) (rid : Digest) (a : Attempt) (b : E.Block) : Code E (Kept E × Digest × Rounded) := do
  let x := readNonce a.position fun j => phaseShare p S (E.ctNonce b j)
  let u ← coins p string .wideNoise ⟨rid, a, 0⟩; let u' ← coins p string .narrowNoise ⟨rid, a, 0⟩
  let y : Pair := (fun i => smudge E .wide q (x (i.castAdd _)) (u i), fun i => smudge E .narrow q (x (i.natAdd _)) (u' i))
  let v ← pad p S .w ⟨rid, a, 0⟩
  let r ← coins p string .wOpener ⟨rid, a, 0⟩; let c ← oracle (.wCommit rid a p.id r)
  pure (⟨string, b, modq y.1, r⟩, c.1, c.2 + round14 (image p.table.A y + v))

/-! ## Signing -/
def xor (a b : Fin n → Fin 256) : Fin n → Fin 256 := fun i => a i ^^^ b i
/-- W1: the openers, masked so that they open only once each other honest signer has sent on the same view, and the gate values
for the other signers. -/
def gated (view : Digest) (r : ByAttempt Opener) : Code E (ByAttempt Opener × ByParty Key) := do
  let value (towards : Party → Party) := forEach (fun j => if j ∈ S.erase p.id then some () else none) fun j _ =>
    call (Call.prf j (.gate (min p.id j) (max p.id j) view (towards j)))
  let own ← value fun _ => p.id; let others ← value id
  let κ := ((List.finRange 128).filterMap own).foldl xor 0
  (·, others) <$> forEach r fun a o => xor o <$> oracle (.gate view p.id κ a)
/-- The commitment hash c~ and the challenge c. -/
abbrev Pick := Seed × Challenge
/-- Ranks 8,192 public offsets of w, hashes the 16 best with μ, and takes the first good challenge. -/
def pickChallenge (A : Mat) (μ : Bytes) (w : Rounded) : Code E (Option Pick) := do
  let o ← each 16 fun j => shake (rankedPoints A μ w j)
  let c ← each 16 fun j => sampleInBall <$> shake (take 48 (o j))
  pure ((firstGood c).map fun j => (fun i => o j (i.castLE (by decide)), c j))
/-- W2, for one attempt: the noisy padded share of v, modulo 2 ^ 8 P ^ 4. -/
def shareValue (view : Digest) (a : Attempt) (k : Kept E × Pick) : Code E ValueShare := do
  let ct := E.valueAt p.id p.table k.1.block a.position k.2.2
  let x : Context := ⟨view, a, ← hash (.ciphertext ct)⟩
  let u ← coins p k.1.string .valueNoise x
  (smudge E .flood (2 ^ 8 * P4) (coefficients (phaseShare p S ct) 0) (u 0) + ·) <$> pad p S .value x
/-- The party's share of the lock at each place: the sum of P ^ k B_k g_k δ / P ^ 4 over k < 4, and B_4 g_4 (1 - b) / P.
Here ct k encrypts g_k δ / P ^ 4 or g_4 (1 - b) / P. -/
def lockValues (B : Fin 5 → LockMatrix) (ct : Fin 5 → Ciphertext) (π : LockPlace) : ZQ :=
  let term (k : Fin 5) : ZQ := lockProduct (B k) (lockColumns (coefficients (phaseShare p S (ct k)))) π
  ∑ k : Fin 4, P ^ k.val * term k.castSucc + term 4
/-- W3, for one attempt and the reported value v': a fresh unlock string under the lock, and the share of z under a
mask that the string opens. The last part of the context x is LockHash. Live.Scene.Quiet and Luck.lockHash write the same
digest as a value, for a build that forms ctValue, ctReject and the specification's products. -/
def shareResponse (rid view : Digest) (a : Attempt) (k : (Kept E × Pick) × Fin P4) : Code E (LockShare × ResponseShare) := do
  let ((kept, ctilde, c), v') := k
  let ctv := E.valueAt p.id p.table kept.block a.position c
  let ct (j : Fin 5) := E.switch p.id p.table j (E.lockInput p.id p.table kept.block a.position c v' j)
  let ct' := p.table.ctResponse c
  let h ← hash (.ciphertext ctv); let halves ← each 5 fun j => hash (.half (ct j).2)
  let x : Context := ⟨view, a, ← hash (.lock h halves)⟩; let x' : Context := ⟨view, a, ← hash (.ciphertext ct')⟩
  let B ← each 5 fun j => oracle (.lockMatrix rid a ctilde (lockTag j v'))
  let uk ← coins p kept.string .unlock x
  let u ← coins p kept.string .lockNoise x; let u' ← coins p kept.string .responseNoise x'
  let mask ← oracle (.zMask rid a p.id uk)
  let v ← pad p S .lock x; let w ← pad p S .response x'
  pure (fun π => if π.val < lockPlaces #S then
      smudge E .lock (2 ^ 11) (lockValues p S B ct π) (u π) + encodeString S p.id uk π + v π else 0,
    fun i => (2 ^ 8 * (kept.y i).val : ℕ) +
      smudge E .flood (2 ^ 8 * q) (coefficients (phaseShare p S ct') (i.castLE (by decide))) (u' i) + mask i + w i)

/-! ## The state machine -/
/-- A batch after B4, which its identifier rid names. A party keeps one batch for each rid. view is the digest of all that the party has seen, once the
coordinator has returned the bodies. -/
inductive Batch (E : Evaluator)
  | committed (t : Task) (kept : ByAttempt (Kept E × Digest))
  | ready (t : Task) (view : Digest) (x : Bodies) (kept : ByAttempt (Kept E))
  | dropped
/-- The state of a run: the first steps of a batch, or a signing run on some attempts of the batch rid. -/
inductive Run (E : Evaluator)
  | idle
  | coinCommitted (t : Task) (string : Seed) (tid : Digest) (r : Opener) (c : Digest)
  | coinOpened (t : Task) (string : Seed) (tid : Digest) (r : Opener) (L : ByParty Digest)
  | bound (rid : Digest)
  | opened (t : Task) (rid view : Digest) (μ : Bytes) (x : Bodies) (kept : ByAttempt (Kept E))
  | told (t : Task) (rid view : Digest) (live : ByAttempt (Kept E × Pick))
structure State (E : Evaluator) where
  (secrets : Secrets) (run : ℕ → Run E) (batch : Digest → Option (Batch E))
/-- What starts a run, and the coordinator's messages. -/
inductive Input
  | start (t : Task)
  | sign (signers : Finset Party) (rid : Digest) (attempts : Finset Attempt) (msg : Bytes)
  | coinCommitments (L : ByParty Digest)
  | coinOpeners (r : ByParty Opener)
  | bodies (x : Bodies)
  | openers (r : Attempt → ByParty Opener)
  | values (v' : ByAttempt (Fin P4))
/-- What a party sends. refused answers an input that fits no step, a command that fails its test and a message on a dropped batch, and dropped any other failed test. -/
inductive Output
  | refused | dropped | done
  | coinCommitment (c : Digest) | coinOpener (r : Opener)
  | commitments (rid : Digest) (x : ByAttempt (Digest × Rounded))
  | openers (view : Digest) (masked : ByAttempt Opener) (gates : ByParty Key)
  | valueShares (x : ByAttempt ValueShare)
  | responseShares (x : ByAttempt (LockShare × ResponseShare))
variable (s : State E) (r : ℕ)
def State.put (x : Run E) : State E := { s with run := update s.run r x }
def State.store (rid : Digest) (x : Batch E) : State E := { s with batch := update s.batch rid (some x) }
def State.Alive (rid : Digest) : Prop := ∃ t view x kept, s.batch rid = some (.ready t view x kept)
/-- One step of run r. -/
def step (x : Input) : Code E (Output × State E) :=
  let p := s.secrets
  let refuse : Code E (Output × State E) := pure (.refused, s)
  let stop : Code E (Output × State E) := pure (.dropped, s.put r .idle)
  let drop (rid : Digest) : Code E (Output × State E) := pure (.dropped, (s.put r .idle).store rid .dropped)
  match s.run r, x with
  -- B1: draw the batch's string, the only fresh randomness, and commit to a piece of the coin.
  | .idle, .start t => if p.id ∈ t.signers ∧ p.T ≤ #t.signers ∧ ∀ j ∈ t.signers, j.val < p.N then do
      let string ← sample (unif Seed); let tid ← hash (.task p.handle t)
      let o ← coins p string .coinOpener ⟨tid, 0, 0⟩; let c ← oracle (.coinCommit tid p.id o)
      pure (.coinCommitment c.1, s.put r (.coinCommitted t string tid o c.1))
    else refuse
  -- B2: open it, once the list of commitments is fixed and holds the party's own.
  | .coinCommitted t string tid o c, .coinCommitments L => if On (· ∈ t.signers) L ∧ L p.id = some c then
      pure (.coinOpener o, s.put r (.coinOpened t string tid o L)) else stop
  -- B3 and B4: toss the coin, evaluate the blocks, test their noise bounds, and commit to w for each attempt.
  | .coinOpened t string tid own L, .coinOpeners o => if ¬ (On (· ∈ t.signers) o ∧ o p.id = some own) then stop else
      openAll t.signers (fun j o => oracle (.coinCommit tid j o)) L o >>= fun
      | none => stop
      | some pieces => do
        let coin ← oracle (.coin tid L (t.signers.sort.map fun j => (pieces j).getD 0))
        let α ← each (t.extra + 1) fun b => oracle (.blockId coin (b.castLE t.extra.2)) >>= fun id => oracle (.streams id)
        let blocks := List.ofFn fun b => E.eval p.table (α b)
        let rid ← hash (.blocks (← hash (.batch tid L coin)) (← blocks.mapM fun b => hash (.block b)))
        if (∀ b ∈ blocks, E.passes b) ∧ s.batch rid = none then do
          let y ← forEach (fun a => blocks[a.val / 7]?) (commitW p t.signers string rid)
          pure (.commitments rid fun a => (y a).map (·.2),
            (s.put r (.bound rid)).store rid (.committed t fun a => (y a).map fun v => (v.1, v.2.1)))
        else stop
  -- The coordinator returns the sums of the bodies and the lists of commitments.
  | .bound rid, .bodies x => match s.batch rid with
    | some (.committed t kept) =>
      if ∀ a, On (fun j => j ∈ t.signers ∧ t.Has a) (x a).2 ∧ (kept a).elim ((x a).1 = 0) fun v => (x a).2 p.id = some v.2 then
        (fun view => (.done, (s.put r .idle).store rid (.ready t view x fun a => (kept a).map (·.1)))) <$> hash (.bodies rid x)
      else drop rid
    | _ => refuse
  -- W1: on an approved message, take unused attempts and open their commitments.
  | .idle, .sign signers rid I msg => match s.batch rid with
    | some (.ready t view x kept) => if signers = t.signers ∧ I.Nonempty ∧ ∀ a ∈ I, (kept a).isSome then do
        let μ ← digest shake p.table.pk msg; let view' ← hash (.request view I μ)
        let taken a := if a ∈ I then kept a else none
        let y ← gated p t.signers view' fun a => (taken a).map (·.opener)
        pure (.openers view' y.1 y.2, (s.put r (.opened t rid view' μ x taken)).store rid
          (.ready t view x fun a => if a ∈ I then none else kept a))
      else refuse
    | _ => refuse
  -- W2: recover w, pick the challenge, and send the share of v.
  | .opened t rid view μ x kept, .openers o =>
      if ¬ s.Alive rid then refuse else if ¬ ∀ a, On (fun j => j ∈ t.signers ∧ (kept a).isSome) (o a) ∧
          ∀ v ∈ kept a, o a p.id = some v.opener then drop rid else do
        let c ← forEach kept fun a _ => openAll t.signers (fun j o => oracle (.wCommit rid a j o)) (x a).2 (o a) >>= fun
          | none => pure none
          | some streams => some <$> pickChallenge p.table.A μ ((x a).1 - ∑ j ∈ t.signers, (streams j).getD 0)
        if ∃ a, c a = some none then drop rid else do
          let live a := do pure (← kept a, ← (c a).join.join)
          let view' ← hash (.openers view o)
          (fun y => (.valueShares y, s.put r (.told t rid view' live))) <$> forEach live (shareValue p t.signers view')
  -- W3: send the lock and the masked share of z, for the values that the coordinator reports.
  | .told t rid view live, .values v' =>
      if ¬ s.Alive rid then refuse else if ¬ On (fun a => (live a).isSome) v' then drop rid else do
        let view' ← hash (.values view v')
        (fun y => (.responseShares y, s.put r .idle)) <$>
          forEach (fun a => do pure (← live a, ← v' a)) (shareResponse p t.signers rid view')
  | _, _ => refuse
end Graupel
