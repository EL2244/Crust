import Graupel.Outside.Statement.Vouchers
import Graupel.Statement.Game
/-! # Outside evaluators: the evaluation, the strings and the light signer

A light signer does not run the evaluation. It takes digests, bounds and halves of each block in step P3, the encryption
of v in step R2 and that of 1 - b in step R3 from the coordinator, on vouchers of n₁ and n₂ distinct evaluators. In the form
ahead it also takes the other ciphertexts of each block in P3, and runs R2 and R3 on them as Graupel's party does. All other
steps are those of Graupel/Statement/Protocol, whose names B3, B4, W2 and W3 stand for P3, R2 and R3.

Three points mark the model.
* The identifier of a batch hashes one digest for each block, which is the hash of its 17 digests and its bounds.
* As in Graupel's game, a party reads the table from its record. So the list of piece digests, the pieces, the strands
  of Γ in the form ahead and their entry in the group key are not modelled, and neither are loads and restarts.
* A message has a field for each value that some signer reads. A signer does not read the fields that its row does not test. -/
noncomputable section
namespace Graupel.Outside
open Classical Finset Function Common Common.Threshold

/-! ## One evaluation -/
/-- The evaluation Ev. A block holds the eight ciphertexts of its nonces, its other ciphertexts and its bounds. The test
of a block reads the bounds. The encryptions of v and of 1 - b read the other ciphertexts and the table. All parties that
evaluate run these functions. Each signer forms its products with the lock secrets by a function of its own. -/
structure Parts where
  (Rest Bounds : Type)
  eval : Table → Streams → (Fin 8 → Ciphertext) × Rest × Bounds
  fits : Bounds → Prop
  value : Table → Rest → Fin 7 → Challenge → Ciphertext
  reject : Table → Rest → Fin 7 → Fin 32 → Ciphertext
  switch : Party → Table → Fin 5 → Ciphertext → Ciphertext
  scaled : ℕ → ℕ → ZQ → ℤ
  scaled_near : ∀ k m x, ∃ j : ℤ, |(scaled k m x : ℝ) - 2 ^ k * (m * (x.val / Q + j))| ≤ 2
/-- The evaluation reads at most t1 of the vector t. The specified table and group key hold no more of it. -/
def Parts.Blind (V : Parts) : Prop := ∀ (T : Table) t, high t = high T.t →
  V.eval { T with t } = V.eval T ∧ V.value { T with t } = V.value T ∧ V.reject { T with t } = V.reject T
/-- The same as an evaluator of Graupel's game. -/
abbrev Parts.evaluator (V : Parts) : Evaluator where
  Block := (Fin 8 → Ciphertext) × V.Rest × V.Bounds
  eval := V.eval
  passes b := V.fits b.2.2
  ctNonce b := b.1
  ctValue T b := V.value T b.2.1
  ctReject T b := V.reject T b.2.1
  switch := V.switch
  scaled := V.scaled
  scaled_near := V.scaled_near
/-- The digests of a block: one for each half of the eight ciphertexts and one for the rest. The bounds follow as they are. -/
structure Digests (V : Parts) where (halves : Fin 8 → Digest × Digest) (rest : Digest) (bounds : V.Bounds)
/-- The strings under vouchers. Each names its step, and its layout has one reading. -/
inductive Vouched (V : Parts)
  | block (sid : Digest) (b : Fin 8) (d : Digests V)
  | value (bid : Digest) (a : Attempt) (ctilde : Seed) (h : Digest × Digest)
  | verdict (bid : Digest) (a : Attempt) (ctilde : Seed) (v' : Fin P4) (h : Digest × Digest)
/-- The lists E₁ and E₂ of evaluators with their counts, and the form. -/
structure Lists where (outside inside : Finset Member) (n₁ n₂ : ℕ) (ahead : Bool)
def Lists.members (l : Lists) : Finset Member := l.outside ∪ l.inside
/-- The group key: Graupel's, with lists, counts, form and the entries for vouchers. -/
structure Group (X : Type) where (pub : Published) (T N : ℕ) (lists : Lists) (entries : X)
/-- The inputs of the collision-resistant hash: Graupel's, and four more labels. -/
inductive Hashed (V : Parts) (X : Type)
  | base (x : HashInput V.evaluator) | group (γ : Group X) | part (c : RQ) | rest (r : V.Rest) | block (d : Digests V)
/-- What the specified kid reads of the published data: the seed of A, t1 and the table, which enters by its hash. -/
def kidPart (p : Published) := (p.ρ, high p.t, p.seed, p.bodiesSk, p.bodiesOk)
/-- Two inputs lie apart if they differ, and two group keys only if they differ in what kid reads of the published data. The specified kid skips t0
and the entries at numbers that no list holds, so group keys that differ only there have one kid. -/
def Hashed.Apart {V : Parts} {X : Type} : Hashed V X → Hashed V X → Prop
  | .group γ, .group γ' => kidPart γ.pub ≠ kidPart γ'.pub
  | a, b => a ≠ b
/-- A form: the evaluation, the kind of voucher, hash and PRF as fixed functions, the committee, the lists,
and the signers that are light. The others evaluate. -/
structure Form where
  V : Parts
  W : Vouchers (Vouched V)
  hash : Hashed V W.Entries → Digest
  prf : Key → (x : PrfInput) → x.Ans
  (T N : ℕ) (lists : Lists) (light : Finset Party)
variable (Λ : Form)
namespace Form
abbrev E := Λ.V.evaluator
abbrev Block := Λ.E.Block
def both (ct : Ciphertext) : Digest × Digest := (Λ.hash (.part ct.1), Λ.hash (.part ct.2))
def digests (b : Λ.Block) : Digests Λ.V := ⟨fun j => Λ.both (b.1 j), Λ.hash (.rest b.2.1), b.2.2⟩
/-- The outermost input of the hash for one of Graupel's inputs. The name of the key covers the added fields, and a block
enters by its digests. -/
def outer (x : Λ.W.Entries) : HashInput Λ.E → Hashed Λ.V Λ.W.Entries
  | .sharing pub T N => .group ⟨pub, T, N, Λ.lists, x⟩
  | .block b => .block (Λ.digests b)
  | y => .base y
/-- Hash and PRF for Graupel's game with the free string x in the group key: the base with a free name. -/
def named (x : Λ.W.Entries) : Primitives Λ.E := ⟨fun y => Λ.hash (Λ.outer x y), Λ.prf⟩

/-! ## Calls of the evaluation -/
inductive Step | block (b : Fin 8) | value (a : Attempt) (ctilde : Seed) | verdict (a : Attempt) (ctilde : Seed) (v' : Fin P4)
/-- The input of the evaluation: task, commitments, coin and step. -/
structure Query where (t : Task) (L : ByParty Digest) (coin : Digest) (step : Step)
/-- The blocks of a batch, as Graupel's party forms them from the coin. -/
def blocks (table : Table) (x : Query) : Prog Oracle Oracle.Ans (List Λ.Block) :=
  (fun α => List.ofFn fun b => Λ.V.eval table (α b)) <$> each (x.t.extra + 1) fun b =>
    call (Oracle.blockId x.coin (b.castLE x.t.extra.2)) >>= fun id => call (Oracle.streams id)
/-- The output for the step, from the blocks. There is none if the block or the attempt lies outside the batch. -/
def output (table : Table) (l : List Λ.Block) : Step → Prog Oracle Oracle.Ans (Option (Λ.Block ⊕ Ciphertext))
  | .block b => pure (l[b.val]?.map .inl)
  | .value a ctilde => (fun o => l[a.val / 7]?.map fun B => .inr (Λ.V.value table B.2.1 a.position (sampleInBall o))) <$>
      call (Oracle.H (List.ofFn ctilde))
  | .verdict a _ v' => pure (l[a.val / 7]?.map fun B => .inr (Λ.V.reject table B.2.1 a.position (rangeOf v')))

/-! ## The light signer -/
/-- What comes in for a block, and for a ciphertext. A list of vouchers holds at most one of each evaluator. -/
structure GivenBlock where
  (digests : Digests Λ.V) (halves : Fin 8 → Ciphertext) (rest : Λ.V.Rest) (words : Member → Option Λ.W.Word)
structure GivenCt where (ct : Ciphertext) (words : Member → Option Λ.W.Word)
/-- The fields that the forms add to each message. -/
structure Added where (blocks : Fin 8 → Λ.GivenBlock) (cts : Attempt → Λ.GivenCt)
/-- A party's state. base is that of Graupel's party, entries come from the group key, and kept holds the encryptions of v
that a run took. No step reads the last two fields. source holds task, commitments and coin of each batch, and took
lists the bytes that passed the added tests, each with the signer's own input. -/
structure State where
  (base : Graupel.State Λ.E) (entries : Λ.W.Entries) (kept : ℕ → Attempt → Ciphertext)
  (source : Digest → Step → Query) (took : List (Query × (Λ.GivenBlock ⊕ Ciphertext)))
def State.first (x : Λ.W.Entries) (s : Graupel.State Λ.E) : Λ.State := ⟨s, x, 0, fun _ => Query.mk ⟨∅, 0⟩ (fun _ => none) 0, []⟩
/-- A light signer's code makes the calls of Graupel's party, and tests vouchers. -/
abbrev Test := Member × Vouched Λ.V × Λ.W.Word
abbrev Code := Prog (Call Λ.E ⊕ Λ.Test) (Two Call.Ans fun _ => Prop)
variable {Λ} {α β : Type}
def up (p : Graupel.Code Λ.E α) : Λ.Code α := p.via fun c => call (Sum.inl c)
/-- Vouchers of n₁ distinct members of E₁ and n₂ distinct members of E₂ pass on the string. Those that fail are dropped. -/
def vouched (s : Vouched Λ.V) (words : Member → Option Λ.W.Word) : Λ.Code Prop :=
  (fun ok : Member → Prop => Λ.lists.n₁ ≤ #{e ∈ Λ.lists.outside | ok e} ∧ Λ.lists.n₂ ≤ #{e ∈ Λ.lists.inside | ok e}) <$>
    each 256 fun e => if e ∈ Λ.lists.members then (words e).elim (pure False) fun w => call (Sum.inr (e, s, w)) else pure False
/-- The second halves meet their digests, at the least signer the first halves too, and in the form ahead the rest. -/
def GivenBlock.Meets (g : Λ.GivenBlock) (i : Party) (t : Task) : Prop :=
  (∀ j, Λ.hash (.part (g.halves j).2) = (g.digests.halves j).2) ∧
  (IsLeast (t.signers : Set Party) i → ∀ j, Λ.hash (.part (g.halves j).1) = (g.digests.halves j).1) ∧
  (Λ.lists.ahead → Λ.hash (.rest g.rest) = g.digests.rest)
def GivenBlock.block (g : Λ.GivenBlock) : Λ.Block := (g.halves, g.rest, g.digests.bounds)
/-- The added tests of P3, on each block of the batch, with the signer's own sid. -/
def blocksPass (i : Party) (t : Task) (sid : Digest) (y : Λ.Added) : Λ.Code Prop :=
  (fun ok => ∀ b, ok b) <$> each (t.extra + 1) fun b => let b' := b.castLE t.extra.2
    (· ∧ (y.blocks b').Meets i t) <$> vouched (.block sid b' (y.blocks b').digests) (y.blocks b').words
/-- The added tests of R2 and R3: the vouchers for each live attempt pass on the signer's own string. -/
def ctsPass (string : ByAttempt (Digest × Digest → Vouched Λ.V)) (y : Λ.Added) : Λ.Code Prop :=
  (fun ok => ∀ a, ok a) <$> each 56 fun a =>
    (string a).elim (pure True) fun s => vouched (s (Λ.both (y.cts a).ct)) (y.cts a).words
/-- The coin of step P3, if all openers open. -/
def toss (t : Task) (tid : Digest) (L : ByParty Digest) (o : ByParty Opener) : Graupel.Code Λ.E (Option Digest) :=
  openAll t.signers (fun j o => oracle (.coinCommit tid j o)) L o >>= fun
    | none => pure none
    | some pieces => some <$> oracle (.coin tid L (t.signers.sort.map fun j => (pieces j).getD 0))
/-- The picks of step R2. The entry some none marks an opener that does not open. -/
def picks (A : Mat) (S : Finset Party) (rid : Digest) (μ : Bytes) (x : Bodies) (taken : ByAttempt β)
    (o : Attempt → ByParty Opener) : Graupel.Code Λ.E (ByAttempt (Option (Option Pick))) :=
  forEach taken fun a _ => openAll S (fun j o => oracle (.wCommit rid a j o)) (x a).2 (o a) >>= fun
    | none => pure none
    | some streams => some <$> pickChallenge A μ ((x a).1 - ∑ j ∈ S, (streams j).getD 0)
variable (p : Secrets) (S : Finset Party)
/-- Graupel's shareValue, on the ciphertext ct. -/
def shareValueOn (view : Digest) (a : Attempt) (string : Seed) (ct : Ciphertext) : Graupel.Code Λ.E ValueShare := do
  let x : Context := ⟨view, a, ← Graupel.hash (.ciphertext ct)⟩
  let u ← coins p string .valueNoise x
  (smudge Λ.E .flood (2 ^ 8 * P4) (coefficients (phaseShare p S ct) 0) (u 0) + ·) <$> pad p S .value x
/-- Graupel's shareResponse, on the ciphertexts ctv and ctb. -/
def shareResponseOn (rid view : Digest) (a : Attempt) (k : (Kept Λ.E × Pick) × Fin P4) (ctv ctb : Ciphertext) :
    Graupel.Code Λ.E (LockShare × ResponseShare) := do
  let ((kept, ctilde, c), v') := k
  let ct (j : Fin 5) := Λ.V.switch p.id p.table j (if j = 4 then ctb else minusValue ctv v')
  let ct' := p.table.ctResponse c
  let h ← Graupel.hash (.ciphertext ctv); let halves ← each 5 fun j => Graupel.hash (.half (ct j).2)
  let x : Context := ⟨view, a, ← Graupel.hash (.lock h halves)⟩; let x' : Context := ⟨view, a, ← Graupel.hash (.ciphertext ct')⟩
  let B ← each 5 fun j => oracle (.lockMatrix rid a ctilde (lockTag j v'))
  let uk ← coins p kept.string .unlock x
  let u ← coins p kept.string .lockNoise x; let u' ← coins p kept.string .responseNoise x'
  let mask ← oracle (.zMask rid a p.id uk)
  let v ← pad p S .lock x; let w ← pad p S .response x'
  pure (fun π => if π.val < lockPlaces #S then
      smudge Λ.E .lock (2 ^ 11) (lockValues p S B ct π) (u π) + encodeString S p.id uk π + v π else 0,
    fun i => (2 ^ 8 * (kept.y i).val : ℕ) +
      smudge Λ.E .flood (2 ^ 8 * q) (coefficients (phaseShare p S ct') (i.castLE (by decide))) (u' i) + mask i + w i)
variable (s : Λ.State) (r : ℕ)
/-- A step as Graupel's party takes it. A signer that evaluates takes all steps so, and drops the added fields. -/
def asBase (x : Input) : Λ.Code (Output × Λ.State) := (fun z => (z.1, { s with base := z.2 })) <$> up (Graupel.step s.base r x)
/-- The lines for took, one for each live attempt. -/
def lines (rid : Digest) (step : ByAttempt Step) (y : Λ.Added) : List (Query × (Λ.GivenBlock ⊕ Ciphertext)) :=
  (List.finRange 56).filterMap fun a => (step a).map fun z => (s.source rid z, .inr (y.cts a).ct)
/-- One step of a light signer, on a message x with the added fields y. A failed test ends the batch. -/
def step (x : Input) (y : Λ.Added) : Λ.Code (Output × Λ.State) :=
  let p := s.base.secrets
  let stop (s : Λ.State) : Λ.Code (Output × Λ.State) := pure (.dropped, { s with base := s.base.put r .idle })
  let drop (rid : Digest) : Λ.Code (Output × Λ.State) :=
    pure (.dropped, { s with base := (s.base.put r .idle).store rid .dropped })
  match s.base.run r, x with
  -- P3: toss the coin, test vouchers, halves and bounds, and commit to w for each attempt.
  | .coinOpened t string tid own L, .coinOpeners o => if ¬ (On (· ∈ t.signers) o ∧ o p.id = some own) then stop s else
      up (toss t tid L o) >>= fun
      | none => stop s
      | some coin => do
        let sid ← up (Graupel.hash (.batch tid L coin))
        let ok ← blocksPass p.id t sid y
        if ¬ ok then stop s else do
          let given (b : Fin (t.extra + 1)) : Λ.GivenBlock := y.blocks (b.castLE t.extra.2)
          let s : Λ.State := { s with took := s.took ++ List.ofFn fun b =>
            (⟨t, L, coin, .block (b.castLE t.extra.2)⟩, .inl (given b)) }
          let rid ← up (Graupel.hash (.blocks sid (List.ofFn fun b => Λ.hash (.block (given b).digests))))
          if ¬ ((∀ b, Λ.V.fits (given b).digests.bounds) ∧ s.base.batch rid = none) then stop s else do
            let z ← up (forEach (fun a => (List.ofFn fun b => (given b).block)[a.val / 7]?) (commitW p t.signers string rid))
            pure (.commitments rid fun a => (z a).map (·.2), { s with
              base := (s.base.put r (.bound rid)).store rid (.committed t fun a => (z a).map fun v => (v.1, v.2.1))
              source := update s.source rid (Query.mk t L coin) })
  -- R2: pick the challenges, test the vouchers on the encryptions of v, keep these bytes and send the shares of v.
  | .opened t rid view μ b kept, .openers o => if Λ.lists.ahead then asBase s r x else
      if ¬ s.base.Alive rid then pure (.refused, s) else if ¬ ∀ a, On (fun j => j ∈ t.signers ∧ (kept a).isSome) (o a) ∧
          ∀ v ∈ kept a, o a p.id = some v.opener then drop rid else do
        let c ← up (picks p.table.A t.signers rid μ b kept o)
        if ∃ a, c a = some none then drop rid else do
          let live a := do pure (← kept a, ← (c a).join.join)
          let ok ← ctsPass (fun a => (live a).map fun k => .value rid a k.2.1) y
          if ¬ ok then drop rid else do
            let view' ← up (Graupel.hash (.openers view o))
            let z ← up (forEach live fun a k => shareValueOn p t.signers view' a k.1.string (y.cts a).ct)
            pure (.valueShares z, { s with
              base := s.base.put r (.told t rid view' live), kept := update s.kept r fun a => (y.cts a).ct
              took := s.took ++ lines s rid (fun a => (live a).map fun k => .value a k.2.1) y })
  -- R3: test the vouchers on the encryptions of 1 - b at the reported values, and send the lock and the share of z.
  | .told t rid view live, .values v' => if Λ.lists.ahead then asBase s r x else
      if ¬ s.base.Alive rid then pure (.refused, s) else if ¬ On (fun a => (live a).isSome) v' then drop rid else do
        let now a := do pure (← live a, ← v' a)
        let ok ← ctsPass (fun a => (now a).map fun k => .verdict rid a k.1.2.1 k.2) y
        if ¬ ok then drop rid else do
          let view' ← up (Graupel.hash (.values view v'))
          let z ← up (forEach now fun a k => shareResponseOn p t.signers rid view' a k (s.kept r a) (y.cts a).ct)
          pure (.responseShares z, { s with
            base := s.base.put r .idle, took := s.took ++ lines s rid (fun a => (now a).map fun k => .verdict a k.1.2.1 k.2) y })
  | _, _ => asBase s r x
end Form
end Graupel.Outside
