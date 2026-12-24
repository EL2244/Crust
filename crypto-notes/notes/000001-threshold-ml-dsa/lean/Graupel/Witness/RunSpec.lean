import Graupel.Statement.Claim
/-! # Graupel: the game can be played and won

The programs below are adversaries of the real game. One is an honest coordinator. The other is a forger with unbounded
time, which the model allows, since it counts calls and no steps of computation. The claims show that honest parties
complete all steps if blocks pass, that the goal can be reached, and that the rule on opened messages decides in both
directions. -/
noncomputable section
namespace Graupel.Control
open Classical Finset Function Common Common.Threshold
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) {α : Type}

abbrev Player (α : Type) := Prog (Move (scheme F T N)) Move.Reply α
/-- Calls of the random oracles, as moves of the game. -/
def asks (p : Prog Oracle Oracle.Ans α) : Player F T N α := p.via fun z => call (Move.oracle z)

/-! ## A forger with unbounded time -/
/-- The vector s is short, and A s is close to 2 ^ 13 t1. -/
def Opens (pk : PK) (s : Vec 5 Fq) : Prop :=
  size (centred s) ≤ 5000 ∧ size (centred (pk.A.app s - fun i => ((pk.t1 i).val * 2 ^ 13 : Fq))) ≤ 5000
/-- Finds such a vector by search, and signs with the nonce 0. -/
def breaker (pk : PK) (msg : Bytes) : Player F T N (Forgery types) := asks F T N do
  let H (x : Bytes) : Prog Oracle Oracle.Ans Out := call (Oracle.H x)
  let ct := take 48 (← H ((← digest H pk msg) ++ w1Encode 0))
  pure ⟨⟨pk, committee T N⟩, msg, ⟨ct, scale (sampleInBall (← H ct)) (epsilon (Opens pk)), fun _ => false⟩⟩

/-! ## An honest coordinator -/
/-- Gives the same input to each party of the list, and collects the replies. -/
def round (run : ℕ) (x : Command types ⊕ Input) : List Party → Player F T N (ByParty Output)
  | [] => pure fun _ => none
  | j :: l => do
    let y ← call (Move.step (S := scheme F T N) j run x); let r ← round run x l
    pure (update r j (y.map (·.1)))
/-- The content of a reply of each kind, or nothing if the reply has another kind. -/
def commitmentIn : Option Output → Option Digest | some (.coinCommitment c) => some c | _ => none
def openerIn : Option Output → Option Opener | some (.coinOpener o) => some o | _ => none
def batchIn : Option Output → Digest × ByAttempt (Digest × Rounded) | some (.commitments rid y) => (rid, y) | _ => (0, fun _ => none)
def openersIn : Option Output → Digest × ByAttempt Opener × ByParty Key
  | some (.openers view masked gates) => (view, masked, gates) | _ => (0, fun _ => none, fun _ => none)
def sharesIn : Option Output → ByAttempt ValueShare | some (.valueShares y) => y | _ => fun _ => none
/-- Steps B1 to B4. The result is the batch's identifier with the bodies. -/
def prepare (t : Task) : Player F T N (Digest × Bodies) := do
  let l := t.signers.toList
  let r ← round F T N 0 (.inl (.other (.inl t))) l
  let r ← round F T N 0 (.inr (.coinCommitments fun j => commitmentIn (r j))) l
  let r ← round F T N 0 (.inr (.coinOpeners fun j => openerIn (r j))) l
  let x : Bodies := fun a => (∑ j, (((batchIn (r j)).2 a).map (·.2)).getD 0, fun j => ((batchIn (r j)).2 a).map (·.1))
  let _ ← round F T N 0 (.inr (.bodies x)) l
  pure ((batchIn (l.head?.bind r)).1, x)
def request (pk : PK) (t : Task) (rid : Digest) (I : Finset Attempt) (msg : Bytes) : Request types :=
  ⟨⟨pk, committee T N⟩, t.signers, msg, .inr (rid, I)⟩
/-- Prepares a batch, and sends the request (step W1) to the parties of the list. -/
def requested (pk : PK) (t : Task) (I : Finset Attempt) (msg : Bytes) (l : List Party) :
    Player F T N ((Digest × Bodies) × ByParty Output) := do
  let b ← prepare F T N t
  (b, ·) <$> round F T N 1 (.inl (.sign (request T N pk t b.1 I msg))) l
/-- Removes the gate's mask from the openers of party j, with the gate values that the other parties sent. -/
def unmask (r : ByParty Output) (j : Party) (a : Attempt) : Code E (Option Opener) :=
  let κ := ((List.finRange 128).filterMap fun k => (openersIn (r k)).2.2 j).foldl xor 0
  ((openersIn (r j)).2.1 a).elim (pure none) fun m => (fun mask => some (xor m mask)) <$> oracle (.gate (openersIn (r j)).1 j κ a)
/-- A whole signing run. The result holds the batch's identifier, the challenge of each attempt that has a good one,
and the replies to step W3. -/
def signing (pk : PK) (t : Task) (I : Finset Attempt) (msg : Bytes) :
    Player F T N (Digest × ByAttempt Pick × ByParty Output) := do
  let run {β : Type} (p : Code E β) := asks F T N (p.via (primitives F fun _ => 0))
  let ((rid, x), r) ← requested F T N pk t I msg t.signers.toList
  let o ← run (each 56 fun a => each 128 fun j => unmask r j a)
  let μ ← run (digest shake pk msg)
  let c ← run (each 56 fun a => if a ∈ I then
    openAll t.signers (fun j o => oracle (.wCommit rid a j o)) (x a).2 (o a) >>= fun
      | none => pure none
      | some streams => pickChallenge pk.A μ ((x a).1 - ∑ j ∈ t.signers, (streams j).getD 0)
    else pure none)
  let r ← round F T N 1 (.inr (.openers o)) t.signers.toList
  let sum (a : Attempt) : ValueShare := ∑ j, (sharesIn (r j) a).getD 0
  let v' (a : Attempt) := (c a).map fun _ => Fin.ofNat P4 (((sum a).val + 2 ^ 7) / 2 ^ 8)
  (rid, c, ·) <$> round F T N 1 (.inr (.values v')) t.signers.toList

/-! ## Claims -/
/-- With four calls of the hash and no message to any party, the forger wins with chance 1. -/
def Won : Prop := ∀ (E : Evaluator) (F : Primitives E) T N (C : Finset Party) msg, #C < T →
  let A : Adversary F T N := fun y => breaker F T N y.1.pk msg
  Bounded F T N A 4 0 ∧ forge F T N .opened C A = 1
/-- One statement for each set of at least T honest signers and each choice of attempts from their batch. -/
def Honestly (p : ∀ (E : Evaluator) (_ : Primitives E) (_ _ : ℕ), Finset Party → Task → Finset Attempt → Bytes → Prop) : Prop :=
  ∀ E F T N C t I msg, #C < T → T ≤ #t.signers → (∀ j ∈ t.signers, j.val < N ∧ j ∉ C) → I.Nonempty → (∀ a ∈ I, t.Has a) →
    p E F T N C t I msg
/-- All signers opened on one view, and each sent its shares of step W3 for exactly the attempts that have a good
challenge. -/
def completed (t : Task) (I : Finset Attempt) (msg : Bytes) : Goal (scheme F T N) (Digest × ByAttempt Pick × ByParty Output) :=
  fun r g => pure (∃ view, ∀ j ∈ t.signers, g.log.Released view j (request T N g.log.pub.pk t r.1 I msg) ∧
    ∃ y, r.2.2 j = some (.responseShares y) ∧ On (fun a => (r.2.1 a).isSome) y)
/-- An honest run is completed with positive chance if some block passes on each table, and for sure if all blocks pass.
To complete a run is not to sign: `Graupel/Statement/Delivery/Claim` bounds the chance of a signature. -/
def Runs : Prop := Honestly fun E F T N C t I msg =>
  let chance := (model F T N).adv (.random Oracle.dist) C (completed F T N t I msg) fun y => signing F T N y.1.pk t I msg
  ((∀ table, ∃ streams, E.passes (E.eval table streams)) → 0 < chance) ∧
  ((∀ table streams, E.passes (E.eval table streams)) → chance = 1)
/-- Let all blocks pass. The forger's signature does not count once all signers have opened (first online round). It
counts if one signer has not. -/
def Counts : Prop := Honestly fun E F T N C t I msg => (∀ table streams, E.passes (E.eval table streams)) →
  let A (l : Finset Party) : Adversary F T N := fun y => do
    let _ ← requested F T N y.1.pk t I msg l.toList; breaker F T N y.1.pk msg
  forge F T N .opened C (A t.signers) = 0 ∧ ∀ j ∈ t.signers, forge F T N .opened C (A (t.signers.erase j)) = 1
end Graupel.Control
