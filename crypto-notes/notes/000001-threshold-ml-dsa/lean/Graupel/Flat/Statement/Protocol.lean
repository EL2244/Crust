import Graupel.Flat.Statement.Shares
/-! # Flat Graupel: what an honest party does

The steps bear the names of specs/graupel.md: P1 to P3 and End prepare a batch, and R1 to R3 sign. The coordinator relays
all messages, so each step reads a list that the adversary chose. A failed test on such a list drops the batch with
all its signing runs, and a command that fails its test is refused and changes nothing.

The state machine (step) takes the acts that call an oracle or read a secret as a parameter. Acts.own gives the party's
own acts, which the game runs. The reductions run the same machine with other acts.

As in the base model, a party keeps each batch identifier for the life of the key and stops a second batch under it. Parties whose builds form
different blocks name different batches, so they never open a key together unless the hash collides. A party may keep
several signing runs on one batch at a time. It forms its shares of both keys when it needs them. A request for a key file is the case of a message that starts with the
byte 255, and the test of its stored mark is left out, which only helps the adversary.

Some steps are joined or left out. One call of the PRF gives the noise on both parts of the nonce, and one oracle gives
the commitment to a piece of the coin with the piece. The checks on the table's hash (C0) and on the length of a message have no line, the pick makes all
its 32 calls, and pads and matrices are exactly uniform. -/
noncomputable section
namespace Graupel.Flat
open Classical Finset Function Common

/-! ## What a party hashes and sends -/
/-- The inputs of the collision-resistant hash, each under its own label. The lines block and lock each join several steps of hashing. The dealer alone hashes
table and sharing, and F.hash may be any function on them, as those of specs/graupel.md are, which read the seed with the halves c0, and the public key with the table's hash. -/
inductive HashInput (E : Evaluator)
  | table (pub : Published)
  | sharing (pub : Published) (T N : ℕ)
  | task (handle : Digest) (t : Task)
  | batch (tid : Digest) (commitments : ByParty Digest) (coin : Digest)
  | block (b : E.Block)
  | blocks (sid : Digest) (blocks : List Digest)
  | sums (rid : Digest) (t : Task) (W : Attempt → Rounded)
  | request (view : Digest) (attempts : Finset Attempt) (μ : Bytes)
  | keys (view : Digest) (x : ByAttempt Report)
  | values (view : Digest) (x : ByAttempt (Fin P4))
  | ciphertext (ct : Ciphertext)
  | half (c : RQ)
  | lock (ctv : Digest) (halves : Fin 8 → Digest)
/-- The moduli in which the gate key and the lock are opened. The lock has at most 1,408 places. -/
abbrev KeyShare := Fin 42 → ZMod (2 ^ 8 * P)
abbrev LockShare := Fin 1408 → ZMod (2 ^ 11)
/-- The five values that a party masks with pairwise pads. -/
inductive Masked | w | key | value | lock | response
abbrev Masked.Pad : Masked → Type
  | w => Vec 6 Fq | key => KeyShare | value => ValueShare | lock => LockShare | response => ResponseShare
instance : (m : Masked) → AddCommGroup m.Pad | .w | .key | .value | .lock | .response => inferInstance
instance : (m : Masked) → Fintype m.Pad | .w | .key | .value | .lock | .response => inferInstance
/-- The uses of secret coins: noise for each masked value, and the opener of the coin. -/
inductive Use | noise (m : Masked) | opener
/-- The number of noisy values in each message. -/
abbrev Masked.size : Masked → ℕ | w => 5 * 256 + 6 * 256 | key => 42 | value => 1 | lock => 1408 | response => 5 * 256
abbrev Use.Coins : Use → Type | noise m => Fin m.size → NoiseBytes | opener => Opener
/-- The inputs of the PRF. Pads come from the key of the pair i < j. Coins come from a party's own key and the fresh
string of the batch. -/
inductive PrfInput
  | pad (i j : Party) (m : Masked) (x : Context)
  | coins (i : Party) (string : Seed) (u : Use) (x : Context)
abbrev PrfInput.Ans : PrfInput → Type | pad _ _ m _ => m.Pad | coins _ _ u _ => u.Coins
/-- The hash function and the PRF, as fixed functions. -/
structure Primitives (E : Evaluator) where
  (hash : HashInput E → Digest) (prf : Key → (x : PrfInput) → x.Ans)
/-- A party's code calls a random oracle, the hash, or the PRF under its key with party j, where j may be itself. -/
inductive Call (E : Evaluator) | oracle (z : Oracle) | hash (x : HashInput E) | prf (j : Party) (x : PrfInput)
abbrev Call.Ans {E : Evaluator} : Call E → Type | oracle z => z.Ans | hash _ => Digest | prf _ x => x.Ans
abbrev Code (E : Evaluator) := Prog (Call E) Call.Ans
variable {E : Evaluator} {Q' β γ : Type} {R : Q' → Type} {n : ℕ}
/-- Runs f on each entry of a list. -/
def forEach (L : Fin n → Option β) (f : Fin n → β → Prog Q' R γ) : Prog Q' R (Fin n → Option γ) :=
  each n fun k => (L k).elim (pure none) fun v => some <$> f k v
/-- The commitment hash and the challenge of the first good candidate among 16 hash values. -/
def firstPick (H : Bytes → Prog Q' R Out) (o : Fin 16 → Out) : Prog Q' R (Option Pick) := do
  let c ← each 16 fun j => sampleInBall <$> H (take 48 (o j))
  pure ((firstGood c).map fun j => (fun i => o j (i.castLE (by decide)), c j))
/-- The base's pick: it hashes the 16 best offsets of w with μ, and takes the first good challenge. -/
def pick (H : Bytes → Prog Q' R Out) (A : Mat) (μ : Bytes) (w : Rounded) : Prog Q' R (Option Pick) :=
  each 16 (fun j => H (rankedPoints A μ w j)) >>= firstPick H

/-! ## Noisy shares -/
/-- The width of the noise on value i of a message, and the modulus in which the message is opened. -/
def Masked.noise : Masked → ℕ → Noise
  | w, i => if i < 1280 then .wide else .narrow
  | lock, _ => .lock
  | _, _ => .flood
def Masked.modulus : Masked → ℕ | w => q | key => 2 ^ 8 * P | value => 2 ^ 8 * P4 | lock => 2 ^ 11 | response => 2 ^ 8 * q
variable (E) in
/-- Scales each value to the modulus by centre, adds noise from the bytes u, and rounds, as smudge does in the base. -/
def noisy (o : Origin E.Block) (m : Masked) (x : Fin m.size → ZQ) (u : Fin m.size → NoiseBytes) (i : Fin m.size) : ℤ :=
  let d := m.noise i; roundGrid d.bits (E.centre o i d.bits m.modulus (x i)) (d.value (u i))
/-- One attempt at one party: the signers, the batch's string, the name of the attempt, and its block with the identifier
and the streams. -/
structure Place (E : Evaluator) where
  (signers : Finset Party) (string : Seed) (name : Name) (id : Seed) (streams : Streams) (block : E.Block)
abbrev Place.k (x : Place E) : Fin 7 := x.name.2.position
/-- Where the pad and the noise of P3 are used. -/
def Place.first (x : Place E) : Context := ⟨x.name.1, x.name.2, 0⟩
/-- The public data of a party's last message on an attempt: the request (batch, attempts and μ), the inputs of the two
pads, and what the tests of the lock read. The mark serves the game and is no part of the protocol. The game counts by it, and shows it to the
adversary, who can compute it. -/
structure Mark where
  (rid : Digest) (attempts : Finset Attempt) (μ : Bytes) (lock response : Context) (streams : Streams) (pick : Pick)
  (report : Report) (value : Fin P4)
/-- What a party holds for the life of the key. handle names the key and its sharing. keys j is the key that the party
shares with j, and keys id is its own. -/
structure Secrets where (id : Party) (T N : ℕ) (table : Table) (handle : Digest) (share : RQ) (keys : Party → Key)
/-- What the party holds when it forms a value of the attempt x. -/
def Secrets.origin (p : Secrets) (x : Place E) : Origin E.Block := ⟨p.table, x.block, x.k, x.signers, p.id, p.share⟩

/-! ## The acts on oracles and secrets -/
/-- The calls of oracles and of the hash, the test C9′ on a reported key, and the seven acts: commit to a piece of the
coin, open it, test an opener, and send the shares of w, the gate key, v, and the lock with z. An act gets some public
data of its step, also where the party's own act does not read them. -/
structure Acts (R : Q' → Type) (E : Evaluator) where
  oracle : (z : Top) → Prog Q' R z.Ans
  hash : HashInput E → Prog Q' R Digest
  fits : Report → Prop := fun r => r.Formed ∧ r ≠ 0
  commit : Task → Seed → Digest → Prog Q' R (Opener × Digest)
  reveal : Task → Digest → ByParty Digest → Opener → Prog Q' R Opener
  test : Digest → Party → Digest → Opener → Prog Q' R (Option Digest)
  body : Task → ByParty Digest → Place E → Prog Q' R (Vec 5 Fq × Rounded)
  key : Place E → Context → Bytes → Rounded → Prog Q' R KeyShare
  value : Place E → Context → Report → Pick → Prog Q' R ValueShare
  response : Place E → Vec 5 Fq → Mark → Prog Q' R (LockShare × ResponseShare)
variable (p : Secrets)
/-- The party's pad. The pads of all signers in one context add up to 0. -/
def pad (S : Finset Party) (m : Masked) (x : Context) : Code E m.Pad := (fun v => ∑ j, if p.id < j then v j else -v j) <$>
  each 128 fun j => if j ∈ S.erase p.id then call (Call.prf j (.pad (min p.id j) (max p.id j) m x)) else pure 0
def coins (string : Seed) (u : Use) (x : Context) : Code E u.Coins := call (Call.prf p.id (.coins p.id string u x))
/-- The matrices B₀ to B₃ and the last stream of an attempt. -/
def matrices (up : (z : Inner) → Prog Q' R z.Ans) (τ : Name) (id : Seed) (c : Seed) (r : Report) (v' : Fin P4) :
    Prog Q' R ((Fin 4 → LockMatrix) × LastStream) := do
  pure (← each 4 fun j => up (.inr ⟨(τ, c), lockTag j.castSucc v'⟩), ← up (.inl (.last id τ.2.position r)))
/-- The party's own acts. -/
def Acts.own : Acts (Call.Ans (E := E)) E where
  oracle z := call (Call.oracle (.inl z))
  hash x := call (Call.hash x)
  commit _ string tid := do
    let o ← coins p string .opener ⟨tid, 0, 0⟩; (fun c => (o, c.1)) <$> call (Call.oracle (.inr ((tid, p.id), o)))
  reveal _ _ _ o := pure o
  test tid j c o := (fun y => if y.1 = c then some y.2 else none) <$> call (Call.oracle (.inr ((tid, j), o)))
  body _ _ x := do
    let y := noisy E (p.origin x) .w (nonceValues E p.table x.block x.k x.signers p.id p.share)
      (← coins p x.string (.noise .w) x.first)
    let y : Pair := (fun i => y (i.castAdd _), fun i => y (i.natAdd _))
    (fun v => (modq y.1, round14 (image p.table.A y + v))) <$> pad p x.signers .w x.first
  key x c _ _ := do
    let y := noisy E (p.origin x) .key (keyValues E x.block x.k x.signers p.id p.share) (← coins p x.string (.noise .key) c)
    (fun v i => y i + v i) <$> pad p x.signers .key c
  value x c _ o := do
    let ct := E.value p.id p.table.toTable x.block x.k o.2
    let y := noisy E (p.origin x) .value (valueValues x.signers p.id p.share ct) (← coins p x.string (.noise .value) c)
    (y 0 + ·) <$> pad p x.signers .value c
  response x y m := do
    let B ← matrices (fun z => call (Call.oracle (.inl (.inner z)))) x.name x.id m.pick.1 m.report m.value
    let f := noisy E (p.origin x) .lock (lockValues E x.block x.k x.signers p.id p.share B.1 B.2
      (E.products p.table x.block x.k p.id m.pick.2 m.report m.value)) (← coins p x.string (.noise .lock) m.lock)
    let z := noisy E (p.origin x) .response (responseValues E p.table x.block x.k x.signers p.id p.share m.pick.2)
      (← coins p x.string (.noise .response) m.response)
    let v ← pad p x.signers .lock m.lock; let w ← pad p x.signers .response m.response
    pure (fun π => if π.val < lockLength #x.signers then f π + v π else 0, fun i => (2 ^ 8 * (y i).val : ℕ) + z i + w i)
end Graupel.Flat
