import Gyre.Records.Statement.Provider
import Gyre.Keyed.Statement.Real
import Gyre.Reshare.Statement
/-! # Gyre's engine on real links, with many records and resharing

The parties run key generation, signing and resharing among many committees, as in `Gyre.Reshare`, but nothing reaches them except through
the adversary. A party draws a link key for each *purpose* and signs it. A *record* lists the link keys of a committee, and an
adversary may list there any key for a corrupt party, also the copy of an honest key from another record. Points come from streams and
items, batch keys travel under masks from KEM links, shares for newcomers under streams from links, and signatures, tags and pads are computed.
One random oracle with typed inputs stands for cSHAKE256.

What stays ideal: public data stand for their digests (records, names, lists, headers, transcripts and bodies are hashed whole), a process
is named by its number in place of a nonce, and seeds are fresh draws, so that a disclosure shows the keys and coins themselves.
A corrupt hello is a number, which may encode its spare key and the listed objections. A party is its identity key: the keys of honest parties are
true, purposes name parties, and a corrupt party may enrol any key. A copy of the memory of a running process is outside the model, as in
`Gyre.Engine`. One run uses one signing circuit for all keys. No job, record or share notes the circuit, so parties that hold keys with short masks
and keys with wide masks are outside too.

The adversary plays the callers, who approve each `draw`, `start` and `receive`. The game makes two tests that no party can make. First, a newcomer
refuses each hand-over from a committee beyond its bound (the test of `Fit` in `arrive`). This stands for a premise on the callers, and a run with
such a hand-over is outside the claims for all keys, also for keys that the committee never held. The ideal game has no such premise. Second, the
service refuses to encapsulate to an honest link key before that key is shown, and no term prices a guess of it.

The caps of the game count all keys together. `NG` counts the key generations of all committees, fit or not, with each rerun that opens `ρ`, and `N`
the attempts under all names.

Parties here store many names under one seed and erase nothing, which only gives the adversary more moves. So old committees can sign for ever, and
no claim speaks of healing. A message is excused by echoes. Approvals, certificates and acknowledgements are absent. Pads are added by the lower party
in one order of all parties. The rows of a job read its setting paired with a number of its record: for a rule `u r m` on the setting and the count of
members, take `p.used (some x) m = u x.unpair.1 m`. Progress, robust openings and the strong form are out. -/
noncomputable section
namespace Gyre.Records
open Common Gyre.Circuit Classical Finset
open Gyre.Engine (Setup Party Poly Rows total trim Event View Members Plan Suite Note Ext header)
open Gyre.Reshare (Committee Name Task rowsOf size tape program slice pick)
open Gyre.Keyed (Key closed Digest Long spread start)
open scoped BigOperators

variable {p : Setup} {π : Primitives}
/-- What a dealer sends one member: a ciphertext (to its spare key if the flag is set), the masked key, its hash and the item. -/
structure Wire (p : Setup) (π : Primitives) where (spare : Bool) (ct : π.kem.CT) (c : Key) (kappa : Digest) (item : Rows p Fq)
abbrev Wires (p : Setup) (π : Primitives) := Party p → Option (Wire p π)
structure Head (p : Setup) (π : Primitives) where (wires : Wires p π) (sigma : Fin (p.f + 1) → Ext Fq) (gamma : Ext Fq)
/-- A transcript: the dealers with their headers, and the later events. -/
structure Script (p : Setup) (π : Primitives) where (D : Finset (Party p)) (heads : Party p → Option (Head p π)) (rest : View p)
/-- A label that the callers choose, the committee and its link keys. -/
structure Record (p : Setup) (π : Primitives) where (label : ℕ) (com : Committee p) (keys : Party p → π.kem.EK)
/-- The name of a sharing: the record that holds it, and the batch and transcript that made it. `r` is the setting that fixes the rows. -/
inductive Label (p : Setup) (π : Primitives)
  | born (R : Record p π) (r : ℕ) (M : Members p) (V : Script p π) (rho : Rho) (t : Vec 6 Fq)
  | moved (old : Label p π) (R : Record p π) (r : ℕ) (M : Members p) (V : Script p π)
inductive Job (p : Setup) (π : Primitives)
  | keygen (R : Record p π) (r : ℕ) | sign (name : Label p π) (w B r : ℕ) | reshare (old : Label p π) (R : Record p π) (r : ℕ)
/-- The old sharing (none in key generation), the label and the committee. The old name holds the old record. -/
abbrev Purpose (p : Setup) (π : Primitives) := Option (Label p π) × ℕ × Committee p
def Label.record : Label p π → Record p π | .born R .. => R | .moved _ R .. => R
def Label.purpose : Label p π → Purpose p π
  | .born R .. => (none, R.label, R.com) | .moved old R .. => (some old, R.label, R.com)
def Label.root : Label p π → Label p π | .moved old .. => old.root | n => n
def Label.depth : Label p π → ℕ | .born .. => 1 | .moved old .. => old.depth + 1
def Job.name : Job p π → Option (Label p π) | .keygen .. => none | .sign n .. => some n | .reshare n .. => some n
/-- The record of the committee that runs the job, and the purpose of its link keys. -/
def Job.record : Job p π → Record p π | .keygen R _ => R | .sign n .. => n.record | .reshare n .. => n.record
def Job.purpose : Job p π → Purpose p π | .keygen R _ => (none, R.label, R.com) | .sign n .. => n.purpose | .reshare n .. => n.purpose
def Job.com (x : Job p π) : Committee p := x.record.com
/-- The record that takes shares in the job, with its purpose. -/
def Job.fresh : Job p π → Option (Purpose p π × Record p π)
  | .keygen R _ => some ((none, R.label, R.com), R) | .sign .. => none | .reshare n R _ => some ((some n, R.label, R.com), R)
/-- The key that a resharing lists for newcomer `j`. -/
def Job.taker (x : Job p π) (j : Party p) : π.kem.EK := match x with | .reshare _ R _ => R.keys j | x => x.record.keys j
abbrev Batch (p : Setup) (π : Primitives) := Job p π × Members p
inductive Claim (p : Setup) (π : Primitives) | vouch (V : Script p π) | shares (V : Script p π) (v : List Fq) | vote
/-- What a giver sends each newcomer: a ciphertext and the share under a stream. -/
abbrev Parcels (p : Setup) (π : Primitives) := Party p → Option (π.kem.CT × Vec 5 Fq)
/-- The signed texts. -/
inductive Text (p : Setup) (π : Primitives)
  | hello (n : ℕ) (job : Job p π) (ek : π.kem.EK) | head (sid : Batch p π) (h : Head p π) | objection (ek : π.kem.EK) (i : Party p)
  | claim (sid : Batch p π) (y : Claim p π) | link (u : Purpose p π) (ek : π.kem.EK)
  | gift (sid : Batch p π) (V : Script p π) (a : Parcels p π)

/-- The inputs of the oracle. A key `k` at `sid, i, l` is one that dealer `i` drew for member `l`, but `tag` takes the tag key and `pad` the pad key of the pair. -/
inductive In (p : Setup) (π : Primitives)
  | mask (spare : Bool) (K : Key) (ct : π.kem.CT) (sid : Batch p π) (i l : Party p) (κ : Digest)
  | kappa (k : Key) (sid : Batch p π) (i l : Party p) | stream (k : Key) (sid : Batch p π) (i l : Party p)
  | half (k : Key) (sid : Batch p π) (i l : Party p) | tagKey (k : Key) (sid : Batch p π) (i l : Party p)
  | tag (k : Key) (sid : Batch p π) (i l : Party p) (x : Claim p π)
  | pad (k : Key) (sid : Batch p π) (V : Script p π) (G : Finset (Party p)) (b : ℕ) (i l : Party p)
  | deal (sid : Batch p π) (i : Party p) (w : Wires p π) | coin (sid : Batch p π) (V : Script p π)
  | give (K : Key) (ct : π.kem.CT) (sid : Batch p π) (V : Script p π) (i j : Party p)
abbrev In.Out : In p π → Type
  | .mask .. | .half .. | .tagKey .. | .tag .. => Key | .kappa .. => Digest | .stream .. | .pad .. | .give .. => Long
  | .deal .. | .coin .. => Ext Fq
def In.law : (x : In p π) → PMF x.Out
  | .mask .. | .half .. | .tagKey .. | .tag .. => unif Key | .kappa .. => unif Digest | .stream .. | .pad .. | .give .. => unif Long
  | .deal .. | .coin .. => unif (Ext Fq)

abbrev Sigs (p : Setup) (π : Primitives) := Party p → Option π.sig.Sig
abbrev Tags (p : Setup) := Party p → Option Key
/-- A claim comes with a tag, or with a signature that counts for every member. -/
abbrev Proofs (p : Setup) (π : Primitives) := Party p → Option (Key ⊕ π.sig.Sig)
/-- The number after a move's name is the process that acts. `status` shows where a process stands. -/
inductive Move (p : Setup) (π : Primitives)
  | enrol (i : Party p) (vk : π.sig.PK) | draw (i : Party p) (u : Purpose p π) | start (i : Party p) (job : Job p π) (links : Sigs p π)
  | receive (j : Party p) (sid : Batch p π) (V : Script p π) (links : Sigs p π) (gifts : Party p → Option (Parcels p π × π.sig.Sig))
  | deal (n : ℕ) (M : Members p) (spares : Party p → π.kem.EK) (hellos objections : Sigs p π)
  | test (n : ℕ) (D : Finset (Party p)) (h : Party p → Option (Head p π)) (s : Sigs p π) (answers : Party p → Option (π.kem.CT × Key))
  | answer (n : ℕ) (l : Party p) (s : π.sig.Sig)
  | parts (n : ℕ) (groups : ℕ → Option (Finset (Party p))) | sums (n : ℕ) (o : List Fq) | coin (n : ℕ)
  | vouch (n : ℕ) | pass (n : ℕ) (τ : Proofs p π) | release (n : ℕ) | take (n : ℕ) (P : List (Poly p)) (τ : Proofs p π)
  | message (n : ℕ) (m : Bytes) | vote (n : ℕ) | disclose (n : ℕ) (τ : Proofs p π) | attest (n : ℕ) (y : Claim p π) | status (n : ℕ)
/-- What a process sends. -/
structure Sent (p : Setup) (π : Primitives) where
  (values : List Fq := []) (keys : List Key := []) (tags : Tags p := fun _ => none) (sigs : Sigs p π := fun _ => none)
  (head : Option (Head p π) := none) (ek : Option π.kem.EK := none) (ct : Option π.kem.CT := none)
  (script : Option (Script p π) := none) (halted : Bool := false) (names : List (Label p π) := [])
  (parcels : Parcels p π := fun _ => none) (stored : Bool := false)
/-- It calls the oracle and drives the processes, and returns the name of a stored key, a message and a signature. -/
abbrev Adversary (p : Setup) (π : Primitives) :=
  Public p.N π → Prog (In p π ⊕ Move p π) (Two In.Out fun _ => Sent p π) (Label p π × Bytes × Sig)

/-- A process. `out` and `coins` hold the keys and coins that it drew, `mine` its own points, and `keys` the keys that it accepted. -/
structure Proc (p : Setup) (π : Primitives) where
  (party : Party p) (job : Job p π) (slot : Slot π) (spare : π.kem.EK × π.kem.DK) (members : Option (Members p × (Party p → π.kem.EK)))
  (out coins : Party p → Key) (own : Option (Head p π)) (mine : Rows p Fq) (objected : Finset (Party p))
  (keys : Party p → Option Key) (points : Party p → Rows p Fq) (script : Option (Script p π)) (halted : Bool) (said : List (Claim p π))
/-- The link keys that honest parties have drawn, in the order of their slots. -/
abbrev Drawn (p : Setup) (π : Primitives) := List (Party p × Purpose p π × π.kem.EK)
/-- `first` lists each opening after a lock at its first release, with the count of attempts that begin there. -/
structure State (p : Setup) (π : Primitives) where
  (procs : List (Proc p π)) (disk : List (Party p × Label p π × Vec 5 Fq)) (first : List (Batch p π × Script p π × ℕ))
  (seeds : Drawn p π)
def State.stored (s : State p π) (i : Party p) (name : Label p π) : Option (Vec 5 Fq) :=
  (s.disk.find? fun x => x.1 = i ∧ x.2.1 = name).map (·.2.2)
def Script.push (V : Script p π) (e : Event p) : Script p π := { V with rest := V.rest ++ [e] }
/-- The first slot whose entry has the property. -/
def Drawn.slot (σ : Drawn p π) (P : Party p × Purpose p π × π.kem.EK → Prop) : Option (Slot π) :=
  (List.finRange π.slots).find? fun b => ∃ x ∈ σ[b.val]?, P x
/-- The `f + 1` listed members after `i`, in the cyclic order of their points. -/
def seeded (c : Committee p) (M : Members p) (i : Party p) : List (Party p) :=
  let L := ((List.finRange p.N).filter fun l => (M l).isSome).mergeSort fun a b => (c.point a).val ≤ (c.point b).val
  (L.rotate (L.idxOf i + 1)).take (c.f + 1)
/-- The polynomial through the streams of the seeded members. -/
def through (c : Committee p) (M : Members p) (i : Party p) (s : Party p → Fq) : Poly p :=
  let S := (seeded c M i).toFinset
  fun k => (∑ l ∈ S, .C (s l) * ∏ m ∈ S.erase l, .C (c.point l - c.point m)⁻¹ * (.X - .C (c.point m)) : Polynomial Fq).coeff k
/-- A number for each record, one to one if link keys are countable. The proofs use nothing else, so any one-to-one numbering serves, such as an
encoding of the record read as a number. It keeps names of different records apart in the ideal game, and the simulator computes it. -/
def Record.number (R : Record p π) : ℕ := epsilon (fun f : Record p π → ℕ => f.Injective) R
/-- The setting of a job and the number of its new record, as one number. -/
def Job.rows : Job p π → ℕ
  | .keygen R r => Nat.pair r R.number | .sign _ _ _ r => Nat.pair r 0 | .reshare _ R r => Nat.pair r R.number
/-- The committees and the key of a name, with no header. -/
def Label.bare : Label p π → Name p
  | .born R r M _ rho t => .born R.com (Nat.pair r R.number) M [] rho t
  | .moved old R r M _ => .moved old.bare R.com (Nat.pair r R.number) M []
/-- The task of a job, as far as programs and sizes read it. -/
def Job.task (x : Job p π) : Task p := ⟨match x with
  | .keygen R _ => .keygen R.com | .sign a w B _ => .sign a.bare w B | .reshare a R _ => .reshare a.bare R.com, x.rows⟩
/-- The rows of a dealing in the batch. -/
def Batch.rows (sid : Batch p π) : ℕ := rowsOf (sid.1.task, sid.2)

variable (enc : Text p π → Bytes) (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat)
/-- Where a process stands, and whether it has locked. -/
def place (s : State p π) (x : Proc p π) : Plan Fq × Bool := match x.script, x.members with
  | some V, some M =>
    (program Γ H E (size (x.job.task, M.1) V.D) ((x.job.name.bind (s.stored x.party)).getD 0)
      (tape x.job.com V.D x.points) x.job.task.kind).run V.rest
  | _, _ => (.stop, false)

/-- The code of the parties calls the service and the oracle. -/
abbrev Code (p : Setup) (π : Primitives) := Prog (Service p.N π ⊕ In p π) (Two Service.Reply In.Out)
def use (x : Service p.N π) : Code p π x.Reply := call (R := Two Service.Reply In.Out) (.inl x)
def ask (x : In p π) : Code p π x.Out := call (R := Two Service.Reply In.Out) (.inr x)
def signedBy (i : Party p) (m : Text p π) (s : Option π.sig.Sig) : Code p π Prop := s.elim (pure False) fun s => use (.verify i (enc m) s)
/-- The seat of a member: the number of members before it. Committees that pass their check have a seat for each member if `p.T ≤ π.seats`. -/
def seatOf (π : Primitives) (c : Committee p) (i : Party p) : Option (Fin π.seats) :=
  if h : i ∈ c.members ∧ #{j ∈ c.members | j < i} < π.seats then some ⟨_, h.2⟩ else none
/-- The link to slot `b` from the seat of `i` in `c`. -/
def linkAt (c : Committee p) (i : Party p) (gift : Bool) (b : Slot π) : Code p π (Option (π.kem.CT × Key)) :=
  (seatOf π c i).elim (pure none) fun k => use (.link (tag k gift) b)
/-- The one encapsulation from the slot `a` of party `i`, drawn for the purpose `u`, to the key `ek`. It is a link if `ek` is an honest key
of the same purpose, or of a purpose that names a sharing of `u`. The slot of `ek` then fixes `u`, so that a seat stands for one sender. -/
def linkTo (σ : Drawn p π) (a : Slot π) (i : Party p) (u : Purpose p π) (ek : π.kem.EK) : Code p π (Option (π.kem.CT × Key)) :=
  match σ.slot fun x => x.2.2 = ek ∧ x.2.1 = u, σ.slot fun x => x.2.2 = ek ∧ x.2.1.1.map Label.purpose = some u with
  | some b, _ => linkAt u.2.2 i false b
  | none, some b => linkAt u.2.2 i true b
  | none, none => use (.wrap a ek)
/-- The check of a record: bounds, distinct keys, and the signature of each member on its key with the purpose. -/
def checkRecord (u : Purpose p π) (R : Record p π) (links : Sigs p π) : Code p π Prop :=
  (fun ok => R.com.Ok ∧ 1 ≤ R.com.f ∧ Set.InjOn R.keys R.com.members ∧ ∀ l ∈ R.com.members, ok l) <$>
    each p.N fun l => signedBy enc l (.link u (R.keys l)) (links l)
/-- The tags of `x` on a claim, under the keys that it accepted. -/
def tagsOn (x : Proc p π) (sid : Batch p π) (y : Claim p π) : Code p π (Tags p) :=
  each p.N fun l => (x.keys l).elim (pure none) fun k => do some <$> ask (.tag (← ask (.tagKey k sid l x.party)) sid l x.party y)
/-- The listed members `i` that prove the claim `y i`, by a tag under the key that `x` drew for them or by a signature. -/
def valid (x : Proc p π) (sid : Batch p π) (y : Party p → Claim p π) (τ : Proofs p π) : Code p π (Finset (Party p)) :=
  (fun v => univ.filter fun i => (sid.2 i).isSome ∧ v i) <$> each p.N fun i => match τ i with
    | some (.inl a) => do (fun (b : Key) => a = b) <$> ask (.tag (← ask (.tagKey (x.out i) sid x.party i)) sid x.party i (y i))
    | some (.inr s) => signedBy enc i (.claim sid (y i)) (some s)
    | none => pure False
/-- The parts of block `b`: the weighted local values, and pads under the keys of the pairs. -/
def part (x : Proc p π) (sid : Batch p π) (V : Script p π) (G : Finset (Party p)) (b : ℕ) (a : List Fq) : Code p π (List Fq) :=
  let j := x.party
  (G.erase j).toList.foldlM (fun a i => do
    let k : Key := (← ask (.half (x.out i) sid j i)) + (← ask (.half ((x.keys i).getD 0) sid i j))
    let y : Long ← ask (.pad k sid V G b (min i j) (max i j))
    pure (a.mapIdx fun c v => if j < i then v + nth y c else v - nth y c)) (a.map (sid.1.com.weight G j * ·))
/-- A key under the mask of an encapsulation. -/
def masked (spare : Bool) (c : π.kem.CT × Key) (sid : Batch p π) (i l : Party p) (κ : Digest) (k : Key) : Code p π Key :=
  (fun (m : Key) => k + m) <$> ask (.mask spare c.2 c.1 sid i l κ)

/-- The check of a list. It gives an encapsulation for each member, to its spare key if it has objected. -/
def checkList (σ : Drawn p π) (n : ℕ) (x : Proc p π) (M : Members p) (spares : Party p → π.kem.EK) (hellos objections : Sigs p π)
    (coins : Party p → Key) : Code p π (Option (Party p → Option (Bool × π.kem.CT × Key))) := do
  let j := x.party; let c := x.job.com; let ek := x.job.record.keys
  let ok ← each p.N fun i => (M i).elim (pure True) fun m => signedBy enc i (.hello m x.job (spares i)) (hellos i)
  let objects ← each p.N fun l => signedBy enc l (.objection (ek l) j) (objections l)
  let links ← each p.N fun l => if objects l then pure (some (π.wrap (spares l) (coins l))) 
    else if (M l).isSome then linkTo σ x.slot j x.job.purpose (ek l) else pure none
  pure (if x.members = none ∧ M j = some n ∧ (∀ i, (M i).isSome → i ∈ c.members) ∧ c.T ≤ #{i | (M i).isSome} ∧
    #{i | (M i).isSome} ≤ c.T + c.f ∧ (∀ i, ok i) ∧
    ∀ l, (M l).isSome → (links l).isSome then some fun l => ((M l).filter fun _ => l ≠ j).bind fun _ => (links l).map (decide (objects l), ·) else none)
/-- The header for the keys `k`, their hashes, the items and `Σ` as a function of `γ`, with its signature. -/
def publish (x : Proc p π) (M : Members p) (spares : Party p → π.kem.EK) (links : Party p → Option (Bool × π.kem.CT × Key))
    (k coins : Party p → Key) (mine : Rows p Fq) (κ : Party p → Digest) (item : Party p → Rows p Fq) (gamma : Wires p π → Code p π (Ext Fq))
    (sigma : Ext Fq → Fin (p.f + 1) → Ext Fq) : Code p π (Sent p π × Proc p π) := do
  let j := x.party; let sid : Batch p π := (x.job, M)
  let w ← each p.N fun l => (links l).elim (pure none) fun e =>
    (fun m => some ⟨e.1, e.2.1, m, κ l, item l⟩) <$> masked e.1 e.2 sid j l (κ l) (k l)
  let γ ← gamma w
  let h : Head p π := ⟨w, sigma γ, γ⟩
  let σ ← use (.sign j (enc (.head sid h)))
  pure ({ head := some h, sigs := fun _ => σ }, { x with members := some (M, spares), out := k, coins, own := some h, mine })
/-- Dealing: the streams of the seeded members fix the polynomials. -/
def deal (σ : Drawn p π) (n : ℕ) (x : Proc p π) (M : Members p) (spares : Party p → π.kem.EK) (hellos objections : Sigs p π) :
    Code p π (Sent p π × Proc p π) := do
  let j := x.party; let sid : Batch p π := (x.job, M)
  let (k, coins) ← sample (unif ((Party p → Key) × (Party p → Key)))
  let some links ← checkList enc σ n x M spares hellos objections coins | pure ({}, x)
  let κ ← each p.N fun l => ask (.kappa (k l) sid j l)
  let s ← each p.N fun l => spread sid.rows <$> ask (.stream (k l) sid j l)
  let c : Rows p (Poly p) := fun t => through x.job.com M j (s · t)
  publish enc x M spares links k coins (fun t => x.job.com.at (c t) j) κ (fun l t => x.job.com.at (c t) l - s l t) (fun w => ask (.deal sid j w)) fun γ => (header sid.rows c γ).sigma
/-- The key that member `x` unmasks from dealer `i`, if its hash fits. An answer counts only after an objection. -/
def unmask (x : Proc p π) (sid : Batch p π) (i : Party p) (w : Wire p π) (a : Option (π.kem.CT × Key)) : Code p π (Option Key) := do
  let (ct, c) := if i ∈ x.objected then a.getD (w.ct, w.c) else (w.ct, w.c)
  let spare : Bool := w.spare ∨ (i ∈ x.objected ∧ a.isSome)
  let K ← if spare then pure (π.opens x.spare.2 ct) else use (.decaps x.slot ct)
  let k : Key := c - (← ask (.mask spare K ct sid i x.party w.kappa))
  pure (if (← ask (.kappa k sid i x.party)) = w.kappa then some k else none)
/-- The test. A false signature or challenge changes nothing, a key that fails on a link gives an objection, and any other failure halts. -/
def test (x : Proc p π) (sid : Batch p π) (D : Finset (Party p)) (h : Party p → Option (Head p π)) (s : Sigs p π)
    (answers : Party p → Option (π.kem.CT × Key)) : Code p π (Sent p π × Proc p π) := do
  let j := x.party; let c := x.job.com
  let wire (i : Party p) := (h i).bind (·.wires j)
  let signed ← each p.N fun i => (h i).elim (pure True) fun k => signedBy enc i (.head sid k) (s i)
  if ∃ i, ¬ signed i then return ({}, x)
  let hashed ← each p.N fun i => (h i).elim (pure True) fun k => (k.gamma = ·) <$> ask (.deal sid i k.wires)
  if ∃ i, ¬ hashed i then return ({}, x)
  let ok (i : Party p) := if (h i).isSome then i ∈ D ∧ (sid.2 i).isSome ∧ ((wire i).isSome ∨ i = j) ∧ ∀ k ∈ h i, c.cut k.sigma = k.sigma
    else i ∉ D
  if ¬ (j ∈ D ∧ c.T ≤ #D ∧ h j = x.own ∧ ∀ i, ok i) then return ({}, { x with halted := true })
  let keys ← each p.N fun i => (wire i).elim (pure none) fun w => unmask x sid i w (answers i)
  let late : Finset (Party p) := {i | keys i = none ∧ ∃ w ∈ wire i, ¬ w.spare ∧ ¬ (i ∈ x.objected ∧ (answers i).isSome)}
  if late.Nonempty then
    let σ ← each p.N fun i => if i ∈ late then use (.sign j (enc (.objection (x.job.record.keys j) i))) else pure none
    return ({ sigs := σ }, { x with objected := x.objected ∪ late })
  let points ← each p.N fun i => match keys i, wire i with
    | some k, some w => (fun v => spread sid.rows v + w.item) <$> ask (.stream k sid i j)
    | _, _ => pure (if i = j then x.mine else 0)
  pure ({}, if ∀ i ∈ D, ((keys i).isSome ∨ i = j) ∧ ∀ k ∈ h i, ∑ e, c.point j ^ e.val • k.sigma e = total k.gamma (points i)
    then { x with keys, points, script := some ⟨D, h, []⟩ } else { x with keys, halted := true })

/-- The encapsulations of a giver to all newcomers. -/
def reach (σ : Drawn p π) (x : Proc p π) (R : Record p π) : Code p π (Option (Party p → Option (π.kem.CT × Key))) :=
  (fun links => if ∃ j ∈ R.com.members, links j = none then none else some links) <$>
    each p.N fun j => if j ∈ R.com.members then linkTo σ x.slot x.party x.job.purpose (R.keys j) else pure none
/-- A giver puts the share of each newcomer under a stream from their link, and signs all parcels. -/
def hand (x : Proc p π) (sid : Batch p π) (V : Script p π) (links : Party p → Option (π.kem.CT × Key)) (share : Party p → Vec 5 Fq) :
    Code p π (Sent p π) := do
  let parcels : Parcels p π ← each p.N fun j => (links j).elim (pure none) fun e =>
    (fun (y : Long) => some (e.1, fun k => share j k + nth y k)) <$> ask (.give e.2 e.1 sid V x.party j)
  let s ← use (.sign x.party (enc (.gift sid V parcels)))
  pure { parcels, sigs := fun _ => s }
/-- What newcomer `j` reads with the key of slot `b` from each member of the old committee whose signature holds. -/
def gather (b : Slot π) (j : Party p) (sid : Batch p π) (V : Script p π) (gifts : Party p → Option (Parcels p π × π.sig.Sig)) :
    Code p π (Party p → Option (List Fq)) :=
  each p.N fun i => match gifts i with
    | some (a, s) => do
      let (true, some (ct, c)) := (decide (i ∈ sid.1.com.members ∧ (← signedBy enc i (.gift sid V a) (some s))), a j) | pure none
      let y : Long ← ask (.give (← use (.decaps b ct)) ct sid V i j)
      pure (some (List.ofFn fun k => c k - nth y k))
    | none => pure none
/-- The checks of a newcomer, and what it reads. The test of `Fit` reads the corrupt set, and stands for the premise on the callers. -/
def arrive (σ : Drawn p π) (j : Party p) (sid : Batch p π) (V : Script p π) (links : Sigs p π)
    (gifts : Party p → Option (Parcels p π × π.sig.Sig)) : Code p π (Option (Party p → Option (List Fq))) := do
  let .reshare old R _ := sid.1 | pure none
  let u : Purpose p π := (some old, R.label, R.com)
  let some b := σ.slot (· = (j, u, R.keys j)) | pure none
  if j ∈ R.com.members ∧ old.record.com.Ok ∧ old.record.com.Fit ∧ (← checkRecord enc u R links) then some <$> gather enc b j sid V gifts
  else pure none

/-- One step of process `n`, which has joined the batch `sid`. A step that the rules refuse changes nothing. -/
def step (n : ℕ) (x : Proc p π) (sid : Batch p π) (spares : Party p → π.kem.EK) (mv : Move p π) (s : State p π) :
    Code p π (Sent p π × State p π) :=
  let j := x.party; let com := x.job.com
  let (c, locked) := place Γ H E s x
  let put (y : Proc p π) : State p π := { s with procs := s.procs.set n y }
  let say (y : Proc p π) (z : Claim p π) : Proc p π := { y with said := z :: y.said }
  match mv with
  | .answer _ l t => (x.own.bind (·.wires l)).elim (pure ({}, s)) fun w => do
    if ¬ (← signedBy enc l (.objection (x.job.record.keys l) j) (some t)) then return ({}, s)
    let e := π.wrap (spares l) (x.coins l)
    pure ({ ct := some e.1, keys := [← masked true e sid j l w.kappa (x.out l)] }, s)
  | .attest _ y => if y ∈ x.said then (fun σ => ({ sigs := fun _ => σ }, s)) <$> use (.sign j (enc (.claim sid y))) else pure ({}, s)
  | .vote _ => if locked then pure ({}, s) else
      (fun τ => ({ tags := τ }, put (say { x with halted := true } .vote))) <$> tagsOn x sid .vote
  | .disclose _ τ => (fun A => if .vote ∈ x.said ∧ com.T ≤ #(insert j A) then ({ keys := List.ofFn x.out ++ List.ofFn x.coins }, s) else ({}, s)) <$>
      valid enc x sid (fun _ => .vote) τ
  | .test _ D h t a => if x.halted ∨ x.script.isSome then pure ({}, s) else (fun y => (y.1, put y.2)) <$> test enc x sid D h t a
  | mv => match x.halted, x.script with
    | false, some V =>
      let next (e : Event p) : Proc p π := { x with script := some (V.push e) }
      let give (v : List Fq) (note : Note) (y : Proc p π) (tagged : Bool) : Code p π (Sent p π × State p π) := do
        let τ ← if tagged then tagsOn x sid (.shares V v) else pure fun _ => none
        let s' := put (say y (.shares V v))
        pure ({ values := v, tags := τ },
          if locked ∧ ¬ ∃ k, (sid, V, k) ∈ s.first then { s' with first := (sid, V, note.length) :: s.first } else s')
      match mv, c with
      | .parts _ g, .sum v _ => if v.length ≤ 2 ^ 24 ∧ ∀ i < #V.D, ∀ G ∈ g i, G ⊆ V.D ∧ #G = 2 * com.f + 1 then
          (fun o => ({ values := o.flatten }, s)) <$> (List.range #V.D).mapM fun b =>
            let a := (v.take (start v.length #V.D (b + 1))).drop (start v.length #V.D b)
            match g b with | some G => if j ∈ G then part x sid V G b a else pure (a.map fun _ => 0) | none => pure (a.map fun _ => 0)
        else pure ({}, s)
      | .sums _ o, .sum v _ => pure ({}, if o.length = v.length then put (next (.sums o)) else s)
      | .coin _, .coin _ => (fun r => ({}, put (next (.coin r)))) <$> ask (.coin sid V)
      | .vouch _, .echo _ => (fun τ => ({ tags := τ }, put (say x (.vouch V)))) <$> tagsOn x sid (.vouch V)
      | .pass _ τ, .echo _ => (fun A => ({}, if .vouch V ∈ x.said ∧ com.T ≤ #(insert j A) then put (next .echoed) else s)) <$>
          valid enc x sid (fun _ => .vouch V) τ
      | .message _ m, .ask _ => pure ({}, put (next (.message m)))
      | .release _, .show v note _ => give v note x true
      | .release _, .tell v _ => match x.job with
        | .reshare _ R _ => do
          let some links ← reach s.seeds x R | pure ({}, s)
          let o ← hand enc x sid V links fun l k => (slice v l).getD k 0
          pure (o, { put (say (next .told) (.shares V [])) with
            first := if ∃ k, (sid, V, k) ∈ s.first then s.first else (sid, V, 0) :: s.first })
        | _ => give v [] (next .told) false
      | .take _ P τ, .show v _ k => do
        let y (i : Party p) : Claim p π := .shares V (P.map (com.at · i))
        let A ← valid enc x sid y τ
        let o := P.map (· 0)
        pure ({}, if P.length = v.length ∧ (∀ c ∈ P, com.cut c = c) ∧ y j ∈ x.said ∧ 2 * com.f + 1 ≤ #(insert j A) then
          match k o with
          | .store rho t s1 => { put (next (.shown o)) with
              disk := s.disk ++ [(j, .born x.job.record x.job.rows.unpair.1 sid.2 (V.push (.shown o)) rho t, s1)] }
          | _ => put (next (.shown o))
        else s)
      | _, _ => pure ({}, s)
    | _, _ => pure ({}, s)
def Move.proc : Move p π → ℕ
  | .deal n .. | .test n .. | .answer n .. | .parts n _ | .sums n _ | .coin n | .vouch n | .pass n _ | .release n | .take n ..
  | .message n _ | .vote n | .disclose n _ | .attest n _ | .status n => n
  | _ => 0
/-- A move of a process. -/
def drive (mv : Move p π) (s : State p π) : Code p π (Sent p π × State p π) := match mv, s.procs[mv.proc]? with
  | .enrol i vk, _ => (fun _ => ({}, s)) <$> use (.enrol i vk)
  | .draw i u, _ =>
    if h : i ∉ p.C ∧ (∀ x ∈ s.seeds, ¬ (x.1 = i ∧ x.2.1 = u)) ∧ s.seeds.length < π.slots then do
      let ek ← use (.key ⟨s.seeds.length, h.2.2⟩)
      let σ ← use (.sign i (enc (.link u ek)))
      pure ({ ek := some ek, sigs := fun _ => σ }, { s with seeds := s.seeds ++ [(i, u, ek)] })
    else pure ({}, s)
  | .start i job links, _ => do
    let some b := s.seeds.slot (· = (i, job.purpose, job.record.keys i)) | pure ({}, s)
    let ok ← job.fresh.elim (pure True) fun x => checkRecord enc x.1 x.2 links
    if s.procs.length < p.procs ∧ ok ∧ job.com.Ok ∧ i ∈ job.com.members ∧ ∀ n ∈ job.name, (s.stored i n).isSome then do
      let e ← closed π.kem.keygen
      let σ ← use (.sign i (enc (.hello s.procs.length job e.1)))
      pure ({ ek := some e.1, sigs := fun _ => σ },
        { s with procs := s.procs ++ [⟨i, job, b, e, none, 0, 0, none, 0, ∅, fun _ => none, 0, none, false, []⟩] })
    else pure ({}, s)
  | .receive j sid V links gifts, _ => do
    let (some got, .reshare old R r) := (← arrive enc s.seeds j sid V links gifts, sid.1) | pure ({}, s)
    pure ((pick old.record.com {i | (got i).isSome} fun i => (got i).getD []).elim ({}, s) fun v =>
      ({ stored := true }, { s with disk := s.disk ++ [(j, .moved old R r sid.2 V, v)] }))
  | .deal n M e a b, some x => (fun y => (y.1, { s with procs := s.procs.set n y.2 })) <$> deal enc s.seeds n x M e a b
  | .status _, some x => pure ({ script := x.script, halted := x.halted, names := (s.disk.filter (·.1 = x.party)).map (·.2.1) }, s)
  | mv, some x => x.members.elim (pure ({}, s)) fun M => step enc Γ H E mv.proc x (x.job, M.1) M.2 mv s
  | _, none => pure ({}, s)
def answer : (x : In p π ⊕ Move p π) → State p π → Code p π (Two In.Out (fun _ => Sent p π) x × State p π)
  | .inl x, s => (·, s) <$> ask x
  | .inr mv, s => drive enc Γ H E mv s

/-! ## The game -/
def State.born (s : State p π) : List (Batch p π) :=
  (s.first.reverse.filterMap fun x => match x.1.1 with | .keygen .. => some x.1 | _ => none).eraseDups
/-- The key was made within the bound, and no honest holder has sent shares from a fit committee in its tree to an unfit one. -/
def State.Protects (s : State p π) (root : Label p π) : Prop :=
  root.bare.Fit ∧ ∀ x ∈ s.first, ∀ old R r, x.1.1 = .reshare old R r → old.root = root → old.bare.Fit → R.com.Fit
/-- Enough members of one fit committee in the tree echoed the message at one place of one batch. Corrupt members count. -/
def State.Excused (s : State p π) (root : Label p π) (m : Bytes) : Prop := ∃ name w B r M V, Label.root name = root ∧
  name.record.com.Ok ∧ name.bare.Fit ∧ name.record.com.T ≤ #(p.C ∩ name.record.com.members) + #{j | ∃ x ∈ s.procs,
    x.party = j ∧ x.job = .sign name w B r ∧ x.members.map (·.1) = some M ∧ .vouch (Script.push V (.message m)) ∈ x.said}
/-- The parties and the adversary as one client of the service. The rule for winning is that of `Gyre.Reshare.game`.
`NG` and `N` cap the key generations and the attempts of all keys together. -/
def client (NG N : ℕ) (𝒜 : Adversary p π) : Client p.N π := fun keys => do
  let ((name, m, σ), s) ← aside In.law ((𝒜 keys).serve (answer enc Γ H E) ⟨[], [], [], []⟩)
  pure ((← closed (accepts (fun x => (pure (H x) : Prog Empty Keyed.Nil Out)) 55 (.of (name.bare.key.1, E name.bare.key.1) name.bare.key.2) m σ)) ∧
    (∃ i, (s.stored i name).isSome) ∧ name.bare.Fit ∧ s.Protects name.root ∧ ¬ s.Excused name.root m ∧ s.born.length ≤ NG ∧
    (s.first.map (·.2.2)).sum ≤ N)
end Gyre.Records
