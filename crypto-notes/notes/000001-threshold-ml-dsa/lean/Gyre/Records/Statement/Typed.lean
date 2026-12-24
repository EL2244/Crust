import Gyre.Keyed.Statement.Typed
import Gyre.Records.Statement.Real
import Gyre.Party.Bridge.Statement.Prims
/-! # Gyre's party with typed inputs, for many records and resharing

The steps of the party of `Gyre.Party`, where each input of cSHAKE256 and each message is a typed value, and one move is one step.
The digests of purposes, records, tasks, lists, parcels, headers, views, statements, groups, names, messages, gifts and signed texts are outputs of
the random oracle. A newcomer sees the batch and the view of a resharing as digests alone, and its own parcel beside the digests of the others.

In some ways this party allows more than the code does. `certify` signs any digest in any state, so no claim here says that a certificate shows a true key.
A false digest or length of a parcel, a header of a wrong form, a header in the member's own place that it did not make, or a set of dealers of a wrong form
halts the process, where the code refuses the message and goes on. A party
may store many names under one link key and erases nothing. It checks the signed link keys of a record when the record takes shares,
and keeps the record beside the share. In other ways it differs or allows less. The code names, stores and hashes the form of
the masks, and here one form serves all keys of a run. A member whose identity key is not an
honest party's takes the place of its number among the corrupt parties, so these must be as many as a record has members. A party draws one link key for a
purpose, and only as a member. A newcomer takes its share by `Gyre.Reshare.pick`. Beside more than `f` false gifts, the code's decoder may give a share where
`pick` refuses. The wider game of `Gyre.Records.Statement.TypedGivers` counts that case as a win. A round of parts has at most `2 ^ 24` values.

What stays ideal: seeds are fresh draws, a nonce is a value of a private random function, and a link key cannot be
named before it is shown, where no term prices a guess of it. One premise lies on the callers: no honest newcomer is handed a share from a committee beyond its bound. The test of
`Fit` in `welcome` stands for it, since no party can make that test, and a run with such a hand-over is outside the claims for all keys.

The adversary plays the callers in all else. It may move a key to any committee within its bound, which then signs at its own threshold, and one
release to an unfit committee ends the protection of that key. Old committees keep their shares, so their approvals excuse for ever, and no claim
here speaks of healing or of erasure, or says that stored shares fit the key (`Gyre.Records.KeepsKey` says so for ideal digests alone). The fields `root` and `fit` serve the rule for winning, and no step reads them. -/
noncomputable section
namespace Gyre.Records
open Common Gyre.Circuit Classical Finset
open Gyre.Engine (Setup Party Poly Rows total trim Event View Members Plan Suite Note Ext header gyre)
open Gyre.Reshare (Committee program tape slice pick luck toOnline)
open Gyre.Keyed (Key closed Digest Long spread start)
open Gyre.Keyed.Typed (flat embed opens)
open scoped BigOperators

/-- The same KEM beside a signature scheme that checks nothing. On the ideal service the log alone decides for an honest signer, and a corrupt signer passes once it has enrolled. -/
def Primitives.bare (π : Primitives) : Primitives := { π with toPrimitives := π.toPrimitives.bare }
namespace Typed
variable {p : Setup} {π : Primitives}
/-- A ciphertext, the masked key, its name and the item. A member whose points are its stream alone gets no item. -/
structure Parcel (π : Primitives) where (ct : π.kem.CT) (c : Key) (kappa : Digest) (item : List Fq)
/-- One digest for each listed member in the order of points, and the values of `Σ` at the members whose points are their streams alone. -/
structure Head (p : Setup) where (digests : List Digest) (sums : Fin (p.f + 1) → Ext Fq)
/-- The two bytes of counts in a task that does not sign. Its digest holds them, and no program reads them. -/
abbrev Unread := Fin 256 × Fin 256
inductive Job | keygen (n : Unread) | sign (name : Digest) (w B : ℕ) | reshare (name : Digest) (n : Unread)
/-- A record as it is written: a label, the names of the old sharing and of its record (0 in key generation), the bounds, and the identity
keys and link keys of the members in the order of their numbers. -/
structure Sheet (π : Primitives) where (label : Bytes) (origin parent : Digest) (f T : ℕ) (ids : List π.sig.PK) (links : List π.kem.EK)
/-- A record with its committee among the parties, and the keys by party. -/
structure Record (p : Setup) (π : Primitives) extends Sheet π where
  (com : Committee p) (keys : Party p → π.kem.EK) (vk : Party p → Option π.sig.PK)
/-- The party at place `k`, from 0: the honest party with that identity key, or else corrupt party number `k`. -/
def seat (pub : Public p.N π) (ids : List π.sig.PK) (k : ℕ) : Option (Party p) := ids[k]?.bind fun v =>
  ((List.finRange p.N).find? fun j => j ∉ p.C ∧ pub j = v) <|> p.C.toList[k]?
/-- The committee that the identity keys name. A member's point is its number. -/
def seats (pub : Public p.N π) (f T : ℕ) (ids : List π.sig.PK) : Committee p :=
  let at' (j : Party p) := (List.range ids.length).find? (seat pub ids · = some j)
  ⟨{j | (at' j).isSome}, fun j => (at' j).elim 0 fun k => (k + 1 : ℕ), T, f⟩
def num (c : Committee p) (j : Party p) : ℕ := (c.point j).val
def Sheet.seated [Inhabited π.kem.EK] (pub : Public p.N π) (c : Sheet π) : Record p π :=
  let com := seats pub c.f c.T c.ids
  { c with com, keys := fun j => if j ∈ com.members then c.links.getD (num com j - 1) default else default
           vk := fun j => c.ids[num com j - 1]? }
/-- A ciphertext and a share under a stream. -/
abbrev Gift (π : Primitives) := π.kem.CT × Vec 5 Fq
abbrev Hellos (p : Setup) (π : Primitives) := Party p → Option (Digest × π.kem.EK)
/-- The inputs of `Hash` and of the chain of views. Parties go by their numbers in the record, and headers by their bytes, which
only the sizes of a batch can part. A pair `(l, i)` is an objection of `l` to `i`. -/
inductive Node (p : Setup) (π : Primitives)
  | purpose (label : Bytes) (origin parent : Digest) (f T : ℕ) (ids : List π.sig.PK) | record (purpose : Digest) (links : List π.kem.EK)
  | link (purpose : Digest) (ek : π.kem.EK) | key (rho : Rho) (t : Vec 6 Fq) | name (sid V key : Digest)
  | task (job : Job) (record : Digest) (key next : Option Digest) | matrix (v : List Fq)
  | objection (ek : π.kem.EK) (vk : Option π.sig.PK) | hello (task : Digest) (i : ℕ) (nonce : Digest) (ek : π.kem.EK)
  | gift (w : Gift π) | given (task sid V : Digest) (d : List Digest) | receipt (name record : Digest)
  | list (task : Digest) (M : List (ℕ × Digest × π.kem.EK)) (objections : List (ℕ × ℕ))
  | head (sid : Digest) (i : ℕ) (h : Bytes) | gamma (sid : Digest) (i : ℕ) (d : List Digest)
  | parcel (w : Option (Parcel π)) | statement (kind : ℕ) (sid V body : Digest) | group (V : Digest) (G : List ℕ)
  | body (v : List Fq) | message (m : Bytes) | approval (names : Digest × Digest) (m : Bytes)
  | first (sid : Digest) (D : List ℕ) (rest : Bytes) | next (V : Digest) (e : Event p)
/-- The contexts of signatures. -/
inductive Use | link | hello | header | objection | statement | approval | certificate | given | stored
/-- The inputs of the oracle. The adversary cannot read `nonce`. -/
inductive In (p : Setup) (π : Primitives)
  | mask (spare : Bool) (K : Key) (ct : π.kem.CT) (sid : Digest) (i l : ℕ) (κ : Digest)
  | kappa (k : Key) (sid : Digest) (i l : ℕ) | stream (k : Key) (sid : Digest) (i l : ℕ)
  | half (k : Key) (sid : Digest) (i l : ℕ) | tagKey (k : Key) (sid : Digest) (i l : ℕ)
  | tag (k : Key) (sid : Digest) (i l : ℕ) (y : Digest) | pad (k : Key) (sid : Digest) (i l : ℕ) (group : Digest) (b : ℕ)
  | give (K : Key) (ct : π.kem.CT) (sid V : Digest) (i j : ℕ)
  | coin (d : Digest) | hash (x : Node p π) | nonce (n : ℕ) (i : Party p) (task : Digest) (ek : π.kem.EK)
abbrev In.Out : In p π → Type
  | .mask .. | .half .. | .tagKey .. | .tag .. => Key | .kappa .. | .hash _ | .nonce .. => Digest | .stream .. | .pad .. | .give .. => Long
  | .coin _ => Ext Fq
def In.law : (x : In p π) → PMF x.Out
  | .mask .. | .half .. | .tagKey .. | .tag .. => unif Key | .kappa .. | .hash _ | .nonce .. => unif Digest
  | .stream .. | .pad .. | .give .. => unif Long | .coin _ => unif (Ext Fq)

/-- A giver's digests, its signature, and the parcel of one newcomer. -/
abbrev Gifts (p : Setup) (π : Primitives) := Party p → Option (List Digest × π.sig.Sig × Gift π)
/-- In `draw`, `old` gives the purpose and the keys of the old record. In `start`, `c` is the record that takes shares, and a signing ignores it.
`endorse` names a record by its digest and a key, and needs no share. -/
inductive Move (p : Setup) (π : Primitives)
  | draw (i : Party p) (label : Bytes) (origin : Digest) (old : Option (Digest × List π.kem.EK)) (f T : ℕ) (ids : List π.sig.PK)
  | start (i : Party p) (job : Job) (c : Sheet π) (links : Sigs p π)
  | receive (j : Party p) (who : Sheet π) (key : Rho × Vec 6 Fq) (c : Sheet π) (links : Sigs p π) (sid V : Digest) (gifts : Gifts p π)
      (n : Unread)
  | deal (n : ℕ) (M : Hellos p π) (hellos : Sigs p π) (objections : Party p → Sigs p π)
  | test (n : ℕ) (D : Finset (Party p)) (h : Party p → Option (Head p)) (w : Party p → Option (Parcel π)) (s : Sigs p π)
      (answers : Party p → Option (π.kem.CT × Key))
  | answer (n : ℕ) (l : Party p) (s : π.sig.Sig)
  | parts (n : ℕ) (groups : ℕ → Option (Finset (Party p))) | sums (n : ℕ) (o : List Fq) | coin (n : ℕ)
  | vouch (n : ℕ) | pass (n : ℕ) (τ : Proofs p π) | release (n : ℕ) | take (n : ℕ) (P : List (Poly p)) (τ : Proofs p π)
  | message (n : ℕ) (m : Bytes) (approvals : Option (Sigs p π)) | vote (n : ℕ) | disclose (n : ℕ) (τ : Proofs p π)
  | attest (n : ℕ) (y : Digest) | approve (n : ℕ) (m : Bytes) | endorse (i : Party p) (record : Digest) (key : Rho × Vec 6 Fq) (m : Bytes)
  | certify (i : Party p) (d : Digest) | status (n : ℕ)
/-- A status shows the events so far, the view, and the names with keys that the party stores. -/
structure Sent (p : Setup) (π : Primitives) where
  (values : List Fq := []) (keys : List Key := []) (tags : Tags p := fun _ => none) (sigs : Sigs p π := fun _ => none)
  (head : Option (Head p × (Party p → Option (Parcel π))) := none) (hello : Option (Digest × π.kem.EK) := none)
  (ct : Option π.kem.CT := none) (seen : Option (View p × Digest) := none) (halted : Bool := false)
  (names : List (Digest × Rho × Vec 6 Fq) := []) (ek : Option π.kem.EK := none) (digests : List Digest := [])
  (parcels : Party p → Option (Gift π) := fun _ => none) (stored : Bool := false)
abbrev Adversary (p : Setup) (π : Primitives) :=
  Public p.N π → Prog (In p π ⊕ Move p π) (Two In.Out fun _ => Sent p π) (Digest × Bytes × Sig)

structure Batch (p : Setup) (π : Primitives) where (sid : Digest) (M : Hellos p π) (objections : Finset (Party p × Party p))
structure Seen (p : Setup) where (D : Finset (Party p)) (rest : View p) (V : Digest)
/-- What is public of a stored share: the record with the digests of its purpose and of itself, the first name of the key, and whether
each committee from there on is within its bound. -/
structure Held (p : Setup) (π : Primitives) where
  (party : Party p) (name : Digest) (rho : Rho) (t : Vec 6 Fq) (record : Record p π) (purpose committee root : Digest) (fit : Prop)
/-- The task of a process: the record that runs it, the record that takes shares in a resharing, and the key with its name. -/
structure Duty (p : Setup) (π : Primitives) where
  (job : Job) (task : Digest) (who : Record p π) (purpose committee : Digest) (next : Record p π) (key : Rho × Vec 6 Fq × Digest)
  (root : Digest) (fit : Prop)
/-- `said` lists the statements that the process has made. -/
structure Proc (p : Setup) (π : Primitives) where
  (party : Party p) (duty : Duty p π) (slot : Slot π) (s1 : Vec 5 Fq) (nonce : Digest)
  (spare : π.kem.EK × π.kem.DK) (batch : Option (Batch p π)) (out coins : Party p → Key) (own : Option (Head p × (Party p → Option (Parcel π))))
  (mine : Rows p Fq) (objected : Finset (Party p)) (keys : Party p → Option Key) (points : Party p → Rows p Fq)
  (seen : Option (Seen p)) (halted : Bool) (said : List Digest) (approved : Option Digest)
/-- The link keys of honest parties in the order of their slots, each with its purpose and the purpose of the old record. -/
abbrev Drawn (p : Setup) (π : Primitives) := List (Party p × Digest × Option Digest × π.kem.EK)
/-- An opening after a lock at its first release. `breaks` marks shares sent from a fit committee to an unfit one. -/
structure Mark where (job : Job) (sid V : Digest) (count : ℕ) (root : Digest) (breaks : Prop)
structure State (p : Setup) (π : Primitives) where
  (seeds : Drawn p π) (procs : List (Proc p π)) (disk : List (Held p π × Vec 5 Fq)) (first : List Mark)
  (approved : List (Party p × Digest × (Rho × Vec 6 Fq) × Bytes))
def find (disk : List (Held p π)) (i : Party p) (name : Digest) : Option (Held p π) := disk.find? fun x => x.party = i ∧ x.name = name
def State.stored (s : State p π) (i : Party p) (name : Digest) : Option (Held p π × Vec 5 Fq) :=
  s.disk.find? fun x => x.1.party = i ∧ x.1.name = name
def Drawn.slot (σ : Drawn p π) (P : Party p × Digest × Option Digest × π.kem.EK → Prop) : Option (Slot π) :=
  (List.finRange π.slots).find? fun b => ∃ x ∈ σ[b.val]?, P x
def listed (M : Hellos p π) : Members p := fun i => (M i).map fun _ => 0
/-- The listed parties in the order of their points. -/
def roll (c : Committee p) (M : Members p) : List (Party p) :=
  ((List.finRange p.N).filter fun l => (M l).isSome).mergeSort fun a b => (c.point a).val ≤ (c.point b).val
def everyone (c : Committee p) : List (Party p) := roll c fun i => if i ∈ c.members then some 0 else none
/-- Sets, lists, objections and headers as they are hashed. -/
def numbers (c : Committee p) (G : Finset (Party p)) : List ℕ := (roll c fun i => if i ∈ G then some 0 else none).map (num c)
def hellos (c : Committee p) (M : Hellos p π) : List (ℕ × Digest × π.kem.EK) := (roll c (listed M)).filterMap fun i => (M i).map (num c i, ·)
def pairs (c : Committee p) (o : Finset (Party p × Party p)) : List (ℕ × ℕ) :=
  (everyone c).flatMap fun l => ((everyone c).filter fun i => (l, i) ∈ o).map fun i => (num c l, num c i)
def Head.lines (c : Committee p) (h : Head p) : Bytes :=
  (h.digests.map Party.Bridge.digestBytes).flatten ++ Party.pack (((List.ofFn h.sums).take (c.f + 1)).map List.ofFn).flatten
/-- The headers in the order of points, and the digest of the matrix. -/
def lines (c : Committee p) (h : Party p → Option (Head p)) (matrix : Option Digest) : Bytes :=
  ((roll c fun i => (h i).map fun _ => 0).filterMap fun i => (h i).map (Head.lines c)).flatten ++ matrix.elim [] Party.Bridge.digestBytes
/-- The sizes that fix the rows of a dealing, and the unread counts, as one number. -/
def setting (job : Job) (c next : Committee p) : ℕ :=
  Nat.pair (Nat.pair (Nat.pair c.T c.f) (match job with | .keygen _ => 0 | .sign _ _ B => 2 * B + 1 | .reshare .. => 2 * next.f + 2))
    (match job with | .keygen n | .reshare _ n => Nat.pair n.1 n.2 | .sign .. => 0)
def Duty.rows (d : Duty p π) (M : Hellos p π) : ℕ :=
  min p.rows (p.used (some (Nat.pair (setting d.job d.who.com d.next.com) 0)) #{i | (M i).isSome})
def Duty.kind (d : Duty p π) : Reshare.Kind p :=
  let a : Reshare.Name p := .born d.who.com 0 (fun _ => none) [] d.key.1 d.key.2.1
  match d.job with | .keygen _ => .keygen d.who.com | .sign _ w B => .sign a w B | .reshare .. => .reshare a d.next.com
/-- The members whose points from dealer `i` are their streams alone, and `Σ` by its coefficients and by its values at them. -/
def readers (c : Committee p) (M : Members p) (i : Party p) : List (Party p) := (roll c M).filter (· ∈ seeded c M i)
def values (c : Committee p) (M : Members p) (i : Party p) (σ : Fin (p.f + 1) → Ext Fq) (k : Fin (p.f + 1)) : Ext Fq :=
  if k.val ≤ c.f then ∑ e, c.point ((readers c M i).getD k i) ^ e.val • σ e else 0
def coefficients (c : Committee p) (M : Members p) (i : Party p) (v : Fin (p.f + 1) → Ext Fq) : Fin (p.f + 1) → Ext Fq :=
  epsilon fun σ => c.cut σ = σ ∧ values c M i σ = v

variable (enc : Use × Digest → Bytes) (mat : Rho → Vec 6 Fq → List Fq) (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat)
def Proc.plan (x : Proc p π) (b : Batch p π) (V : Seen p) : Plan Fq :=
  program Γ H E (x.duty.rows b.M * (#V.D - x.duty.who.com.f)) x.s1 (tape x.duty.who.com V.D x.points) x.duty.kind
def place (x : Proc p π) : Plan Fq × Bool := match x.seen, x.batch with
  | some V, some b => (x.plan Γ H E b V).run V.rest
  | _, _ => (.stop, false)

abbrev Code (p : Setup) (π : Primitives) := Prog (Service p.N π ⊕ In p π) (Two Service.Reply In.Out)
def use (x : Service p.N π) : Code p π x.Reply := call (R := Two Service.Reply In.Out) (.inl x)
def ask (x : In p π) : Code p π x.Out := call (R := Two Service.Reply In.Out) (.inr x)
def hash (x : Node p π) : Code p π Digest := ask (.hash x)
def signOn (i : Party p) (u : Use) (x : Node p π) : Code p π (Option π.sig.Sig) := do use (.sign i (enc (u, ← hash x)))
/-- A signature of member `i` under its key in the record. -/
def checked (c : Record p π) (i : Party p) (u : Use) (d : Digest) (s : Option π.sig.Sig) : Code p π Prop := s.elim (pure False) fun s =>
  if i ∈ p.C then pure (∃ k ∈ c.vk i, π.checks k (enc (u, d)) s) else use (.verify i (enc (u, d)) s)
def signedBy (c : Record p π) (i : Party p) (u : Use) (x : Node p π) (s : Option π.sig.Sig) : Code p π Prop := do checked enc c i u (← hash x) s
def Proc.num (x : Proc p π) (l : Party p) : ℕ := Typed.num x.duty.who.com l
def tagsOn (x : Proc p π) (sid y : Digest) : Code p π (Tags p) :=
  each p.N fun l => (x.keys l).elim (pure none) fun k => do
    some <$> ask (.tag (← ask (.tagKey k sid (x.num l) (x.num x.party))) sid (x.num l) (x.num x.party) y)
def valid (x : Proc p π) (b : Batch p π) (y : Party p → Digest) (τ : Proofs p π) : Code p π (Finset (Party p)) :=
  (fun v => univ.filter fun i => (b.M i).isSome ∧ v i) <$> each p.N fun i => if (b.M i).isNone then pure False else match τ i with
    | some (.inl a) => do
      (fun (t : Key) => a = t) <$> ask (.tag (← ask (.tagKey (x.out i) b.sid (x.num x.party) (x.num i))) b.sid (x.num x.party) (x.num i) (y i))
    | some (.inr s) => checked enc x.duty.who i .statement (y i) (some s)
    | none => pure False
/-- The member with the lower number adds the pad of a pair. -/
def part (x : Proc p π) (sid group : Digest) (G : Finset (Party p)) (b : ℕ) (a : List Fq) : Code p π (List Fq) :=
  let j := x.num x.party
  (G.erase x.party).toList.foldlM (fun a l => do
    let i := x.num l
    let k : Key := (← ask (.half (x.out l) sid j i)) + (← ask (.half ((x.keys l).getD 0) sid i j))
    let y : Long ← ask (.pad k sid (min i j) (max i j) group b)
    pure (a.mapIdx fun c v => if j < i then v + nth y c else v - nth y c)) (a.map (x.duty.who.com.weight G x.party * ·))
def masked (spare : Bool) (c : π.kem.CT × Key) (sid : Digest) (i l : ℕ) (κ : Digest) (k : Key) : Code p π Key :=
  (fun (m : Key) => k + m) <$> ask (.mask spare c.2 c.1 sid i l κ)
def gamma (sid : Digest) (i : ℕ) (d : List Digest) : Code p π (Ext Fq) := do ask (.coin (← hash (.gamma sid i d)))

def linkAt (c : Committee p) (i : Party p) (gift : Bool) (b : Slot π) : Code p π (Option (π.kem.CT × Key)) :=
  (seatOf π c i).elim (pure none) fun k => use (.link (tag k gift) b)
/-- The one encapsulation from slot `a` of party `i`, drawn for the purpose `u` of the committee `c`, to the key `ek`. -/
def linkTo (σ : Drawn p π) (a : Slot π) (i : Party p) (u : Digest) (c : Committee p) (ek : π.kem.EK) : Code p π (Option (π.kem.CT × Key)) :=
  match σ.slot fun x => x.2.2.2 = ek ∧ x.2.1 = u, σ.slot fun x => x.2.2.2 = ek ∧ x.2.2.1 = some u with
  | some b, _ => linkAt c i false b
  | none, some b => linkAt c i true b
  | none, none => use (.wrap a ek)
/-- The digests of a record's purpose and of the record. -/
def named (c : Record p π) : Code p π (Digest × Digest) := do
  let u ← hash (.purpose c.label c.origin c.parent c.f c.T c.ids)
  (u, ·) <$> hash (.record u c.links)
/-- Bounds, distinct keys, and the signature of each member on its key with the purpose. -/
def sound (u : Digest) (c : Record p π) (links : Sigs p π) : Code p π Prop :=
  (fun ok => c.com.Ok ∧ 1 ≤ c.com.f ∧ Set.InjOn c.keys c.com.members ∧ (everyone c.com).map c.keys = c.links ∧
      (everyone c.com).map c.vk = c.ids.map some ∧ ∀ l ∈ c.com.members, ok l) <$>
    each p.N fun l => if l ∈ c.com.members then signedBy enc c l .link (.link u (c.keys l)) (links l) else pure True
/-- All hellos and all listed objections are signed, and each objection is between two members. -/
def vetted (c : Record p π) (task : Digest) (M : Hellos p π) (sigs : Sigs p π) (objections : Party p → Sigs p π) : Code p π Prop := do
  let a ← each p.N fun i => (M i).elim (pure True) fun m => signedBy enc c i .hello (.hello task (num c.com i) m.1 m.2) (sigs i)
  let b ← each p.N fun l => each p.N fun i => (objections l i).elim (pure True) fun s =>
    (· ∧ l ≠ i ∧ (M l).isSome ∧ (M i).isSome) <$> signedBy enc c l .objection (.objection (c.keys l) (c.vk i)) (some s)
  pure ((∀ i, a i) ∧ ∀ l i, b l i)
def deal (σ : Drawn p π) (x : Proc p π) (M : Hellos p π) (sigs : Sigs p π) (objections : Party p → Sigs p π) :
    Code p π (Sent p π × Proc p π) := do
  let j := x.party; let c := x.duty.who; let r := x.duty.rows M; let o : Finset (Party p × Party p) := {y | (objections y.1 y.2).isSome}
  if ¬ (x.batch = none ∧ M j = some (x.nonce, x.spare.1) ∧ (∀ i, (M i).isSome → i ∈ c.com.members) ∧
    (← vetted enc c x.duty.task M sigs objections)) then return ({}, x)
  let sid ← hash (.list x.duty.task (hellos c.com M) (pairs c.com o))
  let (k, coins) ← sample (unif ((Party p → Key) × (Party p → Key)))
  let links ← each p.N fun l => match M l, objections l j with
    | some m, some _ => pure (some (π.wrap m.2 (coins l)))
    | some _, none => linkTo σ x.slot j x.duty.purpose c.com (c.keys l)
    | none, _ => pure none
  if ¬ (c.com.T ≤ #{i | (M i).isSome} ∧ #{i | (M i).isSome} ≤ c.com.T + c.com.f ∧ ∀ l, (M l).isSome → (links l).isSome) then return ({}, x)
  let κ ← each p.N fun l => if (M l).isSome then ask (.kappa (k l) sid (x.num j) (x.num l)) else pure 0
  let s ← each p.N fun l => if (M l).isSome then spread r <$> ask (.stream (k l) sid (x.num j) (x.num l)) else pure 0
  let q : Rows p (Poly p) := fun t => through c.com (listed M) j (s · t)
  let w ← each p.N fun l => (((M l).filter fun _ => l ≠ j).bind fun _ => links l).elim (pure none) fun e =>
    (fun m => some (⟨e.1, m, κ l, if l ∈ seeded c.com (listed M) j then [] else flat r fun t => c.com.at (q t) l - s l t⟩ : Parcel π)) <$>
      masked (objections l j).isSome e sid (x.num j) (x.num l) (κ l) (k l)
  let d ← (roll c.com (listed M)).mapM fun l => hash (.parcel (w l))
  let h : Head p := ⟨d, values c.com (listed M) j (header r q (← gamma sid (x.num j) d)).sigma⟩
  let s ← signOn enc j .header (.head sid (x.num j) (h.lines c.com))
  pure ({ head := some (h, w), sigs := fun _ => s },
    { x with batch := some ⟨sid, M, o⟩, out := k, coins, own := some (h, w), mine := fun t => c.com.at (q t) j })
def unmask (x : Proc p π) (b : Batch p π) (i : Party p) (w : Parcel π) (a : Option (π.kem.CT × Key)) : Code p π (Option Key) := do
  let (ct, c) : π.kem.CT × Key := if i ∈ x.objected then a.getD (w.ct, w.c) else (w.ct, w.c)
  let spare : Bool := (x.party, i) ∈ b.objections ∨ (i ∈ x.objected ∧ a.isSome)
  let K ← if spare then pure (π.opens x.spare.2 ct) else use (.decaps x.slot ct)
  let k : Key := c - (← ask (.mask spare K ct b.sid (x.num i) (x.num x.party) w.kappa))
  pure (if (← ask (.kappa k b.sid (x.num i) (x.num x.party))) = w.kappa then some k else none)
def signed (c : Record p π) (sid : Digest) (h : Party p → Option (Head p)) (s : Sigs p π) : Code p π Prop :=
  (fun v => ∀ i, v i) <$> each p.N fun i => (h i).elim (pure True) fun k => signedBy enc c i .header (.head sid (num c.com i) (k.lines c.com)) (s i)
/-- The public part of the test: the form and the digest of each parcel, and the challenges. -/
def opened (c : Committee p) (j : Party p) (r : ℕ) (b : Batch p π) (D : Finset (Party p)) (h : Party p → Option (Head p)) (w : Party p → Option (Parcel π)) :
    Code p π (Prop × (Party p → Ext Fq)) := do
  let M := listed b.M
  let d ← each p.N fun i => hash (.parcel (w i))
  let γ ← each p.N fun i => if c.Ok ∧ i ∈ c.members then (h i).elim (pure 0) fun k => gamma b.sid (num c i) k.digests else pure 0
  pure (j ∈ D ∧ c.T ≤ #D ∧ w j = none ∧ ∀ i, (h i).elim (i ∉ D ∧ w i = none) fun k => i ∈ D ∧ (M i).isSome ∧ (∀ e, c.f < e.val → k.sums e = 0) ∧ k.digests.length = (roll c M).length ∧
    (i = j ∨ ∃ a ∈ w i, a.item.length = (if j ∈ seeded c M i then 0 else r + 16) ∧ k.digests[(roll c M).idxOf j]? = some (d i)), γ)
def test (x : Proc p π) (b : Batch p π) (D : Finset (Party p)) (h : Party p → Option (Head p))
    (w : Party p → Option (Parcel π)) (s : Sigs p π) (answers : Party p → Option (π.kem.CT × Key)) : Code p π (Sent p π × Proc p π) := do
  let j := x.party; let c := x.duty.who; let r := x.duty.rows b.M
  if ¬ (← signed enc c b.sid h s) then return ({}, x)
  let (ok, γ) ← opened c.com j r b D h w
  if ¬ (ok ∧ h j = x.own.map (·.1)) then return ({}, { x with halted := true })
  let keys ← each p.N fun i => (w i).elim (pure none) fun a => unmask x b i a (answers i)
  let late : Finset (Party p) := {i | keys i = none ∧ (w i).isSome ∧ (j, i) ∉ b.objections ∧ ¬ (i ∈ x.objected ∧ (answers i).isSome)}
  if late.Nonempty then
    let σ ← each p.N fun i => if i ∈ late then signOn enc j .objection (.objection (c.keys j) (c.vk i)) else pure none
    return ({ sigs := σ }, { x with objected := x.objected ∪ late })
  let points ← each p.N fun i => match keys i, w i with
    | some k, some a => (fun v => spread r v + embed r a.item) <$> ask (.stream k b.sid (x.num i) (x.num j))
    | _, _ => pure (if i = j then x.mine else 0)
  if ∀ i ∈ D, ((keys i).isSome ∨ i = j) ∧ ∀ k ∈ h i,
      ∑ e, c.com.point j ^ e.val • coefficients c.com (listed b.M) i k.sums e = total (γ i) (points i) then do
    let m ← match x.duty.job with | .keygen _ => pure none | _ => some <$> hash (.matrix (mat x.duty.key.1 x.duty.key.2.1))
    (fun V => ({}, { x with keys, points, seen := some ⟨D, [], V⟩ })) <$> hash (.first b.sid (numbers c.com D) (lines c.com h m))
  else pure ({}, { x with keys, halted := true })
/-- The statements on a view and on a vector, with the kinds that the code gives them. -/
def vouching (locked : Bool) (sid V : Digest) : Code p π Digest := hash (.statement (if locked then 3 else 1) sid V 0)
def sharing (locked : Bool) (shown : ℕ) (sid V : Digest) (v : List Fq) : Code p π Digest := do
  hash (.statement (if locked then 3 + shown else 2) sid V (← hash (.body v)))
/-- The caller has approved the message, or `T` members have signed their approval, which names the record and the key. -/
def allowed (c : Record p π) (approved : Option Digest) (key : Digest × Digest) (m : Bytes) : Option (Sigs p π) → Code p π Prop
  | none => (fun d => approved = some d) <$> hash (.message m)
  | some σ => do
    let d ← hash (.approval key m)
    (fun v => c.com.T ≤ #{i ∈ c.com.members | v i}) <$> each p.N fun i => checked enc c i .approval d (σ i)

/-- The encapsulations of a giver to all newcomers. -/
def reach (σ : Drawn p π) (x : Proc p π) : Code p π (Option (Party p → Option (π.kem.CT × Key))) :=
  let c := x.duty.next
  (fun links => if ∃ j ∈ c.com.members, links j = none then none else some links) <$>
    each p.N fun j => if j ∈ c.com.members then linkTo σ x.slot x.party x.duty.purpose x.duty.who.com (c.keys j) else pure none
/-- The digests of a giver's parcels, with its signature. -/
def signGifts (i : Party p) (d : Duty p π) (sid V : Digest) (parcels : Party p → Option (Gift π)) : Code p π (Sent p π) := do
  let digests ← (everyone d.next.com).mapM fun j => (parcels j).elim (pure 0) fun w => hash (.gift w)
  let s ← signOn enc i .given (.given d.task sid V digests)
  pure { parcels, digests, sigs := fun _ => s }

def step (n : ℕ) (x : Proc p π) (b : Batch p π) (mv : Move p π) (s : State p π) : Code p π (Sent p π × State p π) :=
  let j := x.party; let sid := b.sid; let d₀ := x.duty; let com := d₀.who.com
  let (c, locked) := place Γ H E x
  let put (y : Proc p π) : State p π := { s with procs := s.procs.set n y }
  let say (y : Proc p π) (z : Digest) : Proc p π := { y with said := z :: y.said }
  match mv with
  | .answer _ l t => match x.own.bind (·.2 l), b.M l with
    | some w, some m => do
      if ¬ (← signedBy enc d₀.who l .objection (.objection (d₀.who.keys l) (d₀.who.vk j)) (some t)) then return ({}, s)
      let e := π.wrap m.2 (x.coins l)
      pure ({ ct := some e.1, keys := [← masked true e sid (x.num j) (x.num l) w.kappa (x.out l)] }, s)
    | _, _ => pure ({}, s)
  | .attest _ y => if y ∈ x.said then (fun σ => ({ sigs := fun _ => σ }, s)) <$> use (.sign j (enc (.statement, y))) else pure ({}, s)
  | .vote _ => do
    let y ← hash (.statement 7 sid 0 0)
    if locked then pure ({}, s) else (fun τ => ({ tags := τ }, put (say { x with halted := true } y))) <$> tagsOn x sid y
  | .disclose _ τ => do
    let y ← hash (.statement 7 sid 0 0)
    let A ← valid enc x b (fun _ => y) τ
    pure (if y ∈ x.said ∧ com.T ≤ #(insert j A) then { keys := List.ofFn x.out ++ List.ofFn x.coins } else {}, s)
  | .test _ D h w t a => if x.halted ∨ x.seen.isSome then pure ({}, s) else (fun y => (y.1, put y.2)) <$> test enc mat x b D h w t a
  | mv => match x.halted, x.seen with
    | false, some V =>
      let shown := opens (x.plan Γ H E b V) V.rest
      let next (y : Proc p π) (e : Event p) : Code p π (Proc p π) :=
        (fun d => { y with seen := some ⟨V.D, V.rest ++ [e], d⟩ }) <$> hash (.next V.V e)
      let go (y : Proc p π) (e : Event p) : Code p π (Sent p π × State p π) := (fun y => ({}, put y)) <$> next y e
      let mark (note : Note) (t : State p π) : State p π :=
        if locked ∧ ¬ ∃ k ∈ s.first, k.job = d₀.job ∧ k.sid = sid ∧ k.V = V.V then { t with first :=
          ⟨d₀.job, sid, V.V, note.length, d₀.root, (d₀.job matches .reshare ..) ∧ d₀.fit ∧ ¬ d₀.next.com.Fit⟩ :: s.first } else t
      match mv with
      | .parts _ g => do
        let d ← (List.range #V.D).mapM fun k => (g k).elim (pure 0) fun G => hash (.group V.V (numbers com G))
        let .sum v _ := c | pure ({}, s)
        if ¬ (v.length ≤ 2 ^ 24 ∧ ∀ i < #V.D, ∀ G ∈ g i, G ⊆ V.D ∧ #G = 2 * com.f + 1) then return ({}, s)
        let o ← (List.range #V.D).mapM fun k =>
          let a := (v.take (start v.length #V.D (k + 1))).drop (start v.length #V.D k)
          match g k with | some G => if j ∈ G then part x sid (d.getD k 0) G k a else pure (a.map fun _ => 0) | none => pure (a.map fun _ => 0)
        pure ({ values := o.flatten }, s)
      | .sums _ o => match c with | .sum v _ => if o.length = v.length then go x (.sums o) else pure ({}, s) | _ => pure ({}, s)
      | .coin _ => match c with | .coin _ => do go x (.coin (← ask (.coin V.V))) | _ => pure ({}, s)
      | .vouch _ => do
        let y ← vouching locked sid V.V
        match c with | .echo _ => (fun τ => ({ tags := τ }, put (say x y))) <$> tagsOn x sid y | _ => pure ({}, s)
      | .pass _ τ => do
        let y ← vouching locked sid V.V
        let .echo _ := c | pure ({}, s)
        if y ∈ x.said ∧ com.T ≤ #(insert j (← valid enc x b (fun _ => y) τ)) then go x .echoed else pure ({}, s)
      | .message _ m σ => do
        let ok ← allowed enc d₀.who x.approved (d₀.committee, d₀.key.2.2) m σ
        match c with | .ask _ => if ok then go { x with approved := σ.bind fun _ => x.approved } (.message m) else pure ({}, s) | _ => pure ({}, s)
      | .release _ => do
        let v := match c, d₀.job with | .tell .., .reshare .. => [] | .show v .., _ | .tell v _, _ => v | _, _ => []
        let y ← sharing locked shown sid V.V v
        match c, d₀.job with
        | .show _ note _, _ => pure ({ values := v, tags := ← tagsOn x sid y }, mark note (put (say x y)))
        | .tell u _, .reshare .. => do
          let some links ← reach s.seeds x | pure ({}, s)
          let parcels : Party p → Option (Gift π) ← each p.N fun l => (links l).elim (pure none) fun e =>
            (fun (w : Long) => some (e.1, fun k => (slice u l).getD k 0 + nth w k)) <$> ask (.give e.2 e.1 sid V.V (x.num j) (num d₀.next.com l))
          let x' ← next (say x y) .told
          pure (← signGifts enc j d₀ sid V.V parcels, mark [] (put x'))
        | .tell .., _ => pure ({ values := v }, mark [] (put (← next (say x y) .told)))
        | _, _ => pure ({}, s)
      | .take _ P τ => do
        let y ← each p.N fun i => sharing locked shown sid V.V (P.map (com.at · i))
        let .show v _ k := c | pure ({}, s)
        let A ← valid enc x b y τ
        let o := P.map (· 0)
        if ¬ (P.length = v.length ∧ (∀ c ∈ P, com.cut c = c) ∧ y j ∈ x.said ∧ 2 * com.f + 1 ≤ #(insert j A)) then return ({}, s)
        let x' ← next x (.shown o)
        let .store rho t s1 := k o | pure ({}, put x')
        let name ← hash (.name sid (x'.seen.elim V.V (·.V)) (← hash (.key rho t)))
        pure ({}, { put x' with disk := s.disk ++ [(⟨j, name, rho, t, d₀.who, d₀.purpose, d₀.committee, name, com.Fit⟩, s1)] })
      | _ => pure ({}, s)
    | _, _ => pure ({}, s)
def Move.proc : Move p π → ℕ
  | .deal n .. | .test n .. | .answer n .. | .parts n _ | .sums n _ | .coin n | .vouch n | .pass n _ | .release n | .take n ..
  | .message n .. | .vote n | .disclose n _ | .attest n _ | .approve n _ | .status n => n
  | _ => 0
/-- The purpose of a new link key. -/
def purposeOf (label : Bytes) (origin : Digest) (old : Option (Digest × List π.kem.EK)) (f T : ℕ) (ids : List π.sig.PK) : Code p π Digest := do
  hash (.purpose label origin (← old.elim (pure 0) fun x => hash (.record x.1 x.2)) f T ids)
/-- The public checks at the start of a process, and its task. -/
def enlist (σ : Drawn p π) (disk : List (Held p π)) (i : Party p) (job : Job) (c : Record p π) (links : Sigs p π) :
    Code p π (Option (Duty p π × Slot π)) := do
  let held (name : Digest) (next : Option Digest) : Code p π (Option (Duty p π)) := (find disk i name).elim (pure none) fun k => do
    let d ← hash (.key k.rho k.t)
    let task ← hash (.task job k.committee (some d) next)
    pure (some ⟨job, task, k.record, k.purpose, k.committee, c, (k.rho, k.t, d), k.root, k.fit⟩)
  let d : Option (Duty p π) ← match job with
    | .sign name .. => held name none
    | .keygen _ => do
      let (u, a) ← named c
      if c.origin = 0 ∧ c.parent = 0 ∧ (← sound enc u c links) then
        (fun task => some ⟨job, task, c, u, a, c, (0, 0, 0), 0, c.com.Fit⟩) <$> hash (.task job a none none) else pure none
    | .reshare name _ => do
      let (u, a) ← named c
      if c.origin = name ∧ (∃ k ∈ find disk i name, c.parent = k.committee) ∧ (← sound enc u c links) then held name (some a) else pure none
  pure (d.bind fun d => if d.who.com.Ok ∧ i ∈ d.who.com.members then
    (σ.slot fun x => x.1 = i ∧ x.2.1 = d.purpose ∧ x.2.2.2 = d.who.keys i).map (d, ·) else none)
/-- What a newcomer finds in public: its slot, the task, the new name, and the gifts whose digest and signature hold. -/
structure Arrival (p : Setup) (π : Primitives) where
  (slot : Slot π) (task : Digest) (held : Held p π) (gifts : Party p → Option (List Digest × Gift π))
def welcome (σ : Drawn p π) (disk : List (Held p π)) (j : Party p) (who : Record p π) (key : Rho × Vec 6 Fq) (c : Record p π)
    (links : Sigs p π) (sid V : Digest) (gifts : Gifts p π) (n : Unread) : Code p π (Option (Arrival p π)) := do
  let (_, old) ← named who
  let (u, a) ← named c
  let some b := σ.slot fun x => x.1 = j ∧ x.2.1 = u ∧ x.2.2.2 = c.keys j | pure none
  if ¬ (c.parent = old ∧ j ∈ c.com.members ∧ who.com.Ok ∧ who.com.Fit ∧ (← sound enc u c links)) then return none
  let d ← hash (.key key.1 key.2)
  let task ← hash (.task (.reshare c.origin n) old (some d) (some a))
  let good ← each p.N fun i => (gifts i).elim (pure none) fun g => do
    let e ← hash (.gift g.2.2)
    let ok ← signedBy enc who i .given (.given task sid V g.1) (some g.2.1)
    pure (if i ∈ who.com.members ∧ ok ∧ g.1[(everyone c.com).idxOf j]? = some e then some (g.1, g.2.2) else none)
  let name ← hash (.name sid V d)
  let k := disk.find? fun h => h.name = c.origin ∧ (h.rho, h.t) = key
  pure (some ⟨b, task, ⟨j, name, key.1, key.2, c, u, a, k.elim c.origin (·.root), k.elim True (·.fit) ∧ c.com.Fit⟩, good⟩)
def receipt (k : Held p π) : Code p π (Sent p π) :=
  (fun σ => { sigs := fun _ => σ, stored := true }) <$> signOn enc k.party .stored (.receipt k.name k.committee)
variable [Inhabited π.kem.EK] (pub : Public p.N π)
def drive (mv : Move p π) (s : State p π) : Code p π (Sent p π × State p π) :=
  match mv, s.procs[mv.proc]? with
  | .draw i label origin old f T ids, _ => do
    let u ← purposeOf label origin old f T ids
    if h : (i ∉ p.C ∧ i ∈ (seats pub f T ids).members) ∧ (∀ x ∈ s.seeds, ¬ (x.1 = i ∧ x.2.1 = u)) ∧ s.seeds.length < π.slots then do
      let ek ← use (.key ⟨s.seeds.length, h.2.2⟩)
      let σ ← signOn enc i .link (.link u ek)
      pure ({ ek := some ek, sigs := fun _ => σ }, { s with seeds := s.seeds ++ [(i, u, old.map (·.1), ek)] })
    else pure ({}, s)
  | .certify i d, _ => (fun σ => ({ sigs := fun _ => σ }, s)) <$> use (.sign i (enc (.certificate, d)))
  | .endorse i a key m, _ => if i ∈ p.C then pure ({}, s) else do
      let σ ← signOn enc i .approval (.approval (a, ← hash (.key key.1 key.2)) m)
      pure ({ sigs := fun _ => σ }, { s with approved := (i, a, key, m) :: s.approved })
  | .start i job c links, _ => do
    let some (d, b) ← enlist enc s.seeds (s.disk.map (·.1)) i job (c.seated pub) links | pure ({}, s)
    if ¬ s.procs.length < p.procs then return ({}, s)
    let s1 := match job with | .keygen _ => 0 | .sign name .. | .reshare name _ => ((s.stored i name).map (·.2)).getD 0
    let e ← closed π.kem.keygen
    let v : Digest ← ask (.nonce s.procs.length i d.task e.1)
    let σ ← signOn enc i .hello (.hello d.task (num d.who.com i) v e.1)
    pure ({ hello := some (v, e.1), sigs := fun _ => σ }, { s with procs := s.procs ++
      [⟨i, d, b, s1, v, e, none, 0, 0, none, 0, ∅, fun _ => none, 0, none, false, [], none⟩] })
  | .receive j who key c links sid V gifts n, _ => do
    let who := who.seated pub; let c := c.seated pub
    let some a ← welcome enc s.seeds (s.disk.map (·.1)) j who key c links sid V gifts n | pure ({}, s)
    let got ← each p.N fun i => (a.gifts i).elim (pure none) fun g => do
      let y : Long ← ask (.give (← use (.decaps a.slot g.2.1)) g.2.1 sid V (num who.com i) (num c.com j))
      pure (some (List.ofFn fun k => g.2.2 k - nth y k))
    let some v := pick who.com {i | (got i).isSome} fun i => (got i).getD [] | pure ({}, s)
    (·, { s with disk := s.disk ++ [(a.held, v)] }) <$> receipt enc a.held
  | .status _, some x => pure ({
      seen := x.seen.map fun V => (V.rest, V.V), halted := x.halted
      names := (s.disk.filter (·.1.party = x.party)).map fun k => (k.1.name, k.1.rho, k.1.t) }, s)
  | .approve n m, some x => match x.duty.job with
    | .sign .. => (fun d => ({}, { s with
        procs := s.procs.set n { x with approved := some d }
        approved := (x.party, x.duty.committee, (x.duty.key.1, x.duty.key.2.1), m) :: s.approved })) <$> hash (.message m)
    | _ => pure ({}, s)
  | .deal n M a o, some x => (fun y => (y.1, { s with procs := s.procs.set n y.2 })) <$> deal enc s.seeds x M a o
  | mv, some x => x.batch.elim (pure ({}, s)) fun b => step enc mat Γ H E mv.proc x b mv s
  | _, none => pure ({}, s)
def answer : (x : In p π ⊕ Move p π) → State p π → Code p π (Two In.Out (fun _ => Sent p π) x × State p π)
  | .inl (.nonce ..), s => pure (0, s)
  | .inl x, s => (·, s) <$> ask x
  | .inr mv, s => drive enc mat Γ H E pub mv s

/-! ## The game -/
def State.born (s : State p π) : List Digest :=
  (s.first.reverse.filterMap fun x => match x.job with | .keygen _ => some x.sid | _ => none).eraseDups
/-- Enough members of one fit committee in the tree approved the message for their record and the key. Corrupt members count. -/
def State.Excused (s : State p π) (root : Digest) (m : Bytes) : Prop := ∃ k ∈ s.disk, k.1.root = root ∧ k.1.fit ∧
  k.1.record.com.T ≤ #(p.C ∩ k.1.record.com.members) + #{j ∈ k.1.record.com.members | (j, k.1.committee, (k.1.rho, k.1.t), m) ∈ s.approved}
def served (𝒜 : Adversary p π) (keys : Public p.N π) : Code p π ((Digest × Bytes × Sig) × State p π) :=
  (𝒜 keys).serve (answer enc mat Γ H E keys) ⟨[], [], [], [], []⟩
/-- It wins with a valid signature under a key that an honest party holds under a fit name, if no shares of the key went from a fit
committee to an unfit one, on a message with no excuse, within the caps on key generations and attempts. -/
def client (NG N : ℕ) (𝒜 : Adversary p π) : Client p.N π := fun keys => do
  let ((name, m, σ), s) ← aside In.law (served enc mat Γ H E 𝒜 keys)
  let some (k, _) := s.disk.find? (·.1.name = name) | pure False
  pure ((← closed (accepts (fun x => (pure (H x) : Prog Empty Keyed.Nil Out)) 55 (.of (k.rho, E k.rho) k.t) m σ)) ∧ k.fit ∧
    (∀ x ∈ s.first, x.root = k.root → ¬ x.breaks) ∧ ¬ s.Excused k.root m ∧ s.born.length ≤ NG ∧ (s.first.map (·.count)).sum ≤ N)
end Typed
end Gyre.Records
