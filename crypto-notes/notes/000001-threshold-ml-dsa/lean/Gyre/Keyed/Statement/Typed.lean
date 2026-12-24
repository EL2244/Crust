import Gyre.Keyed.Statement.Real
/-! # Gyre's party with typed inputs

The steps of the party of `Gyre.Party`, where each input of cSHAKE256 and each message is a typed value, and one move is one step.
The digests of tasks, lists, parcels, headers, views, statements, groups, names, messages and signed texts are outputs of the random oracle.

In some ways this party allows more than the code does. The name of the record, the purpose of link keys and the digest of a certificate are free
inputs, and `certify` signs any digest in any state, so no claim here says that a certificate shows a true key. A false digest or length of a parcel, a header
in the member's own place that it did not make,
or a set of dealers of a wrong form halts the process, where the code refuses the message and goes on. A party may store many keys
under the record, where the code stores one. In key generation it allows less: a task holds no counts of attempts, where the code hashes two counts into each
task and takes any values of them there. A round of parts has at most `2 ^ 24` values, and only a party that stores the key signs an approval (`endorse`),
where the code needs no share for one.

What stays ideal: seeds are fresh draws, and a nonce is a value of a private random function. There is one record, the identity keys of
honest parties in it are true, and each party signs one link key. Many records are out of scope. -/
noncomputable section
namespace Gyre.Keyed
open Common Gyre.Circuit Gyre.Engine Classical Finset
open scoped BigOperators

/-- The same KEM beside a signature scheme that checks nothing. On the ideal service the log alone decides for an honest signer, and a corrupt signer passes once it has enrolled. -/
def Primitives.bare (π : Primitives) : Primitives :=
  { π with sig := ⟨Unit, Unit, Unit, pure ((), ()), fun _ _ => pure (some ()), fun _ _ _ => pure True⟩
           checks := fun _ _ _ => True, verify_eq := fun _ _ _ => rfl }
namespace Typed
variable {p : Setup} {π : Primitives}
/-- A ciphertext, the masked key, its name and the item. A member whose points are its stream alone gets no item. -/
structure Parcel (π : Primitives) where (ct : π.kem.CT) (c : Key) (kappa : Digest) (item : List Fq)
/-- One digest for each listed member in rising order, and the values of `Σ` at the members whose points are their streams alone. -/
structure Head (p : Setup) where (digests : List Digest) (sums : Fin (p.f + 1) → Ext Fq)
inductive Job | keygen | sign (name : Digest) (w B : ℕ)
abbrev Hellos (p : Setup) (π : Primitives) := Party p → Option (Digest × π.kem.EK)
/-- The inputs of `Hash` and of the chain of views. A pair `(l, i)` is an objection of `l` to `i`. -/
inductive Node (p : Setup) (π : Primitives)
  | link (purpose : Bytes) (ek : π.kem.EK) | key (rho : Rho) (t : Vec 6 Fq) | name (sid V key : Digest)
  | task (job : Job) (record : Digest) (key : Option Digest) | matrix (v : List Fq)
  | objection (ek : π.kem.EK) (vk : π.sig.PK) | hello (task : Digest) (i : Party p) (nonce : Digest) (ek : π.kem.EK)
  | list (task : Digest) (M : Hellos p π) (objections : Finset (Party p × Party p))
  | head (sid : Digest) (i : Party p) (h : Head p) | gamma (sid : Digest) (i : Party p) (d : List Digest)
  | parcel (w : Option (Parcel π)) | statement (kind : ℕ) (sid V body : Digest) | group (V : Digest) (G : Finset (Party p))
  | body (v : List Fq) | message (m : Bytes) | approval (names : Digest × Digest) (m : Bytes)
  | first (sid : Digest) (D : Finset (Party p)) (h : Party p → Option (Head p)) (matrix : Option Digest) | next (V : Digest) (e : Event p)
/-- The contexts of signatures. -/
inductive Use | link | hello | header | objection | statement | approval | certificate
/-- The inputs of the oracle. The adversary cannot read `nonce`. -/
inductive In (p : Setup) (π : Primitives)
  | mask (spare : Bool) (K : Key) (ct : π.kem.CT) (sid : Digest) (i l : Party p) (κ : Digest)
  | kappa (k : Key) (sid : Digest) (i l : Party p) | stream (k : Key) (sid : Digest) (i l : Party p)
  | half (k : Key) (sid : Digest) (i l : Party p) | tagKey (k : Key) (sid : Digest) (i l : Party p)
  | tag (k : Key) (sid : Digest) (i l : Party p) (y : Digest) | pad (k : Key) (sid : Digest) (i l : Party p) (group : Digest) (b : ℕ)
  | coin (d : Digest) | hash (x : Node p π) | nonce (n : ℕ) (i : Party p) (task : Digest) (ek : π.kem.EK)
abbrev In.Out : In p π → Type
  | .mask .. | .half .. | .tagKey .. | .tag .. => Key | .kappa .. | .hash _ | .nonce .. => Digest | .stream .. | .pad .. => Long
  | .coin _ => Ext Fq
def In.law : (x : In p π) → PMF x.Out
  | .mask .. | .half .. | .tagKey .. | .tag .. => unif Key | .kappa .. | .hash _ | .nonce .. => unif Digest
  | .stream .. | .pad .. => unif Long | .coin _ => unif (Ext Fq)

/-- The keys of all parties, the purpose of their link keys with its signatures, and the name of the record. -/
structure Record (p : Setup) (π : Primitives) where (keys : Public p.N π) (purpose : Bytes) (sigs : Sigs p π) (name : Digest)
inductive Move (p : Setup) (π : Primitives)
  | link (i : Party p) (purpose : Bytes) | record (c : Record p π) | start (i : Party p) (job : Job)
  | deal (n : ℕ) (M : Hellos p π) (hellos : Sigs p π) (objections : Party p → Sigs p π)
  | test (n : ℕ) (D : Finset (Party p)) (h : Party p → Option (Head p)) (w : Party p → Option (Parcel π)) (s : Sigs p π)
      (answers : Party p → Option (π.kem.CT × Key))
  | answer (n : ℕ) (l : Party p) (s : π.sig.Sig)
  | parts (n : ℕ) (groups : ℕ → Option (Finset (Party p))) | sums (n : ℕ) (o : List Fq) | coin (n : ℕ)
  | vouch (n : ℕ) | pass (n : ℕ) (τ : Proofs p π) | release (n : ℕ) | take (n : ℕ) (P : List (Poly p)) (τ : Proofs p π)
  | message (n : ℕ) (m : Bytes) (approvals : Option (Sigs p π)) | vote (n : ℕ) | disclose (n : ℕ) (τ : Proofs p π)
  | attest (n : ℕ) (y : Digest) | approve (n : ℕ) (m : Bytes) | endorse (i : Party p) (name : Digest) (m : Bytes)
  | certify (i : Party p) (d : Digest) | status (n : ℕ)
/-- A status shows the events so far, the view, and the names with keys that the party stores. -/
structure Sent (p : Setup) (π : Primitives) where
  (values : List Fq := []) (keys : List Key := []) (tags : Tags p := fun _ => none) (sigs : Sigs p π := fun _ => none)
  (head : Option (Head p × (Party p → Option (Parcel π))) := none) (hello : Option (Digest × π.kem.EK) := none)
  (ct : Option π.kem.CT := none) (seen : Option (View p × Digest) := none) (halted : Bool := false)
  (names : List (Digest × Rho × Vec 6 Fq) := [])
abbrev Adversary (p : Setup) (π : Primitives) :=
  Public p.N π → Prog (In p π ⊕ Move p π) (Two In.Out fun _ => Sent p π) (Digest × Bytes × Sig)

structure Batch (p : Setup) (π : Primitives) where (sid : Digest) (M : Hellos p π) (objections : Finset (Party p × Party p))
structure Seen (p : Setup) where (D : Finset (Party p)) (rest : View p) (V : Digest)
/-- `key` is the key of a signing task with its name. `said` lists the statements that the process has made. -/
structure Proc (p : Setup) (π : Primitives) where
  (party : Party p) (job : Job) (task : Digest) (key : Rho × Vec 6 Fq × Digest) (s1 : Vec 5 Fq) (nonce : Digest)
  (spare : π.kem.EK × π.kem.DK) (batch : Option (Batch p π)) (out coins : Party p → Key) (own : Option (Head p × (Party p → Option (Parcel π))))
  (mine : Rows p Fq) (objected : Finset (Party p)) (keys : Party p → Option Key) (points : Party p → Rows p Fq)
  (seen : Option (Seen p)) (halted : Bool) (said : List Digest) (approved : Option Digest)
structure Share (p : Setup) where (party : Party p) (name : Digest) (rho : Rho) (t : Vec 6 Fq) (s1 : Vec 5 Fq)
/-- `forged` is set if a record with a false link key of an honest party passes. -/
structure State (p : Setup) (π : Primitives) where
  (linked : Finset (Party p)) (record : Option (Record p π)) (procs : List (Proc p π)) (disk : List (Share p))
  (first : List (Job × Digest × Digest × ℕ)) (approved : List (Party p × (Rho × Vec 6 Fq) × Bytes)) (forged : Bool)
def State.stored (s : State p π) (i : Party p) (name : Digest) : Option (Share p) := s.disk.find? fun x => x.party = i ∧ x.name = name
def listed (M : Hellos p π) : Members p := fun i => (M i).map fun _ => 0
def roll (M : Members p) : List (Party p) := (List.finRange p.N).filter fun i => (M i).isSome
def Job.task (rho : Rho) (t : Vec 6 Fq) : Job → Task p | .keygen => .keygen | .sign _ w B => .sign ⟨fun _ => none, [], rho, t⟩ w B
def rows (job : Job) (M : Hellos p π) : ℕ := rowsOf (job.task 0 0, listed M)
/-- A vector of `r` rows and 16 mask values, as a list and among the rows of the setup. -/
def flat (r : ℕ) (v : Rows p Fq) : List Fq := (List.range r).map (nth v) ++ (List.range 16).map fun k => nth v (p.rows + k)
def embed (r : ℕ) (v : List Fq) : Rows p Fq := fun t =>
  if t.val < r then v.getD t 0 else if p.rows ≤ t.val then v.getD (r + (t.val - p.rows)) 0 else 0
/-- The members whose points from dealer `i` are their streams alone, in rising order, and `Σ` by its coefficients and by its values at them. -/
def readers (M : Members p) (i : Party p) : List (Party p) := (roll M).filter (· ∈ seeded M i)
def values (M : Members p) (i : Party p) (σ : Fin (p.f + 1) → Ext Fq) (k : Fin (p.f + 1)) : Ext Fq :=
  ∑ e, point ((readers M i).getD k i) ^ e.val • σ e
def coefficients (M : Members p) (i : Party p) (v : Fin (p.f + 1) → Ext Fq) : Fin (p.f + 1) → Ext Fq := epsilon fun σ => values M i σ = v
/-- The number of openings after the lock, of key generation or of the present set of attempts, as the code counts them, along the events. -/
def opens (c : Plan Fq) (V : View p) : ℕ := (V.foldl (fun (x : (Plan Fq × Bool) × ℕ) e =>
  let y := x.1.1.after e; let l := x.1.2 || y.2
  ((y.1, l), match y.1 with | .show _ note _ => if l then (if note = [] then x.2 + 1 else 1) else 0 | _ => x.2)) ((c, false), 0)).2

variable (enc : Use × Digest → Bytes) (mat : Rho → Vec 6 Fq → List Fq) (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat)
def Proc.plan (x : Proc p π) (b : Batch p π) (V : Seen p) : Plan Fq :=
  program Γ H E (rows x.job b.M * (#V.D - p.f)) x.s1 (tape V.D x.points) (x.job.task (p := p) x.key.1 x.key.2.1)
def place (x : Proc p π) : Plan Fq × Bool := match x.seen, x.batch with
  | some V, some b => (x.plan Γ H E b V).run V.rest
  | _, _ => (.stop, false)

abbrev Code (p : Setup) (π : Primitives) := Prog (Service p.N π ⊕ In p π) (Two Service.Reply In.Out)
def use (x : Service p.N π) : Code p π x.Reply := call (R := Two Service.Reply In.Out) (.inl x)
def ask (x : In p π) : Code p π x.Out := call (R := Two Service.Reply In.Out) (.inr x)
def hash (x : Node p π) : Code p π Digest := ask (.hash x)
def signOn (i : Party p) (u : Use) (x : Node p π) : Code p π (Option π.sig.Sig) := do use (.sign i (enc (u, ← hash x)))
def checked (i : Party p) (u : Use) (d : Digest) (s : Option π.sig.Sig) : Code p π Prop := s.elim (pure False) fun s => use (.verify i (enc (u, d)) s)
def signedBy (i : Party p) (u : Use) (x : Node p π) (s : Option π.sig.Sig) : Code p π Prop := do checked enc i u (← hash x) s
def tagsOn (x : Proc p π) (sid y : Digest) : Code p π (Tags p) :=
  each p.N fun l => (x.keys l).elim (pure none) fun k => do some <$> ask (.tag (← ask (.tagKey k sid l x.party)) sid l x.party y)
def valid (x : Proc p π) (b : Batch p π) (y : Party p → Digest) (τ : Proofs p π) : Code p π (Finset (Party p)) :=
  (fun v => univ.filter fun i => (b.M i).isSome ∧ v i) <$> each p.N fun i => match τ i with
    | some (.inl a) => do (fun (t : Key) => a = t) <$> ask (.tag (← ask (.tagKey (x.out i) b.sid x.party i)) b.sid x.party i (y i))
    | some (.inr s) => checked enc i .statement (y i) (some s)
    | none => pure False
def part (x : Proc p π) (sid group : Digest) (G : Finset (Party p)) (b : ℕ) (a : List Fq) : Code p π (List Fq) :=
  let j := x.party
  (G.erase j).toList.foldlM (fun a i => do
    let k : Key := (← ask (.half (x.out i) sid j i)) + (← ask (.half ((x.keys i).getD 0) sid i j))
    let y : Long ← ask (.pad k sid (min i j) (max i j) group b)
    pure (a.mapIdx fun c v => if j < i then v + nth y c else v - nth y c)) (a.map (weight G j * ·))
def masked (spare : Bool) (c : π.kem.CT × Key) (sid : Digest) (i l : Party p) (κ : Digest) (k : Key) : Code p π Key :=
  (fun (m : Key) => k + m) <$> ask (.mask spare c.2 c.1 sid i l κ)
def gamma (sid : Digest) (i : Party p) (d : List Digest) : Code p π (Ext Fq) := do ask (.coin (← hash (.gamma sid i d)))

/-- All hellos and all listed objections are signed, and each objection is between two members. -/
def vetted (c : Record p π) (task : Digest) (M : Hellos p π) (hellos : Sigs p π) (objections : Party p → Sigs p π) : Code p π Prop := do
  let a ← each p.N fun i => (M i).elim (pure True) fun m => signedBy enc i .hello (.hello task i m.1 m.2) (hellos i)
  let b ← each p.N fun l => each p.N fun i => (objections l i).elim (pure True) fun s =>
    (· ∧ l ≠ i ∧ (M l).isSome ∧ (M i).isSome) <$> signedBy enc l .objection (.objection (c.keys l).2 (c.keys i).1) (some s)
  pure ((∀ i, a i) ∧ ∀ l i, b l i)
def deal (c : Record p π) (x : Proc p π) (M : Hellos p π) (hellos : Sigs p π) (objections : Party p → Sigs p π) :
    Code p π (Sent p π × Proc p π) := do
  let j := x.party; let r := rows x.job M; let o : Finset (Party p × Party p) := {y | (objections y.1 y.2).isSome}
  if ¬ (x.batch = none ∧ M j = some (x.nonce, x.spare.1) ∧ (← vetted enc c x.task M hellos objections)) then return ({}, x)
  let sid ← hash (.list x.task M o)
  let (k, coins) ← sample (unif ((Party p → Key) × (Party p → Key)))
  let links ← each p.N fun l => match M l, objections l j with
    | some m, some _ => pure (some (π.wrap m.2 (coins l)))
    | _, _ => use (.link j l)
  if ¬ (p.T ≤ #{i | (M i).isSome} ∧ #{i | (M i).isSome} ≤ p.T + p.f ∧ ∀ l, (M l).isSome → (links l).isSome) then return ({}, x)
  let κ ← each p.N fun l => ask (.kappa (k l) sid j l)
  let s ← each p.N fun l => spread r <$> ask (.stream (k l) sid j l)
  let q : Rows p (Poly p) := fun t => through (listed M) j (s · t)
  let w ← each p.N fun l => (((M l).filter fun _ => l ≠ j).bind fun _ => links l).elim (pure none) fun e =>
    (fun m => some (⟨e.1, m, κ l, if l ∈ seeded (listed M) j then [] else flat r fun t => (q t).at l - s l t⟩ : Parcel π)) <$>
      masked (objections l j).isSome e sid j l (κ l) (k l)
  let d ← (roll (listed M)).mapM fun l => hash (.parcel (w l))
  let h : Head p := ⟨d, values (listed M) j (header r q (← gamma sid j d)).sigma⟩
  let σ ← signOn enc j .header (.head sid j h)
  pure ({ head := some (h, w), sigs := fun _ => σ },
    { x with batch := some ⟨sid, M, o⟩, out := k, coins, own := some (h, w), mine := fun t => (q t).at j })
def unmask (x : Proc p π) (b : Batch p π) (i : Party p) (w : Parcel π) (a : Option (π.kem.CT × Key)) : Code p π (Option Key) := do
  let (ct, c) : π.kem.CT × Key := if i ∈ x.objected then a.getD (w.ct, w.c) else (w.ct, w.c)
  let spare : Bool := (x.party, i) ∈ b.objections ∨ (i ∈ x.objected ∧ a.isSome)
  let K ← if spare then pure (π.opens x.spare.2 ct) else use (.decaps x.party ct)
  let k : Key := c - (← ask (.mask spare K ct b.sid i x.party w.kappa))
  pure (if (← ask (.kappa k b.sid i x.party)) = w.kappa then some k else none)
def signed (sid : Digest) (h : Party p → Option (Head p)) (s : Sigs p π) : Code p π Prop :=
  (fun v => ∀ i, v i) <$> each p.N fun i => (h i).elim (pure True) fun k => signedBy enc i .header (.head sid i k) (s i)
/-- The public part of the test: the form and the digest of each parcel, and the challenges. -/
def opened (j : Party p) (r : ℕ) (b : Batch p π) (D : Finset (Party p)) (h : Party p → Option (Head p)) (w : Party p → Option (Parcel π)) :
    Code p π (Prop × (Party p → Ext Fq)) := do
  let M := listed b.M
  let d ← each p.N fun i => hash (.parcel (w i))
  let γ ← each p.N fun i => (h i).elim (pure 0) fun k => gamma b.sid i k.digests
  pure (j ∈ D ∧ p.T ≤ #D ∧ w j = none ∧ ∀ i, (h i).elim (i ∉ D ∧ w i = none) fun k => i ∈ D ∧ (M i).isSome ∧
    (i = j ∨ ∃ a ∈ w i, a.item.length = (if j ∈ seeded M i then 0 else r + 16) ∧ k.digests[(roll M).idxOf j]? = some (d i)), γ)
def test (c : Record p π) (x : Proc p π) (b : Batch p π) (D : Finset (Party p)) (h : Party p → Option (Head p))
    (w : Party p → Option (Parcel π)) (s : Sigs p π) (answers : Party p → Option (π.kem.CT × Key)) : Code p π (Sent p π × Proc p π) := do
  let j := x.party; let r := rows x.job b.M
  if ¬ (← signed enc b.sid h s) then return ({}, x)
  let (ok, γ) ← opened j r b D h w
  if ¬ (ok ∧ h j = x.own.map (·.1)) then return ({}, { x with halted := true })
  let keys ← each p.N fun i => (w i).elim (pure none) fun a => unmask x b i a (answers i)
  let late : Finset (Party p) := {i | keys i = none ∧ (w i).isSome ∧ (j, i) ∉ b.objections ∧ ¬ (i ∈ x.objected ∧ (answers i).isSome)}
  if late.Nonempty then
    let σ ← each p.N fun i => if i ∈ late then signOn enc j .objection (.objection (c.keys j).2 (c.keys i).1) else pure none
    return ({ sigs := σ }, { x with objected := x.objected ∪ late })
  let points ← each p.N fun i => match keys i, w i with
    | some k, some a => (fun v => spread r v + embed r a.item) <$> ask (.stream k b.sid i j)
    | _, _ => pure (if i = j then x.mine else 0)
  if ∀ i ∈ D, ((keys i).isSome ∨ i = j) ∧ ∀ k ∈ h i,
      ∑ e, point j ^ e.val • coefficients (listed b.M) i k.sums e = total (γ i) (points i) then do
    let m ← match x.job with | .keygen => pure none | .sign .. => some <$> hash (.matrix (mat x.key.1 x.key.2.1))
    (fun V => ({}, { x with keys, points, seen := some ⟨D, [], V⟩ })) <$> hash (.first b.sid D h m)
  else pure ({}, { x with keys, halted := true })
/-- The statements on a view and on a vector, with the kinds that the code gives them. -/
def vouching (locked : Bool) (sid V : Digest) : Code p π Digest := hash (.statement (if locked then 3 else 1) sid V 0)
def sharing (locked : Bool) (shown : ℕ) (sid V : Digest) (v : List Fq) : Code p π Digest := do
  hash (.statement (if locked then 3 + shown else 2) sid V (← hash (.body v)))
/-- The caller has approved the message, or `T` parties have signed their approval, which names the record and the key. -/
def allowed (approved : Option Digest) (key : Digest × Digest) (m : Bytes) : Option (Sigs p π) → Code p π Prop
  | none => (fun d => approved = some d) <$> hash (.message m)
  | some σ => do
    let d ← hash (.approval key m)
    (fun v => p.T ≤ #{i | v i}) <$> each p.N fun i => checked enc i .approval d (σ i)

def step (c₀ : Record p π) (n : ℕ) (x : Proc p π) (b : Batch p π) (mv : Move p π) (s : State p π) : Code p π (Sent p π × State p π) :=
  let j := x.party; let sid := b.sid
  let (c, locked) := place Γ H E x
  let put (y : Proc p π) : State p π := { s with procs := s.procs.set n y }
  let say (y : Proc p π) (z : Digest) : Proc p π := { y with said := z :: y.said }
  match mv with
  | .answer _ l t => match x.own.bind (·.2 l), b.M l with
    | some w, some m => do
      if ¬ (← signedBy enc l .objection (.objection (c₀.keys l).2 (c₀.keys j).1) (some t)) then return ({}, s)
      let e := π.wrap m.2 (x.coins l)
      pure ({ ct := some e.1, keys := [← masked true e sid j l w.kappa (x.out l)] }, s)
    | _, _ => pure ({}, s)
  | .attest _ y => if y ∈ x.said then (fun σ => ({ sigs := fun _ => σ }, s)) <$> use (.sign j (enc (.statement, y))) else pure ({}, s)
  | .vote _ => do
    let y ← hash (.statement 7 sid 0 0)
    if locked then pure ({}, s) else (fun τ => ({ tags := τ }, put (say { x with halted := true } y))) <$> tagsOn x sid y
  | .disclose _ τ => do
    let y ← hash (.statement 7 sid 0 0)
    let A ← valid enc x b (fun _ => y) τ
    pure (if y ∈ x.said ∧ p.T ≤ #(insert j A) then { keys := List.ofFn x.out ++ List.ofFn x.coins } else {}, s)
  | .test _ D h w t a => if x.halted ∨ x.seen.isSome then pure ({}, s) else (fun y => (y.1, put y.2)) <$> test enc mat c₀ x b D h w t a
  | mv => match x.halted, x.seen with
    | false, some V =>
      let shown := opens (x.plan Γ H E b V) V.rest
      let next (y : Proc p π) (e : Event p) : Code p π (Proc p π) :=
        (fun d => { y with seen := some ⟨V.D, V.rest ++ [e], d⟩ }) <$> hash (.next V.V e)
      let go (y : Proc p π) (e : Event p) : Code p π (Sent p π × State p π) := (fun y => ({}, put y)) <$> next y e
      let mark (note : Note) (t : State p π) : State p π :=
        if locked ∧ ¬ ∃ k, (x.job, sid, V.V, k) ∈ s.first then { t with first := (x.job, sid, V.V, note.length) :: s.first } else t
      match mv with
      | .parts _ g => do
        let d ← (List.range #V.D).mapM fun k => (g k).elim (pure 0) fun G => hash (.group V.V G)
        let .sum v _ := c | pure ({}, s)
        if ¬ (v.length ≤ 2 ^ 24 ∧ ∀ i < #V.D, ∀ G ∈ g i, G ⊆ V.D ∧ #G = 2 * p.f + 1) then return ({}, s)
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
        if y ∈ x.said ∧ p.T ≤ #(insert j (← valid enc x b (fun _ => y) τ)) then go x .echoed else pure ({}, s)
      | .message _ m σ => do
        let ok ← allowed enc x.approved (c₀.name, x.key.2.2) m σ
        match c with | .ask _ => if ok then go { x with approved := σ.bind fun _ => x.approved } (.message m) else pure ({}, s) | _ => pure ({}, s)
      | .release _ => do
        let v := match c with | .show v .. | .tell v _ => v | _ => []
        let y ← sharing locked shown sid V.V v
        match c with
        | .show _ note _ => pure ({ values := v, tags := ← tagsOn x sid y }, mark note (put (say x y)))
        | .tell .. => pure ({ values := v }, mark [] (put (← next (say x y) .told)))
        | _ => pure ({}, s)
      | .take _ P τ => do
        let y ← each p.N fun i => sharing locked shown sid V.V (P.map (·.at i))
        let .show v _ k := c | pure ({}, s)
        let A ← valid enc x b y τ
        let o := P.map (· 0)
        if ¬ (P.length = v.length ∧ y j ∈ x.said ∧ 2 * p.f + 1 ≤ #(insert j A)) then return ({}, s)
        let x' ← next x (.shown o)
        let .store rho t s1 := k o | pure ({}, put x')
        let name ← hash (.name sid (x'.seen.elim V.V (·.V)) (← hash (.key rho t)))
        pure ({}, { put x' with disk := s.disk ++ [⟨j, name, rho, t, s1⟩] })
      | _ => pure ({}, s)
    | _, _ => pure ({}, s)
def Move.proc : Move p π → ℕ
  | .deal n .. | .test n .. | .answer n .. | .parts n _ | .sums n _ | .coin n | .vouch n | .pass n _ | .release n | .take n ..
  | .message n .. | .vote n | .disclose n _ | .attest n _ | .approve n _ | .status n => n
  | _ => 0
/-- The task of a job, with the name of its key. -/
def naming (c : Record p π) (job : Job) (k : Rho × Vec 6 Fq) : Code p π (Digest × Digest) := match job with
  | .keygen => (·, 0) <$> hash (.task job c.name none)
  | .sign .. => do let d ← hash (.key k.1 k.2); (·, d) <$> hash (.task job c.name (some d))
def linksSigned (c : Record p π) : Code p π (Party p → Prop) := each p.N fun l => signedBy enc l .link (.link c.purpose (c.keys l).2) (c.sigs l)
def drive (keys : Public p.N π) (mv : Move p π) (s : State p π) : Code p π (Sent p π × State p π) :=
  match mv, s.record, s.procs[mv.proc]? with
  | .link i u, _, _ => if i ∉ p.C ∧ i ∉ s.linked then
      (fun σ => ({ sigs := fun _ => σ }, { s with linked := insert i s.linked })) <$> signOn enc i .link (.link u (keys i).2) else pure ({}, s)
  | .record c, none, _ => if ∀ i ∉ p.C, (c.keys i).1 = (keys i).1 then
      (fun _ => ({}, { s with record := some c })) <$> each p.N fun i => use (.enrol i (c.keys i).1 (c.keys i).2) else pure ({}, s)
  | .certify i d, _, _ => (fun σ => ({ sigs := fun _ => σ }, s)) <$> use (.sign i (enc (.certificate, d)))
  | .endorse i name m, _, _ => (s.stored i name).elim (pure ({}, s)) fun k => do
      let σ ← signOn enc i .approval (.approval ((s.record.map (·.name)).getD 0, ← hash (.key k.rho k.t)) m)
      pure ({ sigs := fun _ => σ }, { s with approved := (i, (k.rho, k.t), m) :: s.approved })
  | .start i job, some c, _ => do
    let ok ← linksSigned enc c
    let s := { s with forged := s.forged ∨ ∃ l ∉ p.C, ok l ∧ (c.keys l).2 ≠ (keys l).2 }
    let some k := (match job with | .keygen => some ⟨i, 0, 0, 0, 0⟩ | .sign name .. => s.stored i name : Option (Share p)) | pure ({}, s)
    if ¬ (i ∉ p.C ∧ s.procs.length < p.procs ∧ (∀ l, ok l) ∧ Function.Injective fun l => (c.keys l).1) then return ({}, s)
    let (task, d) ← naming c job (k.rho, k.t)
    let e ← closed π.kem.keygen
    let v : Digest ← ask (.nonce s.procs.length i task e.1)
    let σ ← signOn enc i .hello (.hello task i v e.1)
    pure ({ hello := some (v, e.1), sigs := fun _ => σ }, { s with procs := s.procs ++
      [⟨i, job, task, (k.rho, k.t, d), k.s1, v, e, none, 0, 0, none, 0, ∅, fun _ => none, 0, none, false, [], none⟩] })
  | .status _, _, some x => pure ({
      seen := x.seen.map fun V => (V.rest, V.V), halted := x.halted
      names := (s.disk.filter (·.party = x.party)).map fun k => (k.name, k.rho, k.t) }, s)
  | .approve n m, _, some x => match x.job with
    | .sign .. => (fun d => ({}, { s with
        procs := s.procs.set n { x with approved := some d }
        approved := (x.party, (x.key.1, x.key.2.1), m) :: s.approved })) <$> hash (.message m)
    | .keygen => pure ({}, s)
  | .deal n M a o, some c, some x => (fun y => (y.1, { s with procs := s.procs.set n y.2 })) <$> deal enc c x M a o
  | mv, some c, some x => x.batch.elim (pure ({}, s)) fun b => step enc mat Γ H E c mv.proc x b mv s
  | _, _, _ => pure ({}, s)
def answer (keys : Public p.N π) : (x : In p π ⊕ Move p π) → State p π → Code p π (Two In.Out (fun _ => Sent p π) x × State p π)
  | .inl (.nonce ..), s => pure (0, s)
  | .inl x, s => (·, s) <$> ask x
  | .inr mv, s => drive enc mat Γ H E keys mv s

/-! ## The game -/
def State.born (s : State p π) : List Digest :=
  (s.first.reverse.filterMap fun x => match x.1 with | .keygen => some x.2.1 | _ => none).eraseDups
def served (𝒜 : Adversary p π) (keys : Public p.N π) : Code p π ((Digest × Bytes × Sig) × State p π) :=
  (𝒜 keys).serve (answer enc mat Γ H E keys) ⟨∅, none, [], [], [], [], false⟩
/-- It wins with a false link key that passed, or, in a run with at most `NG` key generations and `N` attempts that opened, with a valid signature under a
stored key on a message that fewer than
`T - |C|` honest parties approved. -/
def client (NG N : ℕ) (𝒜 : Adversary p π) : Client p.N π := fun keys => do
  let ((name, m, σ), s) ← aside In.law (served enc mat Γ H E 𝒜 keys)
  if s.forged then return True
  let some k := s.disk.find? (·.name = name) | pure False
  pure ((← closed (accepts (fun x => (pure (H x) : Prog Empty Nil Out)) 55 (.of (k.rho, E k.rho) k.t) m σ)) ∧
    #p.C + #{j | (j, (k.rho, k.t), m) ∈ s.approved} < p.T ∧ s.born.length ≤ NG ∧ (s.first.map (·.2.2.2)).sum ≤ N)
end Typed
end Gyre.Keyed
